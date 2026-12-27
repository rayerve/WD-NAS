#!/usr/bin/env python3
"""Panel ZolutionsTIC: usuarios, carpetas, permisos, Tailscale, DLNA, OneDrive, papelera y registro.
Solo biblioteca estandar. HTTPS en el puerto 8443; el firewall lo limita a la red local y a tailscale0.
Los comandos se ejecutan sin shell y las claves viajan por stdin. Restablecer la clave: rm /etc/zt-panel/admin.json"""
import datetime
import grp, hashlib, hmac, html, http.cookies, ipaddress, json, os, pwd, re, secrets, shutil, ssl, subprocess
import threading, time, urllib.error, urllib.request
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import parse_qs, urlparse, quote, urlencode

ETC = os.environ.get("ZT_ETC", "/etc")
DATA = os.environ.get("ZT_DATA", "/srv/data")
PORT = int(os.environ.get("ZT_PORT", "8443"))
TLS = not os.environ.get("ZT_NOTLS")
CONF = ETC + "/zt-panel"
SMB = ETC + "/samba/panel-shares.conf"
GROUP = "ztnas"
USER_RE = re.compile(r"[a-z][a-z0-9_-]{1,30}")
SHARE_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9 _-]{0,29}")
RESERVED = {"global", "homes", "printers", "shares"}
LOCK = threading.RLock()
BACKUP_LOCK = threading.Lock()
SESSIONS, FAILS = {}, {}
e = html.escape

class Bad(Exception):
    pass

def run(cmd, inp=None, timeout=30, check=True):
    try:
        p = subprocess.run(cmd, input=inp, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as ex:
        if check:
            raise Bad("No se pudo ejecutar %s: %s" % (cmd[0], ex))
        return ""
    if check and p.returncode:
        raise Bad("%s: %s" % (cmd[0], (p.stderr or p.stdout).strip()[-300:]))
    return p.stdout

def load(name, default):
    try:
        with open("%s/%s.json" % (CONF, name)) as f:
            return json.load(f)
    except FileNotFoundError:
        return default

def write(path, text, mode=0o600):
    tmp = path + ".tmp"
    with os.fdopen(os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, mode), "w") as f:
        f.write(text)
    os.replace(tmp, path)

def save(name, value):
    write("%s/%s.json" % (CONF, name), json.dumps(value, indent=1))

def pwhash(password, salt):
    return hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(salt), 60000).hex()

def check_password(pw):
    if len(pw) < 8 or any(c in pw for c in "\r\n\0"):
        raise Bad("La clave debe tener 8 caracteres o más.")
    return pw

# ---------- usuarios y carpetas ----------
def users():
    try:
        return sorted(grp.getgrnam(GROUP).gr_mem)
    except KeyError:
        return []

def set_smb_password(name, pw):
    run(["smbpasswd", "-s", "-a", name], inp="%s\n%s\n" % (pw, pw))

def add_user(name, pw):
    if not USER_RE.fullmatch(name):
        raise Bad("Usuario: 2 a 31 letras minúsculas, números, - o _, empezando por letra.")
    check_password(pw)
    try:
        pwd.getpwnam(name)
        raise Bad("Ese nombre ya existe.")
    except KeyError:
        pass
    run(["groupadd", "-f", GROUP])
    run(["useradd", "-M", "-d", "/nonexistent", "-s", "/usr/sbin/nologin", "-G", GROUP, name])
    try:
        set_smb_password(name, pw)
    except Bad:
        run(["userdel", name], check=False)
        raise

def managed(name):
    if name not in users():
        raise Bad("Usuario desconocido.")
    return name

def del_user(name):
    managed(name)
    shares = load("shares", {})
    for s in shares.values():
        s.pop(name, None)
    apply_shares(shares)
    run(["smbpasswd", "-x", name], check=False)
    run(["userdel", name])

def share_path(name):
    return "%s/carpetas/%s" % (DATA, name)

def smb_config(shares):
    out = ["# Generado por zt-panel. No editar a mano."]
    for name, perms in sorted(shares.items()):
        out += ["", "[%s]" % name, "   path = %s" % share_path(name), "   browseable = yes"]
        if not perms:  # sin "valid users" Samba dejaria entrar a todos
            out.append("   available = no")
            continue
        writers = sorted(u for u, p in perms.items() if p == "rw")
        out += ["   valid users = %s" % " ".join(sorted(perms)), "   read only = yes"]
        if writers:
            out.append("   write list = %s" % " ".join(writers))
        out += ["   force user = root", "   force group = root", "   create mask = 0664", "   directory mask = 0775",
                "   vfs objects = catia fruit streams_xattr recycle full_audit",
                "   recycle:repository = .papelera/%U", "   recycle:keeptree = yes", "   recycle:versions = yes",
                "   recycle:touch = yes", "   full_audit:prefix = %u|%I|%S",
                "   full_audit:success = connect mkdirat renameat unlinkat", "   full_audit:failure = none",
                "   full_audit:syslog = true"]
    return "\n".join(out) + "\n"

def apply_shares(shares):
    write(SMB, smb_config(shares), 0o644)
    save("shares", shares)
    run(["smbcontrol", "all", "reload-config"], check=False)

def add_share(name):
    name = name.strip()
    shares = load("shares", {})
    if not SHARE_RE.fullmatch(name) or name.lower() in RESERVED:
        raise Bad("Nombre de carpeta no válido (letras sin tilde, números, espacio, - o _).")
    if name.lower() in (s.lower() for s in shares):
        raise Bad("Esa carpeta ya existe.")
    os.makedirs(share_path(name), exist_ok=True)
    for p in (os.path.dirname(share_path(name)), share_path(name)):
        os.chmod(p, 0o775)  # minidlna (sin privilegios) debe poder leer
    shares[name] = {}
    apply_shares(shares)

def known_share(name):
    if name not in load("shares", {}):
        raise Bad("Carpeta desconocida.")
    return name

def set_perms(name, form):
    known_share(name)
    shares = load("shares", {})
    shares[name] = {u: form["p_" + u] for u in users() if form.get("p_" + u) in ("r", "rw")}
    apply_shares(shares)

# ---------- papelera ----------
def trash_items(limit=200):
    items = []
    for share in load("shares", {}):
        top = share_path(share) + "/.papelera"
        for root, _, files in os.walk(top):
            for f in files:
                items.append((share, os.path.relpath(os.path.join(root, f), top)))
                if len(items) >= limit:
                    return items
    return items

def restore(share, rel):
    base = os.path.realpath(share_path(known_share(share)))
    bin_ = base + "/.papelera"
    src = os.path.realpath(os.path.join(bin_, rel))
    parts = os.path.relpath(src, bin_).split(os.sep)
    if not src.startswith(bin_ + os.sep) or len(parts) < 2 or not os.path.isfile(src):
        raise Bad("Archivo no encontrado en la papelera.")
    dst = os.path.realpath(os.path.join(base, *parts[1:]))  # parts[0] es el usuario
    if not dst.startswith(base + os.sep):
        raise Bad("Ruta no válida.")
    if os.path.exists(dst):
        raise Bad("Ya existe un archivo con ese nombre en el destino.")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    os.rename(src, dst)

# ---------- servicios ----------
def tailscale():
    try:
        return json.loads(run(["tailscale", "status", "--json"], check=False) or "{}")
    except ValueError:
        return {}

def ts_ssh():
    try:
        return bool(json.loads(run(["tailscale", "debug", "prefs"], check=False) or "{}").get("RunSSH"))
    except ValueError:
        return False

def set_dlna(share):
    if share:
        known_share(share)
        write(ETC + "/minidlna.conf", "media_dir=%s\nfriendly_name=NAS ZolutionsTIC\ndb_dir=/var/cache/minidlna\n"
              "log_dir=/var/log/minidlna\nnetwork_interface=eth0\nport=8200\ninotify=yes\n" % share_path(share), 0o644)
        os.makedirs(share_path(share), exist_ok=True)
        run(["systemctl", "enable", "minidlna"])
        run(["systemctl", "restart", "minidlna"])
    else:
        run(["systemctl", "disable", "--now", "minidlna"])
    save("dlna", {"share": share})

# ---------- OneDrive: inicio de sesion con codigo (cliente publico) ----------
MS = "https://login.microsoftonline.com/common/oauth2/v2.0/"
SCOPE = "Files.ReadWrite offline_access"
RELAY_PORT = 8444
LINK = {}

def ms_call(url, data=None, bearer=None):
    req = urllib.request.Request(url, urlencode(data).encode() if data else None,
                                 {"Authorization": "Bearer " + bearer} if bearer else {})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.status, json.load(r)
    except urllib.error.HTTPError as ex:
        try:
            return ex.code, json.load(ex)
        except ValueError:
            return ex.code, {}
    except (OSError, ValueError) as ex:
        raise Bad("Sin conexión con Microsoft: %s" % ex)

def link_start(client_id):
    client_id = client_id.strip().lower()
    if not re.fullmatch(r"[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}", client_id):
        raise Bad("El Id. de aplicación no tiene el formato correcto.")
    status, r = ms_call(MS + "devicecode", {"client_id": client_id, "scope": SCOPE})
    if status != 200:
        raise Bad("Microsoft rechazó la solicitud: %s" % r.get("error_description", status)[:200])
    save("onedrive", {"client_id": client_id})
    LINK.clear()
    LINK.update(code=r["user_code"], url=r["verification_uri"], status="Esperando que inicies sesión…",
                id=r["device_code"])
    threading.Thread(target=link_wait, args=(client_id, r["device_code"], int(r.get("interval", 5)),
                     time.time() + int(r.get("expires_in", 900))), daemon=True).start()

def link_wait(client_id, device_code, interval, until):
    try:
        while time.time() < until and LINK.get("id") == device_code:
            time.sleep(interval)
            status, r = ms_call(MS + "token", {"grant_type": "urn:ietf:params:oauth:grant-type:device_code",
                                               "client_id": client_id, "device_code": device_code})
            if status == 200:
                link_finish(client_id, r)
                return
            if r.get("error") == "slow_down":
                interval += 5
            elif r.get("error") != "authorization_pending":
                raise Bad(r.get("error_description", "inicio de sesión rechazado")[:200])
        raise Bad("El código venció. Pulsa Conectar de nuevo.")
    except (Bad, OSError, KeyError) as ex:
        if LINK.get("id") == device_code:
            LINK.update(code="", status=str(ex))

def link_finish(client_id, token):
    status, drive = ms_call("https://graph.microsoft.com/v1.0/me/drive", bearer=token["access_token"])
    if status != 200:
        raise Bad("La cuenta no tiene OneDrive disponible.")
    expiry = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() + int(token.get("expires_in", 3600))))
    data = {"access_token": token["access_token"], "token_type": "Bearer",
            "refresh_token": token["refresh_token"], "expiry": expiry}
    # token_url local: rclone anade su propia clave secreta, que Microsoft rechaza en un cliente publico
    write(CONF + "/rclone.conf", "[onedrive]\ntype = onedrive\nclient_id = %s\ntoken_url = http://127.0.0.1:%d/token\n"
          "token = %s\ndrive_id = %s\ndrive_type = %s\n" % (client_id, RELAY_PORT, json.dumps(data),
          drive["id"], drive.get("driveType", "business")))
    LINK.update(code="", status="Cuenta conectada.")

class Relay(BaseHTTPRequestHandler):
    """Solo en 127.0.0.1: reenvia a Microsoft la renovacion del token sin clave secreta."""
    timeout = 30

    def log_message(self, *a):
        pass

    def do_POST(self):
        length = min(int(self.headers.get("Content-Length", "0")), 65536)
        f = {k: v[0] for k, v in parse_qs(self.rfile.read(length).decode()).items()}
        try:
            status, r = ms_call(MS + "token", {"grant_type": "refresh_token", "scope": SCOPE,
                                "client_id": load("onedrive", {}).get("client_id", ""),
                                "refresh_token": f.get("refresh_token", "")})
        except Bad:
            status, r = 502, {"error": "temporarily_unavailable"}
        data = json.dumps(r).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

def rclone(*args, **kw):
    return run(["rclone", "--config", CONF + "/rclone.conf"] + list(args) +
               ["--transfers", "1", "--checkers", "2", "--buffer-size", "4M", "--use-mmap"], **kw)

def purge_history(base, days):
    limit = time.strftime("%Y-%m-%d", time.localtime(time.time() - days * 86400))
    for d in rclone("lsf", "--dirs-only", base + "/historial", check=False).splitlines():
        m = re.fullmatch(r"(\d{4}-\d\d-\d\d)(_\d{6})?/", d)  # solo carpetas creadas por el panel
        if m and m.group(1) < limit:
            rclone("purge", base + "/historial/" + d.rstrip("/"), timeout=3600)

def purge_full(base, count):
    # solo se llama despues de una copia correcta; nunca borra las ultimas "count"
    dirs = sorted(d for d in rclone("lsf", "--dirs-only", base + "/completas", check=False).splitlines()
                  if re.fullmatch(r"\d{4}-\d\d-\d\d(_\d{6})?/", d))
    for d in dirs[:-count]:
        rclone("purge", base + "/completas/" + d.rstrip("/"), timeout=3600)

def due(cfg, last, share):
    if share not in last:
        return True
    days = datetime.date.today() - datetime.date.fromisoformat(last[share])
    return days.days >= cfg.get("every", {}).get(share, 1)

def tg_api(token, method, data):
    try:
        req = urllib.request.Request("https://api.telegram.org/bot%s/%s" % (token, method), urlencode(data).encode())
        with urllib.request.urlopen(req, timeout=20) as r:
            return json.load(r)
    except (OSError, ValueError):
        raise Bad("Telegram no respondió. Revisa el token y la conexión a internet.")  # sin la URL: lleva el token

def tg_send(text):
    cfg = load("telegram", {})
    if not cfg.get("chat"):
        return False
    tg_api(cfg["token"], "sendMessage", {"chat_id": cfg["chat"], "text": "NAS ZolutionsTIC: " + text[:3000]})
    return True

def alert_lines():
    try:
        with open(DATA + "/.nas-status/smartd-alerts.log") as f:
            return f.read().splitlines()
    except OSError:
        return []

def check_alerts():
    cfg, lines = load("telegram", {}), alert_lines()
    if not cfg.get("chat") or not lines or lines[-1] == cfg.get("seen"):
        return
    new = lines[lines.index(cfg["seen"]) + 1:] if cfg.get("seen") in lines else lines
    try:
        tg_send("alerta del disco\n" + "\n".join(new[-5:]))
    except Bad:
        return  # se reintenta en la siguiente vuelta
    cfg["seen"] = lines[-1]
    with LOCK:
        save("telegram", cfg)

def tg_update(**values):
    with LOCK:
        cfg = load("telegram", {})
        if cfg.get("chat"):  # si se desactivaron mientras tanto, no se recrean
            save("telegram", dict(cfg, **values))

def tg_poll():
    """Responde «estado» al chat vinculado (a nadie mas) y envia el reporte programado."""
    cfg = load("telegram", {})
    if not cfg.get("chat"):
        return
    ups = tg_api(cfg["token"], "getUpdates", {"offset": cfg.get("offset", 0)}).get("result", [])
    if ups:
        tg_update(offset=ups[-1]["update_id"] + 1)
    asked = any(u.get("message", {}).get("chat", {}).get("id") == cfg["chat"] and
                u["message"].get("text", "").strip().lower().lstrip("/") == "estado" for u in ups)
    now, today = time.localtime(), time.strftime("%Y-%m-%d")
    every = cfg.get("report", "daily")
    planned = (every != "never" and now.tm_hour == cfg.get("report_hour", 8) and cfg.get("sent") != today
               and (every == "daily" or now.tm_wday == 0))
    if asked or planned:
        tg_send(status_text())
        if planned:
            tg_update(sent=today)

def tg_loop():
    # hilo propio: un respaldo largo no debe dejar sin avisos ni respuestas
    while True:
        time.sleep(30)
        try:
            check_alerts()
            tg_poll()
        except Exception as ex:  # Telegram caido no debe parar el hilo
            print("telegram:", ex if isinstance(ex, Bad) else type(ex).__name__, flush=True)

def tg_link(token):
    token = token.strip()
    if not re.fullmatch(r"\d{5,15}:[A-Za-z0-9_-]{30,60}", token):
        raise Bad("El token no tiene el formato de BotFather.")
    # solo chats privados: el que escribio al bot hace un momento
    ups = tg_api(token, "getUpdates", {}).get("result", [])
    chats = [u["message"]["chat"] for u in ups
             if u.get("message", {}).get("chat", {}).get("type") == "private"
             and time.time() - u["message"].get("date", 0) < 600]
    if not chats:
        raise Bad("No veo tu mensaje. Escribe «hola» a tu bot en Telegram y vuelve a pulsar el botón.")
    lines = alert_lines()
    with LOCK:
        save("telegram", {"token": token, "chat": chats[-1]["id"], "name": chats[-1].get("first_name", ""),
                          "seen": lines[-1] if lines else "",
                          "offset": ups[-1]["update_id"] + 1})
    tg_send("alertas activadas. Te avisaré si falla el disco o un respaldo.\nEscríbeme «estado» cuando quieras un reporte.")

def backup(only_due=False):
    if not BACKUP_LOCK.acquire(blocking=False):
        return
    try:
        cfg, errors = load("backup", {}), []
        today = time.strftime("%Y-%m-%d")
        last, ran = dict(load("result", {}).get("last", {})), False
        # una segunda copia el mismo dia no debe pisar las versiones que guardo la primera
        stamp = time.strftime("%Y-%m-%d_%H%M%S") if load("result", {}).get("day") == today else today
        for share in cfg.get("folders", []):
            if share not in load("shares", {}) or (only_due and not due(cfg, last, share)):
                continue
            ran = True
            base = "onedrive:Respaldo-NAS/" + share
            try:  # "full": carpeta completa por fecha; si no, "actual" + historial/<fecha>
                if not os.path.isdir(share_path(share)):
                    raise Bad("la carpeta no existe en el NAS")
                if cfg.get("modes", {}).get(share) == "full":
                    rclone("copy", share_path(share), base + "/completas/" + stamp,
                           "--exclude", "/.papelera/**", timeout=20 * 3600)
                    purge_full(base, cfg.get("copies", 7))
                else:
                    rclone("sync", share_path(share), base + "/actual", "--backup-dir", base + "/historial/" + stamp,
                           "--exclude", "/.papelera/**", timeout=20 * 3600)
                    if cfg.get("keep"):
                        purge_history(base, cfg["keep"])
                last[share] = today  # si falla, se reintenta al dia siguiente
            except Bad as ex:
                errors.append("%s: %s" % (share, ex))
        if ran:
            with LOCK:
                save("result", {"day": today, "when": time.strftime("%d/%m/%Y %H:%M"),
                                "text": "; ".join(errors) or "Correcto", "last": last})
        if errors:
            try:
                tg_send("falló el respaldo\n" + "\n".join(errors))
            except Bad:
                pass  # queda en la pestaña Estado
    finally:
        BACKUP_LOCK.release()

def scheduler():
    done = None
    while True:
        time.sleep(30)
        cfg, now = load("backup", {}), time.localtime()
        if cfg.get("enabled") and now.tm_hour == cfg.get("hour") and done != now.tm_yday:
            done = now.tm_yday
            backup(only_due=True)

# ---------- HTML ----------
CSS = """:root{--brand:#2F529D;--green:#0D5F2D}*{box-sizing:border-box}
body{margin:0;font:15px Inter,"Segoe UI",system-ui,sans-serif;background:#f4f5f7;color:#1c2430}
header{background:var(--brand);color:#fff;padding:14px 20px;font-weight:700;font-size:18px}
nav{background:#142A4B;padding:0 12px;display:flex;flex-wrap:wrap}nav a{color:#fff;padding:10px 12px;text-decoration:none}
nav a.on{border-bottom:3px solid #4BB8DE}main{max-width:860px;margin:0 auto;padding:16px}
section{background:#fff;border:1px solid #e1e4ea;border-radius:8px;padding:16px;margin-bottom:14px;overflow-x:auto}
h2{margin:0 0 12px;font-size:16px;color:var(--brand)}table{border-collapse:collapse;width:100%}
td,th{text-align:left;padding:6px 8px;border-bottom:1px solid #eee}
input,select,textarea,button{font:inherit;padding:7px 9px;border:1px solid #c6ccd6;border-radius:6px;max-width:100%}
textarea{width:100%;height:120px}button{background:var(--brand);color:#fff;border:0;cursor:pointer}
button.g{background:var(--green)}button.d{background:#a32b2b}form{display:inline-block;margin:2px 0}
.msg{padding:10px 14px;border-radius:6px;background:#e6f2ea;margin-bottom:14px}.err{background:#fbe9e9}"""
TABS = [("/", "Estado"), ("/usuarios", "Usuarios"), ("/carpetas", "Carpetas"), ("/archivos", "Archivos"), ("/servicios", "Tailscale y DLNA"),
        ("/respaldo", "OneDrive"), ("/alertas", "Alertas"), ("/papelera", "Papelera"), ("/registro", "Registro")]

def page(body, path="", msg="", err=False, nav=True):
    links = "".join('<a href="%s"%s>%s</a>' % (p, ' class="on"' if p == path else "", t) for p, t in TABS)
    note = '<div class="msg%s">%s</div>' % (" err" if err else "", e(msg)) if msg else ""
    return ('<!doctype html><html lang="es"><meta charset="utf-8"><meta name="viewport" content="width=device-width">'
            "<title>NAS ZolutionsTIC</title><style>%s</style><header>ZolutionsTIC · NAS</header>%s<main>%s%s</main>"
            % (CSS, "<nav>%s</nav>" % links if nav else "", note, body))

def form(csrf, action, inner, button, cls="", confirm=""):
    ask = ' onsubmit="return confirm(\'%s\')"' % confirm if confirm else ""
    return ('<form method="post" action="%s"%s><input type="hidden" name="csrf" value="%s">%s <button class="%s">%s</button>'
            "</form>" % (action, ask, csrf, inner, cls, button))

def hidden(name, value):
    return '<input type="hidden" name="%s" value="%s">' % (name, e(value))

def section(title, inner):
    return "<section><h2>%s</h2>%s</section>" % (title, inner)

def options(values, selected):
    return "".join('<option value="%s"%s>%s</option>' % (e(str(v)), " selected" if v == selected else "", e(t))
                   for v, t in values)

PASS = '<input type="password" name="password" placeholder="Clave (mín. 8)" required minlength="8">'

def table(rows):
    return "<table>%s</table>" % "".join("<tr><th>%s<td>%s" % (e(str(k)), e(str(v))) for k, v in rows)

SMART_NAMES = [("5", "Sectores reasignados"), ("197", "Sectores pendientes"), ("198", "Sectores ilegibles"),
               ("194", "Temperatura (°C)"), ("9", "Horas encendido"), ("12", "Veces encendido")]

def status_data():
    alerts, du = [], shutil.disk_usage(DATA)
    mem = {}
    try:
        with open("/proc/meminfo") as f:
            mem = {l.split(":")[0]: int(l.split()[1]) // 1024 for l in f}
    except OSError:
        pass
    system = [("Espacio libre", "%.2f TB de %.2f TB" % (du.free / 1e12, du.total / 1e12)),
              ("Memoria libre", "%d de %d MB" % (mem.get("MemAvailable", 0), mem.get("MemTotal", 0))),
              ("Swap usado", "%d MB" % (mem.get("SwapTotal", 0) - mem.get("SwapFree", 0))),
              ("Carga de CPU (1, 5, 15 min)", "%s (núcleos: %d)" % (" · ".join("%.2f" % x for x in os.getloadavg()), os.cpu_count() or 1))]
    # -n standby: mirar el estado no despierta el disco
    out = run(["smartctl", "-n", "standby", "-H", "-A", "-l", "selftest", "/dev/sda"], check=False)
    if "STANDBY" in out or "SLEEP" in out:
        disk = [("Disco", "En reposo (no se despierta para consultarlo)")]
    else:
        attrs = {p[0]: p[9] for p in (l.split() for l in out.splitlines()) if len(p) > 9 and p[0].isdigit()}
        health = "Correcta" if "PASSED" in out else "Revisar"
        test = re.search(r"^# 1\s+(.+)$", out, re.M)
        disk = [("Salud", health)] + [(n, attrs.get(i, "—")) for i, n in SMART_NAMES]
        disk.append(("Última prueba", " ".join(test.group(1).split()) if test else "—"))
        if health != "Correcta":
            alerts.append("La salud del disco no es correcta.")
        if any(attrs.get(i, "0") != "0" for i in ("197", "198")):
            alerts.append("El disco tiene sectores pendientes o ilegibles.")
    try:
        with open(DATA + "/.nas-status/smartd-alerts.log") as f:
            for line in f.read().splitlines()[-3:]:
                alerts.append(line[:200])
    except OSError:
        pass
    services = []
    for name, unit in (("Carpetas compartidas", "smbd"), ("Tailscale", "tailscaled"), ("SSH", "ssh"), ("Multimedia (DLNA)", "minidlna")):
        state = run(["systemctl", "is-active", unit], check=False).strip()
        services.append((name, "Activo" if state == "active" else "Apagado" if state == "inactive" else "Falla (%s)" % (state or "?")))
    cfg, res = load("backup", {}), load("result", {})
    copies = [(s, "%s · %s" % (res.get("last", {}).get(s, "nunca"), "copia completa" if cfg.get("modes", {}).get(s) == "full" else "con historial"))
              for s in cfg.get("folders", [])]
    if res.get("text", "Correcto") != "Correcto":
        alerts.append("Respaldo: " + res["text"])
    return alerts, system, disk, services, copies

def status_sections():
    alerts, system, disk, services, copies = status_data()
    top = section("Alertas", "".join('<p class="msg err">%s</p>' % e(a) for a in alerts)) if alerts else ""
    return (top + section("Sistema", table(system)) + section("Disco (SMART)", table(disk)) +
            section("Servicios", table(services)) +
            section("Último respaldo correcto", table(copies) if copies else "Aún no hay carpetas para respaldar."))

def status_text():
    alerts, system, disk, services, copies = status_data()
    blocks = [("ALERTAS", [(a, "") for a in alerts] or [("Sin alertas", "")]), ("SISTEMA", system),
              ("DISCO", disk), ("SERVICIOS", services), ("RESPALDOS", copies or [("Sin carpetas configuradas", "")])]
    return "estado\n" + "\n\n".join(
        title + "\n" + "\n".join("%s: %s" % (k, v) if v != "" else str(k) for k, v in rows) for title, rows in blocks)

# ---------- explorador de archivos (solo lectura) ----------
def inside(share, rel):
    base = os.path.realpath(share_path(known_share(share)))
    p = os.path.realpath(os.path.join(base, rel))  # realpath: ni ".." ni enlaces salen de la carpeta
    if (p != base and not p.startswith(base + os.sep)) or ".papelera" in os.path.relpath(p, base).split(os.sep):
        raise Bad("Ruta no válida.")
    return base, p

def link(path, share, rel, text):
    q = "share=%s&ruta=%s" % (quote(share), quote(os.fsencode(rel)))
    return '<a href="%s?%s">%s</a>' % (path, q.replace("&", "&amp;"), e(text))

def size_text(n):
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024:
            return "%d %s" % (n, unit) if unit == "B" else "%.1f %s" % (n, unit)
        n /= 1024
    return "%.2f TB" % n

def files_page(share, rel):
    shares = sorted(load("shares", {}))
    if not share:
        items = "".join("<tr><td>📁 %s" % link("/archivos", n, "", n) for n in shares)
        return section("Archivos", "<table>%s</table>" % items if items else "Aún no hay carpetas.")
    base, p = inside(share, rel)
    here = os.path.relpath(p, base)
    here = "" if here == "." else here
    parts = here.split(os.sep) if here else []
    crumbs = ['<a href="/archivos">Inicio</a>', link("/archivos", share, "", share)]
    crumbs += [link("/archivos", share, "/".join(parts[:i + 1]), n) for i, n in enumerate(parts)]
    with os.scandir(p) as it:
        entries = sorted((x for x in it if x.name != ".papelera" and not x.is_symlink()),
                         key=lambda x: (not x.is_dir(), x.name.lower()))
    rows = "<tr><th>Nombre<th>Tamaño<th>Modificado"
    for x in entries[:1000]:
        st, child = x.stat(), os.path.join(here, x.name)
        folder = x.is_dir()
        rows += "<tr><td>%s %s<td>%s<td>%s" % (
            "📁" if folder else "📄", link("/archivos" if folder else "/descargar", share, child, x.name),
            "" if folder else size_text(st.st_size), time.strftime("%d/%m/%Y %H:%M", time.localtime(st.st_mtime)))
    note = "<p>Se muestran los primeros 1000 de %d.</p>" % len(entries) if len(entries) > 1000 else ""
    return section("Archivos", "<p>%s</p><table>%s</table>%s%s" % (
        " / ".join(crumbs), rows, "" if entries else "<p>Carpeta vacía.</p>", note))

ZONES = [("America/Lima", "Perú (Lima)"), ("America/Bogota", "Colombia (Bogotá)"), ("America/Mexico_City", "México"),
         ("America/Santiago", "Chile"), ("America/Argentina/Buenos_Aires", "Argentina"), ("Europe/Madrid", "España"), ("Etc/UTC", "UTC")]

LOCALTIME = os.environ.get("ZT_LOCALTIME", "/etc/localtime")

def set_zone(zone):
    target = "/usr/share/zoneinfo/" + zone
    if not os.path.isfile(target):
        raise Bad("El NAS no tiene esa zona horaria.")
    if os.path.lexists(LOCALTIME + ".tmp"):
        os.remove(LOCALTIME + ".tmp")
    os.symlink(target, LOCALTIME + ".tmp"); os.replace(LOCALTIME + ".tmp", LOCALTIME)
    write(os.path.join(os.path.dirname(LOCALTIME), "timezone"), zone + "\n", 0o644)
    time.tzset()

def time_section(csrf):
    zone = os.path.realpath(LOCALTIME).split("/zoneinfo/")[-1]
    return section("Hora del NAS", "<p><b>%s</b></p>" % time.strftime("%d/%m/%Y %H:%M") + form(
        csrf, "/hora", '<select name="zone">%s</select>' % options(ZONES, zone), "Guardar zona horaria"))

def view(path, c):
    shares = load("shares", {})
    if path == "/":
        return status_sections() + time_section(c) + section(
            "Energía", form(c, "/reboot", "", "Reiniciar", "", "¿Reiniciar el NAS?") + " " +
            form(c, "/poweroff", "", "Apagar", "d", "¿Apagar el NAS? Tendrás que encenderlo a mano."))
    if path == "/usuarios":
        rows = "".join("<tr><th>%s<td>%s<td>%s" % (e(u),
                       form(c, "/user/password", hidden("name", u) + PASS, "Cambiar clave"),
                       form(c, "/user/delete", hidden("name", u), "Eliminar", "d", "¿Eliminar el usuario? Sus archivos se conservan."))
                       for u in users())
        return section("Nuevo usuario", form(c, "/user/add", '<input name="name" placeholder="usuario" required> ' + PASS,
                       "Crear", "g")) + section("Usuarios", "<table>%s</table>" % rows if rows else "Aún no hay usuarios.")
    if path == "/carpetas":
        out = section("Nueva carpeta", form(c, "/share/add", '<input name="name" placeholder="Nombre" required>', "Crear", "g"))
        for name, perms in sorted(shares.items()):
            rows = "".join('<tr><th>%s<td><select name="p_%s">%s</select>' % (e(u), e(u), options(
                [("", "Sin acceso"), ("r", "Solo lectura"), ("rw", "Lectura y escritura")], perms.get(u, ""))) for u in users())
            out += section(e(name), form(c, "/share/perms", hidden("name", name) + "<table>%s</table>" % rows,
                           "Guardar permisos") + " " + form(c, "/share/delete", hidden("name", name),
                           "Dejar de compartir", "d", "¿Dejar de compartir? Los archivos no se borran."))
        return out
    if path == "/servicios":
        ts = tailscale()
        state, url = ts.get("BackendState", "No disponible"), ts.get("AuthURL", "")
        ips = ", ".join((ts.get("Self") or {}).get("TailscaleIPs") or [])
        body = "<p>Estado: <b>%s</b> %s</p>" % (e(state), e(ips) if state == "Running" else "")
        if url.startswith("https://"):
            body += '<p><a href="%s" target="_blank" rel="noopener">Vincular este NAS a tu cuenta</a></p>' % e(url)
        body += form(c, "/ts/up", "", "Activar", "g") + " " + form(c, "/ts/down", "", "Desactivar", "d", "¿Desactivar Tailscale?")
        body += " " + form(c, "/ts/logout", "", "Cerrar sesión", "d", "¿Desvincular este NAS de la cuenta?")
        on = ts_ssh()
        body += "<p>Tailscale SSH (terminal remota con tu cuenta): <b>%s</b></p>" % ("Activado" if on else "Desactivado")
        body += form(c, "/ts/ssh", hidden("on", "" if on else "1"), "Desactivar SSH" if on else "Activar SSH", "d" if on else "g")
        cur = load("dlna", {}).get("share", "")
        dl = form(c, "/dlna", '<select name="share">%s</select>' % options(
            [("", "Apagado")] + [(s, s) for s in sorted(shares)], cur), "Aplicar")
        return section("Tailscale (acceso remoto)", body) + section(
            "Multimedia (DLNA)", "<p>Cualquier equipo de tu red local podrá ver la carpeta elegida, sin clave.</p>" + dl)
    if path == "/respaldo":
        cfg, res = load("backup", {}), load("result", {})
        linked = os.path.exists(CONF + "/rclone.conf")
        boxes = "".join('<p><label><input type="checkbox" name="f_%s"%s> %s</label> <select name="m_%s">%s</select> <select name="d_%s">%s</select></p>' % (
            e(s), " checked" if s in cfg.get("folders", []) else "", e(s), e(s),
            options([("inc", "Con historial"), ("full", "Copia completa por fecha")], cfg.get("modes", {}).get(s, "inc")),
            e(s), options([(1, "Cada día"), (7, "Cada 7 días"), (15, "Cada 15 días"), (30, "Cada 30 días")],
                          cfg.get("every", {}).get(s, 1)))
            for s in sorted(shares))
        sched = (boxes or "Crea primero una carpeta.") + '<p><label><input type="checkbox" name="enabled"%s> Copiar automáticamente a las</label> <select name="hour">%s</select></p>' % (
            " checked" if cfg.get("enabled") else "", options([(h, "%02d:00" % h) for h in range(24)], cfg.get("hour", 2)))
        sched += '<p>Copias completas a conservar: <select name="copies">%s</select></p>' % options(
            [(3, "3"), (7, "7"), (14, "14"), (30, "30")], cfg.get("copies", 7))
        sched += '<p>Guardar el historial: <select name="keep">%s</select></p>' % options(
            [(0, "Siempre"), (30, "30 días"), (90, "90 días")], cfg.get("keep", 0))
        status = "En curso…" if BACKUP_LOCK.locked() else "%s · %s" % (res.get("when", "nunca"), res.get("text", ""))
        connect = form(c, "/backup/link", '<input name="client_id" size="40" placeholder="Id. de aplicación (cliente)" value="%s" required>'
                       % e(load("onedrive", {}).get("client_id", "")), "Conectar OneDrive", "g")
        if LINK.get("code"):
            connect += ('<p>Abre <a href="%s" target="_blank" rel="noopener">%s</a> y escribe el código <b style="font-size:22px">%s</b></p>'
                        '<p><a href="/respaldo">Ya inicié sesión: actualizar</a></p>' % (e(LINK["url"]), e(LINK["url"]), e(LINK["code"])))
        connect += "<p>%s</p>" % e(LINK.get("status", ""))
        return (section("Cuenta de OneDrive: " + ("vinculada" if linked else "sin vincular"),
                connect) +
                section("Qué copiar", form(c, "/backup/save", sched, "Guardar")) +
                section("Último respaldo", e(status) + "<p>" + form(c, "/backup/run", "", "Copiar ahora", "g") +
                        "</p><p>La hora del NAS es %s. <b>Con historial:</b> <b>actual</b> es igual a la carpeta del NAS y lo que se cambie o borre pasa a <b>historial/fecha</b>. <b>Copia completa:</b> toda la carpeta en <b>completas/fecha</b> en cada copia; ocupa y sube mucho más. Es un respaldo: lo que edites en OneDrive no vuelve al NAS.</p>" % time.strftime("%H:%M %Z")))
    if path == "/alertas":
        tg = load("telegram", {})
        if tg.get("chat"):
            inner = "<p>Activas para <b>%s</b>.</p>%s %s" % (e(tg.get("name", "")),
                    form(c, "/tg/test", "", "Enviar prueba", "g"), form(c, "/tg/remove", "", "Desactivar", "d"))
            inner += "<p>" + form(c, "/tg/report", 'Reporte de estado: <select name="report">%s</select> a las <select name="hour">%s</select>' % (
                options([("daily", "Cada día"), ("weekly", "Cada lunes"), ("never", "Nunca")], tg.get("report", "daily")),
                options([(h, "%02d:00" % h) for h in range(24)], tg.get("report_hour", 8))), "Guardar") + "</p>"
            inner += "<p>Escríbele <b>estado</b> a tu bot y responde en menos de un minuto.</p>"
        else:
            inner = ('<ol><li>En Telegram abre <b>@BotFather</b>, envía /newbot y copia el token.</li>'
                     '<li>Abre tu bot nuevo y envíale «hola».</li><li>Pega el token aquí.</li></ol>') + form(
                    c, "/tg/link", '<input type="password" name="token" size="46" placeholder="Token del bot" required autocomplete="off">', "Activar alertas")
        return section("Alertas por Telegram", inner + "<p>Avisa cuando el disco reporta un problema o falla un respaldo.</p>")
    if path == "/papelera":
        rows = "".join("<tr><td>%s<td>%s<td>%s" % (e(s), e(r), form(c, "/trash/restore", hidden("share", s) + hidden("rel", r),
                       "Restaurar")) for s, r in trash_items())
        empty = " ".join(form(c, "/trash/empty", hidden("share", s), "Vaciar " + e(s), "d",
                         "¿Borrar definitivamente esta papelera?") for s in sorted(shares))
        return section("Archivos borrados (máx. 200)", "<table>%s</table>" % rows if rows else "La papelera está vacía.") + section("Vaciar", empty or "—")
    if path == "/registro":
        now = run(["smbstatus", "-b"], check=False)
        log = run(["journalctl", "-t", "smbd_audit", "-n", "150", "-r", "--no-pager", "-o", "short"], check=False)
        return section("Conectados ahora", "<pre>%s</pre>" % e(now or "Nadie")) + section(
            "Actividad (usuario | IP | carpeta | acción)", "<pre>%s</pre>" % e(log or "Sin registros"))
    return None

def action(path, f, ip):
    name = f.get("name", "")
    if path == "/user/add":
        add_user(name.strip(), f.get("password", "")); return "/usuarios", "Usuario creado."
    if path == "/user/password":
        set_smb_password(managed(name), check_password(f.get("password", ""))); return "/usuarios", "Clave cambiada."
    if path == "/user/delete":
        del_user(name); return "/usuarios", "Usuario eliminado."
    if path == "/share/add":
        add_share(name); return "/carpetas", "Carpeta creada. Asigna sus permisos."
    if path == "/share/perms":
        set_perms(name, f); return "/carpetas", "Permisos guardados."
    if path == "/share/delete":
        known_share(name)
        if load("dlna", {}).get("share") == name:
            set_dlna("")
        shares = load("shares", {}); del shares[name]; apply_shares(shares)
        return "/carpetas", "Ya no se comparte. Los archivos siguen en el disco."
    if path == "/ts/up":
        # "up" exige repetir los ajustes activos, o falla
        subprocess.Popen(["tailscale", "up", "--netfilter-mode=off"] + (["--ssh"] if ts_ssh() else []), stdin=subprocess.DEVNULL,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        time.sleep(3); return "/servicios", "Activando. Si aparece un enlace, ábrelo para vincular."
    if path in ("/ts/down", "/ts/logout"):
        if ipaddress.ip_address(ip) in ipaddress.ip_network("100.64.0.0/10"):
            raise Bad("Estás conectado por Tailscale: desactívalo desde la red local.")
        run(["tailscale", path[4:]]); return "/servicios", "Listo."
    if path == "/ts/ssh":
        run(["tailscale", "set", "--ssh=%s" % ("true" if f.get("on") else "false"), "--accept-risk=lose-ssh"])
        return "/servicios", "Tailscale SSH actualizado."
    if path == "/dlna":
        set_dlna(f.get("share", "")); return "/servicios", "Multimedia actualizado."
    if path == "/backup/link":
        link_start(f.get("client_id", "")); return "/respaldo", "Sigue las instrucciones para iniciar sesión."
    if path == "/backup/save":
        hour = f.get("hour", "2")
        if hour not in map(str, range(24)):
            raise Bad("Hora no válida.")
        keep = f.get("keep", "0")
        if keep not in ("0", "30", "90"):
            raise Bad("Plazo no válido.")
        copies = f.get("copies", "7")
        if copies not in ("3", "7", "14", "30"):
            raise Bad("Cantidad no válida.")
        every = {s: f.get("d_" + s, "1") for s in load("shares", {})}
        if any(v not in ("1", "7", "15", "30") for v in every.values()):
            raise Bad("Frecuencia no válida.")
        save("backup", {"enabled": "enabled" in f, "hour": int(hour), "keep": int(keep), "copies": int(copies),
                        "every": {s: int(v) for s, v in every.items()},
                        "modes": {s: "full" for s in load("shares", {}) if f.get("m_" + s) == "full"},
                        "folders": [s for s in load("shares", {}) if "f_" + s in f]})
        return "/respaldo", "Programación guardada."
    if path == "/hora":
        zone = f.get("zone", "")
        if zone not in dict(ZONES):
            raise Bad("Zona horaria no válida.")
        set_zone(zone)
        return "/", "Zona horaria guardada."
    if path == "/tg/link":
        tg_link(f.get("token", "")); return "/alertas", "Alertas activadas. Revisa tu Telegram."
    if path == "/tg/test":
        if not tg_send("mensaje de prueba."):
            raise Bad("Primero activa las alertas.")
        return "/alertas", "Mensaje enviado."
    if path == "/tg/report":
        report, hour = f.get("report", ""), f.get("hour", "")
        if report not in ("daily", "weekly", "never") or not hour.isdigit() or int(hour) > 23:
            raise Bad("Programación no válida.")
        tg_update(report=report, report_hour=int(hour)); return "/alertas", "Reporte guardado."
    if path == "/tg/remove":
        if os.path.exists(CONF + "/telegram.json"):
            os.remove(CONF + "/telegram.json")
        return "/alertas", "Alertas desactivadas."
    if path == "/backup/run":
        if not os.path.exists(CONF + "/rclone.conf") or not load("backup", {}).get("folders"):
            raise Bad("Vincula la cuenta y guarda al menos una carpeta.")
        threading.Thread(target=backup, daemon=True).start(); time.sleep(1); return "/respaldo", "Copia iniciada."
    if path == "/trash/restore":
        restore(f.get("share", ""), f.get("rel", "")); return "/papelera", "Archivo restaurado."
    if path == "/trash/empty":
        top = share_path(known_share(f.get("share", ""))) + "/.papelera"
        shutil.rmtree(top, ignore_errors=True); return "/papelera", "Papelera vaciada."
    if path in ("/reboot", "/poweroff"):
        run(["systemctl", path[1:], "--no-block"]); return "/", "Orden enviada."
    raise Bad("Acción desconocida.")

class Handler(BaseHTTPRequestHandler):
    timeout = 30

    def log_message(self, *a):
        pass

    def send(self, body, code=200, location=None, cookie=None):
        data = body.encode("utf-8", "replace")
        self.send_response(code)
        if location:
            self.send_header("Location", location)
        if cookie:
            self.send_header("Set-Cookie", cookie)
        for k, v in (("Content-Type", "text/html; charset=utf-8"), ("Content-Length", str(len(data))),
                     ("Cache-Control", "no-store"), ("X-Frame-Options", "DENY"), ("X-Content-Type-Options", "nosniff")):
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(data)

    def session(self):
        jar = http.cookies.SimpleCookie(self.headers.get("Cookie", ""))
        sid = jar["zt"].value if "zt" in jar else ""
        s = SESSIONS.get(sid)
        if s and s["until"] > time.time():
            s["until"] = time.time() + 3600
            return sid, s
        return "", None

    def login_page(self, msg="", code=200):
        first = not load("admin", None)
        inner = '<form method="post" action="/login">%s <button>%s</button></form>' % (PASS, "Crear clave" if first else "Entrar")
        self.send(page(section("Crea la clave de administrador" if first else "Administrador", inner), msg=msg, err=True, nav=False), code)

    def download(self, share, rel):
        p = inside(share, rel)[1]
        if not os.path.isfile(p):
            raise Bad("Archivo no encontrado.")
        with open(p, "rb") as f:
            self.send_response(200)
            for k, v in (("Content-Type", "application/octet-stream"), ("Content-Length", str(os.fstat(f.fileno()).st_size)),
                         ("Content-Disposition", "attachment; filename*=UTF-8''%s" % quote(os.fsencode(os.path.basename(p)), safe="")),
                         ("Cache-Control", "no-store"), ("X-Content-Type-Options", "nosniff")):
                self.send_header(k, v)
            self.end_headers()
            try:
                shutil.copyfileobj(f, self.wfile, 65536)
            except OSError:
                self.close_connection = True  # el navegador cancelo la descarga

    def do_GET(self):
        url = urlparse(self.path)
        _, s = self.session()
        if not s:
            return self.login_page()
        q = parse_qs(url.query, errors="surrogateescape")
        try:
            share, rel = q.get("share", [""])[0], q.get("ruta", [""])[0]
            if url.path == "/descargar":
                return self.download(share, rel)
            body = files_page(share, rel) if url.path == "/archivos" else view(url.path, s["csrf"])
        except (Bad, OSError, ValueError) as ex:
            return self.send(page("", url.path, str(ex), True), 500)
        if body is None:
            return self.send(page("", msg="No existe.", err=True), 404)
        self.send(page(body, url.path, q.get("m", [""])[0], "err" in q))

    def do_POST(self):
        path = urlparse(self.path).path
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            length = -1
        if not 0 <= length <= 65536:
            return self.send("", 413)
        f = {k: v[0] for k, v in parse_qs(self.rfile.read(length).decode("utf-8", "replace")).items()}
        ip = self.client_address[0]
        if path == "/login":
            return self.login(f.get("password", ""), ip)
        sid, s = self.session()
        if not s or not hmac.compare_digest(s["csrf"].encode(), f.get("csrf", "").encode()):
            return self.login_page("La sesión venció. Vuelve a entrar.", 403)
        if path == "/logout":
            SESSIONS.pop(sid, None)
            return self.send("", 303, "/")
        try:
            with LOCK:
                dest, msg = action(path, f, ip)
            self.send("", 303, "%s?m=%s" % (dest, quote(msg)))
        except (Bad, OSError, ValueError) as ex:
            ref = urlparse(self.headers.get("Referer", "/")).path or "/"
            ref = ref if ref in dict(TABS) else "/"
            self.send("", 303, "%s?err=1&m=%s" % (ref, quote(str(ex))))

    def login(self, pw, ip):
        count, since = FAILS.get(ip, (0, 0))
        if count >= 5 and time.time() - since < 300:
            return self.login_page("Demasiados intentos. Espera 5 minutos.", 429)
        with LOCK:
            admin = load("admin", None)
            if not admin:
                try:
                    check_password(pw)
                except Bad as ex:
                    return self.login_page(str(ex), 400)
                salt = secrets.token_hex(16)
                save("admin", {"salt": salt, "hash": pwhash(pw, salt)})
            elif not hmac.compare_digest(admin["hash"], pwhash(pw, admin["salt"])):
                FAILS[ip] = (count + 1 if time.time() - since < 300 else 1, time.time())
                return self.login_page("Clave incorrecta.", 403)
        FAILS.pop(ip, None)
        sid = secrets.token_urlsafe(32)
        SESSIONS[sid] = {"csrf": secrets.token_urlsafe(24), "until": time.time() + 3600}
        self.send("", 303, "/", "zt=%s; HttpOnly; SameSite=Strict; Path=/%s" % (sid, "; Secure" if TLS else ""))

class Server(ThreadingHTTPServer):
    daemon_threads = True
    context = None

    def get_request(self):
        sock, addr = super().get_request()
        if self.context:  # el handshake ocurre en el hilo de la conexion, no en el que acepta
            sock.settimeout(30)
            sock = self.context.wrap_socket(sock, server_side=True, do_handshake_on_connect=False)
        return sock, addr

    def handle_error(self, request, client_address):
        pass

def main():
    os.makedirs(CONF, mode=0o700, exist_ok=True)
    server = Server(("0.0.0.0", PORT), Handler)
    if TLS:
        crt, key = CONF + "/cert.pem", CONF + "/key.pem"
        if not os.path.exists(crt) or not os.path.exists(key):  # certificado propio de cada equipo
            os.umask(0o077)
            run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "3650", "-subj",
                 "/CN=nas-zolutionstic", "-keyout", key, "-out", crt], timeout=300)
        server.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        server.context.load_cert_chain(crt, key)
    relay = ThreadingHTTPServer(("127.0.0.1", RELAY_PORT), Relay)
    threading.Thread(target=relay.serve_forever, daemon=True).start()
    threading.Thread(target=tg_loop, daemon=True).start()
    threading.Thread(target=scheduler, daemon=True).start()
    server.serve_forever()

if __name__ == "__main__":
    main()
