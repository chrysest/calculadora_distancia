"""
Calculadora de Distância Geodésica
----------------------------------
Aceita, para cada ponto, QUALQUER um destes formatos:

    -3.1190, -60.0217              graus decimais
    -3,1190; -60,0217              decimais com vírgula (separe com ;)
    3°07'08"S 60°01'18"W           graus, minutos e segundos
    3.119 S, 60.02 O               com letras de hemisfério (N S L E O W)
    Curitiba, Paraná, Brasil       nome de lugar (busca online via OpenStreetMap)

Não precisa instalar nada: só usa a biblioteca padrão do Python.
Se você tiver 'geopy' instalado (pip install geopy), ele é usado
automaticamente para o cálculo elipsoidal (algoritmo de Karney).
"""

import json
import math
import re
import threading
import time
import tkinter as tk
import urllib.parse
import urllib.request
from tkinter import ttk

try:
    from geopy.distance import geodesic as _geopy_geodesic
except Exception:  # geopy é opcional
    _geopy_geodesic = None

# ──────────────────────────────────────────────────────────────────────────
#  GEODÉSIA
# ──────────────────────────────────────────────────────────────────────────

R_TERRA_KM = 6371.0088          # raio médio da Terra
WGS84_A = 6378137.0             # semieixo maior (m)
WGS84_F = 1 / 298.257223563     # achatamento


def haversine_km(lat1, lon1, lat2, lon2):
    """Distância sobre uma esfera perfeita."""
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = p2 - p1, math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return R_TERRA_KM * 2 * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def vincenty_inverso(lat1, lon1, lat2, lon2):
    """Distância (m) e azimutes no elipsoide WGS-84. Retorna None se não convergir
    (acontece só com pontos quase antípodas)."""
    a, f = WGS84_A, WGS84_F
    b = (1 - f) * a
    L = math.radians(lon2 - lon1)
    U1 = math.atan((1 - f) * math.tan(math.radians(lat1)))
    U2 = math.atan((1 - f) * math.tan(math.radians(lat2)))
    sU1, cU1, sU2, cU2 = math.sin(U1), math.cos(U1), math.sin(U2), math.cos(U2)

    lam = L
    for _ in range(300):
        sl, cl = math.sin(lam), math.cos(lam)
        ss = math.hypot(cU2 * sl, cU1 * sU2 - sU1 * cU2 * cl)
        if ss == 0:
            return 0.0, 0.0, 0.0
        cs = sU1 * sU2 + cU1 * cU2 * cl
        sigma = math.atan2(ss, cs)
        sa = cU1 * cU2 * sl / ss
        c2a = 1 - sa * sa
        c2sm = cs - 2 * sU1 * sU2 / c2a if c2a != 0 else 0.0
        C = f / 16 * c2a * (4 + f * (4 - 3 * c2a))
        prev = lam
        lam = L + (1 - C) * f * sa * (
            sigma + C * ss * (c2sm + C * cs * (-1 + 2 * c2sm ** 2))
        )
        if abs(lam - prev) < 1e-12:
            break
    else:
        return None

    u2 = c2a * (a * a - b * b) / (b * b)
    A = 1 + u2 / 16384 * (4096 + u2 * (-768 + u2 * (320 - 175 * u2)))
    B = u2 / 1024 * (256 + u2 * (-128 + u2 * (74 - 47 * u2)))
    ds = B * ss * (
        c2sm + B / 4 * (
            cs * (-1 + 2 * c2sm ** 2)
            - B / 6 * c2sm * (-3 + 4 * ss ** 2) * (-3 + 4 * c2sm ** 2)
        )
    )
    s = b * A * (sigma - ds)
    az1 = math.degrees(math.atan2(cU2 * sl, cU1 * sU2 - sU1 * cU2 * cl)) % 360
    az2 = math.degrees(math.atan2(cU1 * sl, -sU1 * cU2 + cU1 * sU2 * cl)) % 360
    return s, az1, az2


def azimute_esferico(lat1, lon1, lat2, lon2):
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dl = math.radians(lon2 - lon1)
    y = math.sin(dl) * math.cos(p2)
    x = math.cos(p1) * math.sin(p2) - math.sin(p1) * math.cos(p2) * math.cos(dl)
    return math.degrees(math.atan2(y, x)) % 360


def ponto_medio(lat1, lon1, lat2, lon2):
    p1, l1, p2 = math.radians(lat1), math.radians(lon1), math.radians(lat2)
    dl = math.radians(lon2 - lon1)
    bx, by = math.cos(p2) * math.cos(dl), math.cos(p2) * math.sin(dl)
    p3 = math.atan2(math.sin(p1) + math.sin(p2),
                    math.hypot(math.cos(p1) + bx, by))
    l3 = l1 + math.atan2(by, math.cos(p1) + bx)
    return math.degrees(p3), (math.degrees(l3) + 540) % 360 - 180


def trajeto_circulo_maximo(lat1, lon1, lat2, lon2, n=120):
    """Pontos (lat, lon) ao longo do círculo máximo, com longitude 'desenrolada'
    para não quebrar a linha ao cruzar o meridiano de 180°."""
    def vec(lat, lon):
        p, l = math.radians(lat), math.radians(lon)
        return (math.cos(p) * math.cos(l), math.cos(p) * math.sin(l), math.sin(p))

    v1, v2 = vec(lat1, lon1), vec(lat2, lon2)
    dot = max(-1.0, min(1.0, sum(x * y for x, y in zip(v1, v2))))
    omega = math.acos(dot)
    if omega < 1e-9 or abs(math.sin(omega)) < 1e-9:
        return [(lat1, lon1), (lat2, lon2)]

    pts = []
    for i in range(n + 1):
        t = i / n
        k1 = math.sin((1 - t) * omega) / math.sin(omega)
        k2 = math.sin(t * omega) / math.sin(omega)
        x, y, z = (k1 * v1[j] + k2 * v2[j] for j in range(3))
        lat = math.degrees(math.atan2(z, math.hypot(x, y)))
        lon = math.degrees(math.atan2(y, x))
        if pts:
            while lon - pts[-1][1] > 180:
                lon -= 360
            while lon - pts[-1][1] < -180:
                lon += 360
        pts.append((lat, lon))
    return pts


# ──────────────────────────────────────────────────────────────────────────
#  LEITURA DE COORDENADAS E BUSCA DE LUGARES
# ──────────────────────────────────────────────────────────────────────────

_NUM = r"[-+−]?\d+(?:[.,]\d+)?"
_DMS = re.compile(
    rf"({_NUM})\s*°\s*(?:(\d+(?:[.,]\d+)?)\s*['′’]\s*)?"
    rf"(?:(\d+(?:[.,]\d+)?)\s*(?:\"|''|″|”)\s*)?([NSLEOW])?",
    re.I,
)
_DEC = re.compile(rf"({_NUM})\s*°?\s*([NSLEOW])?(?![\w.,]*\d)", re.I)


def _f(txt):
    return float(txt.replace(",", ".").replace("−", "-"))


def _aplicar_hemisferio(valor, hemi):
    if hemi and hemi.upper() in ("S", "W", "O"):
        return -abs(valor)
    if hemi and hemi.upper() in ("N", "L", "E"):
        return abs(valor)
    return valor


def ler_coordenada(texto):
    """Retorna (lat, lon) se o texto for uma coordenada; None se parecer nome de lugar.
    Levanta ValueError se parecer coordenada mas estiver inválida."""
    t = texto.strip().replace("º", "°").replace("˚", "°")
    if not re.search(r"\d", t):
        return None
    # Se sobrar muita letra além dos hemisférios, é nome de lugar
    sem_hemi = re.sub(r"\b[NSLEOW]\b", "", t, flags=re.I)
    if re.search(r"[A-Za-zÀ-ÿ]{2,}", sem_hemi):
        return None

    valores = []  # (valor, hemisfério)
    achados = list(_DMS.finditer(t))
    if len(achados) >= 2:
        for m in achados[:2]:
            graus = _f(m.group(1))
            sinal = -1 if graus < 0 or m.group(1).strip().startswith(("-", "−")) else 1
            v = abs(graus) + (_f(m.group(2)) / 60 if m.group(2) else 0) \
                + (_f(m.group(3)) / 3600 if m.group(3) else 0)
            valores.append((sinal * v, m.group(4)))
    else:
        if ";" in t:
            partes = [p for p in t.split(";") if p.strip()]
        elif t.count(",") == 1 and not re.search(r"\d,\d", t.replace(", ", " ")):
            partes = t.split(",")
        else:
            partes = None
        if partes and len(partes) == 2:
            for p in partes:
                m = re.search(rf"({_NUM})\s*°?\s*([NSLEOW])?", p, re.I)
                if not m:
                    raise ValueError("Coordenada inválida.")
                valores.append((_f(m.group(1)), m.group(2)))
        else:
            for m in _DEC.finditer(t):
                valores.append((_f(m.group(1)), m.group(2)))
            if len(valores) == 1 and "," in t and ";" not in t:
                a, b = t.split(",", 1)  # ex.: "3,60"
                valores = [(_f(a), None), (_f(b), None)]

    if len(valores) != 2:
        raise ValueError(
            "Não entendi a coordenada. Use, por exemplo: -3.119, -60.021 "
            "ou 3°07'08\"S 60°01'18\"W"
        )

    (v1, h1), (v2, h2) = valores
    h1u, h2u = (h1 or "").upper(), (h2 or "").upper()
    # Se vier "longitude, latitude" com letras, reordena
    if h1u in ("L", "E", "O", "W") and h2u in ("N", "S"):
        (v1, h1), (v2, h2) = (v2, h2), (v1, h1)
    lat, lon = _aplicar_hemisferio(v1, h1), _aplicar_hemisferio(v2, h2)

    if not -90 <= lat <= 90:
        raise ValueError(f"Latitude {lat:g} fora do intervalo (-90 a 90).")
    if not -180 <= lon <= 180:
        raise ValueError(f"Longitude {lon:g} fora do intervalo (-180 a 180).")
    return lat, lon


def buscar_lugar(nome):
    """Geocodifica via Nominatim (OpenStreetMap). Retorna (lat, lon, nome_completo)."""
    url = ("https://nominatim.openstreetmap.org/search?"
           + urllib.parse.urlencode({"q": nome, "format": "json", "limit": 1}))
    req = urllib.request.Request(
        url, headers={"User-Agent": "calculadora-distancia-geodesica/2.0"})
    try:
        with urllib.request.urlopen(req, timeout=12) as r:
            dados = json.load(r)
    except Exception as e:
        raise RuntimeError(
            f"Sem conexão com o serviço de busca ({e}). "
            "Digite as coordenadas diretamente."
        )
    if not dados:
        raise ValueError(f"Não encontrei “{nome}”. Tente incluir cidade e país.")
    d = dados[0]
    return float(d["lat"]), float(d["lon"]), d.get("display_name", nome)


# ──────────────────────────────────────────────────────────────────────────
#  FORMATAÇÃO
# ──────────────────────────────────────────────────────────────────────────

def fmt_num(v, casas=2):
    s = f"{v:,.{casas}f}"
    return s.replace(",", "X").replace(".", ",").replace("X", ".")


def fmt_dms(lat, lon):
    def um(v, pos, neg):
        h = pos if v >= 0 else neg
        v = abs(v)
        g = int(v)
        m = int((v - g) * 60)
        s = (v - g - m / 60) * 3600
        return f"{g}°{m:02d}'{s:04.1f}\"{h}"
    return f"{um(lat, 'N', 'S')}  {um(lon, 'L', 'O')}"


_ROSA = ["N", "NNE", "NE", "ENE", "L", "ESE", "SE", "SSE",
         "S", "SSO", "SO", "OSO", "O", "ONO", "NO", "NNO"]


def fmt_azimute(graus):
    return f"{fmt_num(graus, 1)}°  ({_ROSA[int((graus + 11.25) // 22.5) % 16]})"


def fmt_tempo(horas):
    total_min = int(round(horas * 60))
    h, m = divmod(total_min, 60)
    return f"{h} h {m:02d} min" if h else f"{m} min"


def calcular(a, b):
    lat1, lon1 = a[0], a[1]
    lat2, lon2 = b[0], b[1]

    esf = haversine_km(lat1, lon1, lat2, lon2)
    vin = vincenty_inverso(lat1, lon1, lat2, lon2)

    if _geopy_geodesic is not None:
        elip = _geopy_geodesic((lat1, lon1), (lat2, lon2)).kilometers
        metodo = "geopy (Karney)"
    elif vin is not None:
        elip = vin[0] / 1000
        metodo = "Vincenty"
    else:
        elip, metodo = esf, "esférico (pontos quase antípodas)"

    if vin is not None:
        az_ini, az_fim = vin[1], vin[2]
    else:
        az_ini = azimute_esferico(lat1, lon1, lat2, lon2)
        az_fim = (azimute_esferico(lat2, lon2, lat1, lon1) + 180) % 360

    return {
        "a": a, "b": b,
        "esferica_km": esf, "elipsoidal_km": elip, "metodo": metodo,
        "azimute_ini": az_ini, "azimute_fim": az_fim,
        "medio": ponto_medio(lat1, lon1, lat2, lon2),
        "trajeto": trajeto_circulo_maximo(lat1, lon1, lat2, lon2),
    }


# ──────────────────────────────────────────────────────────────────────────
#  INTERFACE
# ──────────────────────────────────────────────────────────────────────────

BG = "#0b2533"        # azul-marinho de carta náutica
PAINEL = "#12384b"
PAINEL_2 = "#0e2e3f"
LINHA = "#1f4d63"
TEXTO = "#e8f1f4"
SUAVE = "#8fb1bf"
ROTA = "#f2b33d"      # âmbar
PONTO_B = "#ff7a6b"
PONTO_A = "#6fe0c5"
ERRO = "#ff8f84"

FONTE = "Segoe UI"


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Distância Geodésica")
        self.configure(bg=BG)
        self.minsize(900, 640)
        self.geometry("1020x700")
        self.resultado = None
        self._montar()
        self.bind("<Return>", lambda e: self.iniciar())
        self.bind("<Escape>", lambda e: self.limpar())

    # ----- construção da tela -----
    def _montar(self):
        raiz = tk.Frame(self, bg=BG)
        raiz.pack(fill="both", expand=True, padx=26, pady=22)
        raiz.columnconfigure(0, weight=5, uniform="c")
        raiz.columnconfigure(1, weight=6, uniform="c")
        raiz.rowconfigure(2, weight=1)

        tk.Label(raiz, text="Distância entre dois pontos da Terra", bg=BG, fg=TEXTO,
                 font=(FONTE, 20, "bold")).grid(row=0, column=0, columnspan=2, sticky="w")
        tk.Label(raiz, bg=BG, fg=SUAVE, font=(FONTE, 10), justify="left",
                 text="Digite coordenadas (-3.119, -60.021  ou  3°07'08\"S 60°01'18\"W) "
                      "ou o nome de um lugar.").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(2, 16))

        # coluna esquerda: entradas + resultados
        esq = tk.Frame(raiz, bg=BG)
        esq.grid(row=2, column=0, sticky="nsew", padx=(0, 14))
        esq.columnconfigure(0, weight=1)

        self.ent_a, self.info_a = self._campo(esq, 0, "Ponto A", PONTO_A, "Manaus, Amazonas")
        self.ent_b, self.info_b = self._campo(esq, 1, "Ponto B", PONTO_B, "Curitiba, Paraná")

        barra = tk.Frame(esq, bg=BG)
        barra.grid(row=2, column=0, sticky="ew", pady=(4, 14))
        self.btn_calc = self._botao(barra, "Calcular", self.iniciar, destaque=True)
        self.btn_calc.pack(side="left")
        self._botao(barra, "Inverter A ⇄ B", self.inverter).pack(side="left", padx=8)
        self._botao(barra, "Limpar", self.limpar).pack(side="left")

        self.status = tk.Label(esq, text="", bg=BG, fg=SUAVE, font=(FONTE, 9),
                               anchor="w", justify="left", wraplength=380)
        self.status.grid(row=3, column=0, sticky="ew")

        # coluna direita: distância principal + mapa
        dir_ = tk.Frame(raiz, bg=BG)
        dir_.grid(row=2, column=1, sticky="nsew")
        dir_.columnconfigure(0, weight=1)
        dir_.rowconfigure(1, weight=1)

        topo = tk.Frame(dir_, bg=PAINEL, highlightbackground=LINHA, highlightthickness=1)
        topo.grid(row=0, column=0, sticky="ew")
        tk.Label(topo, text="Distância elipsoidal (WGS-84)", bg=PAINEL, fg=SUAVE,
                 font=(FONTE, 10)).pack(anchor="w", padx=18, pady=(14, 0))
        self.lbl_grande = tk.Label(topo, text="—", bg=PAINEL, fg=ROTA,
                                   font=(FONTE, 38, "bold"))
        self.lbl_grande.pack(anchor="w", padx=18)
        self.lbl_metodo = tk.Label(topo, text="", bg=PAINEL, fg=SUAVE, font=(FONTE, 9))
        self.lbl_metodo.pack(anchor="w", padx=18, pady=(0, 14))

        self.mapa = tk.Canvas(dir_, bg=PAINEL_2, highlightbackground=LINHA,
                              highlightthickness=1, height=250)
        self.mapa.grid(row=1, column=0, sticky="nsew", pady=(14, 0))
        self.mapa.bind("<Configure>", lambda e: self.desenhar_mapa())

        # tabela de resultados (largura total)
        self.tabela = tk.Frame(raiz, bg=PAINEL, highlightbackground=LINHA,
                               highlightthickness=1)
        self.tabela.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(14, 0))
        self.tabela.columnconfigure((1, 3), weight=1)
        self.celulas = {}
        itens = [
            ("esf", "Distância esférica (Haversine)"), ("dif", "Diferença esfera × elipsoide"),
            ("mi", "Em milhas"), ("nmi", "Em milhas náuticas"),
            ("az1", "Azimute inicial A → B"), ("az2", "Azimute final (chegada em B)"),
            ("med", "Ponto médio"), ("voo", "Tempo de voo a 850 km/h"),
        ]
        for i, (chave, rotulo) in enumerate(itens):
            lin, col = divmod(i, 2)
            tk.Label(self.tabela, text=rotulo, bg=PAINEL, fg=SUAVE, font=(FONTE, 9),
                     anchor="w").grid(row=lin * 2, column=col * 2, columnspan=2,
                                      sticky="w", padx=18, pady=(10 if lin == 0 else 6, 0))
            v = tk.Label(self.tabela, text="—", bg=PAINEL, fg=TEXTO,
                         font=(FONTE, 12, "bold"), anchor="w")
            v.grid(row=lin * 2 + 1, column=col * 2, columnspan=2, sticky="w",
                   padx=18, pady=(0, 6 if lin < 3 else 12))
            self.celulas[chave] = v
        self._botao(self.tabela, "Copiar resultado", self.copiar).grid(
            row=1, column=4, rowspan=2, padx=18, sticky="e")

        self.ent_a.focus_set()

    def _campo(self, pai, linha, titulo, cor, exemplo):
        cartao = tk.Frame(pai, bg=PAINEL, highlightbackground=LINHA, highlightthickness=1)
        cartao.grid(row=linha, column=0, sticky="ew", pady=(0, 12))
        cartao.columnconfigure(0, weight=1)
        cab = tk.Frame(cartao, bg=PAINEL)
        cab.grid(row=0, column=0, sticky="ew", padx=16, pady=(12, 0))
        tk.Label(cab, text="●", bg=PAINEL, fg=cor, font=(FONTE, 12)).pack(side="left")
        tk.Label(cab, text=" " + titulo, bg=PAINEL, fg=TEXTO,
                 font=(FONTE, 11, "bold")).pack(side="left")
        ent = tk.Entry(cartao, bg=PAINEL_2, fg=TEXTO, insertbackground=TEXTO,
                       relief="flat", font=(FONTE, 12), highlightthickness=1,
                       highlightbackground=LINHA, highlightcolor=cor)
        ent.grid(row=1, column=0, sticky="ew", padx=16, pady=(8, 0), ipady=7)
        ent.insert(0, exemplo)
        info = tk.Label(cartao, text=" ", bg=PAINEL, fg=SUAVE, font=(FONTE, 9),
                        anchor="w", justify="left", wraplength=370)
        info.grid(row=2, column=0, sticky="ew", padx=16, pady=(6, 12))
        return ent, info

    def _botao(self, pai, texto, comando, destaque=False):
        bg, fg, ativo = (ROTA, "#2a1d00", "#ffc75c") if destaque else (PAINEL, TEXTO, LINHA)
        b = tk.Button(pai, text=texto, command=comando, bg=bg, fg=fg, activebackground=ativo,
                      activeforeground=fg, relief="flat", bd=0, cursor="hand2",
                      font=(FONTE, 10, "bold"), padx=16, pady=8,
                      highlightthickness=0 if destaque else 1, highlightbackground=LINHA)
        return b

    # ----- ações -----
    def iniciar(self):
        ta, tb = self.ent_a.get().strip(), self.ent_b.get().strip()
        if not ta or not tb:
            self._status("Preencha os dois pontos.", erro=True)
            return
        self.btn_calc.config(state="disabled", text="Calculando…")
        self._status("Calculando…")
        threading.Thread(target=self._trabalho, args=(ta, tb), daemon=True).start()

    def _resolver(self, texto):
        coord = ler_coordenada(texto)
        if coord:
            return coord[0], coord[1], "Coordenada informada"
        return buscar_lugar(texto)

    def _trabalho(self, ta, tb):
        try:
            a = self._resolver(ta)
            if a[2] != "Coordenada informada":
                time.sleep(1.1)  # exigência de uso do Nominatim
            b = self._resolver(tb)
            res = calcular(a, b)
            res["nome_a"], res["nome_b"] = a[2], b[2]
            self.after(0, self._mostrar, res)
        except Exception as e:
            msg = str(e)
            self.after(0, self._falhou, msg)

    def _falhou(self, msg):
        self.btn_calc.config(state="normal", text="Calcular")
        self._status(msg, erro=True)

    def _mostrar(self, r):
        self.btn_calc.config(state="normal", text="Calcular")
        self.resultado = r
        (la, oa, _), (lb, ob, _) = r["a"], r["b"]
        self.info_a.config(text=f"{fmt_num(la, 5)}, {fmt_num(oa, 5)}\n{fmt_dms(la, oa)}\n{self._curto(r['nome_a'])}")
        self.info_b.config(text=f"{fmt_num(lb, 5)}, {fmt_num(ob, 5)}\n{fmt_dms(lb, ob)}\n{self._curto(r['nome_b'])}")

        km = r["elipsoidal_km"]
        self.lbl_grande.config(text=f"{fmt_num(km)} km")
        self.lbl_metodo.config(text=f"Método: {r['metodo']}")
        c = self.celulas
        c["esf"].config(text=f"{fmt_num(r['esferica_km'])} km")
        c["dif"].config(text=f"{fmt_num(abs(r['esferica_km'] - km))} km  "
                             f"({fmt_num(abs(r['esferica_km'] - km) / km * 100 if km else 0, 3)}%)")
        c["mi"].config(text=f"{fmt_num(km / 1.609344)} mi")
        c["nmi"].config(text=f"{fmt_num(km / 1.852)} nmi")
        c["az1"].config(text=fmt_azimute(r["azimute_ini"]))
        c["az2"].config(text=fmt_azimute(r["azimute_fim"]))
        c["med"].config(text=f"{fmt_num(r['medio'][0], 4)}, {fmt_num(r['medio'][1], 4)}")
        c["voo"].config(text=fmt_tempo(km / 850))
        self._status("Pronto.")
        self.desenhar_mapa()

    @staticmethod
    def _curto(nome):
        return nome if len(nome) <= 90 else nome[:87] + "…"

    def _status(self, texto, erro=False):
        self.status.config(text=texto, fg=ERRO if erro else SUAVE)

    def inverter(self):
        a, b = self.ent_a.get(), self.ent_b.get()
        self.ent_a.delete(0, "end"); self.ent_a.insert(0, b)
        self.ent_b.delete(0, "end"); self.ent_b.insert(0, a)
        if self.resultado:
            self.iniciar()

    def limpar(self):
        for e in (self.ent_a, self.ent_b):
            e.delete(0, "end")
        for i in (self.info_a, self.info_b):
            i.config(text=" ")
        self.resultado = None
        self.lbl_grande.config(text="—")
        self.lbl_metodo.config(text="")
        for v in self.celulas.values():
            v.config(text="—")
        self._status("")
        self.desenhar_mapa()
        self.ent_a.focus_set()

    def copiar(self):
        r = self.resultado
        if not r:
            return
        c = self.celulas
        linhas = [
            f"A: {fmt_num(r['a'][0], 5)}, {fmt_num(r['a'][1], 5)}",
            f"B: {fmt_num(r['b'][0], 5)}, {fmt_num(r['b'][1], 5)}",
            f"Distância elipsoidal (WGS-84): {fmt_num(r['elipsoidal_km'])} km",
            f"Distância esférica (Haversine): {c['esf'].cget('text')}",
            f"Milhas: {c['mi'].cget('text')} | Milhas náuticas: {c['nmi'].cget('text')}",
            f"Azimute inicial: {c['az1'].cget('text')}",
            f"Azimute final: {c['az2'].cget('text')}",
            f"Ponto médio: {c['med'].cget('text')}",
        ]
        self.clipboard_clear()
        self.clipboard_append("\n".join(linhas))
        self._status("Resultado copiado para a área de transferência.")

    # ----- mapa esquemático -----
    def desenhar_mapa(self):
        cv = self.mapa
        cv.delete("all")
        w, h = cv.winfo_width(), cv.winfo_height()
        if w < 50 or h < 50:
            return
        if not self.resultado:
            cv.create_text(w / 2, h / 2, fill=SUAVE, font=(FONTE, 11),
                           text="O trajeto mais curto aparece aqui depois do cálculo.")
            return

        r = self.resultado
        trilha = r["trajeto"]
        lats = [p[0] for p in trilha]
        lons = [p[1] for p in trilha]
        lat_min, lat_max = min(lats), max(lats)
        lon_min, lon_max = min(lons), max(lons)
        lat_c, lon_c = (lat_min + lat_max) / 2, (lon_min + lon_max) / 2
        kx = max(0.15, math.cos(math.radians(lat_c)))

        dw = max((lon_max - lon_min) * kx, 0.5)
        dh = max(lat_max - lat_min, 0.5)
        margem = 46
        esc = min((w - 2 * margem) / dw, (h - 2 * margem) / dh)

        def X(lon): return w / 2 + (lon - lon_c) * kx * esc
        def Y(lat): return h / 2 - (lat - lat_c) * esc

        # grade de coordenadas
        lon_vis = (w / 2) / (kx * esc)
        lat_vis = (h / 2) / esc
        passo = next((p for p in (0.1, 0.25, 0.5, 1, 2, 5, 10, 15, 30, 45)
                      if (2 * lat_vis) / p <= 7), 90)
        g = math.floor((lat_c - lat_vis) / passo) * passo
        while g <= lat_c + lat_vis:
            cv.create_line(0, Y(g), w, Y(g), fill=LINHA)
            cv.create_text(6, Y(g) - 7, anchor="w", fill=SUAVE, font=(FONTE, 8),
                           text=f"{abs(g):g}°{'N' if g >= 0 else 'S'}")
            g += passo
        g = math.floor((lon_c - lon_vis) / passo) * passo
        while g <= lon_c + lon_vis:
            gn = (g + 540) % 360 - 180
            cv.create_line(X(g), 0, X(g), h, fill=LINHA)
            cv.create_text(X(g) + 4, h - 10, anchor="w", fill=SUAVE, font=(FONTE, 8),
                           text=f"{abs(gn):g}°{'L' if gn >= 0 else 'O'}")
            g += passo

        # rota
        coords = []
        for la, lo in trilha:
            coords += [X(lo), Y(la)]
        cv.create_line(*coords, fill=ROTA, width=3, smooth=True)

        # pontos
        for (lat, lon, _), cor, letra in ((r["a"], PONTO_A, "A"), (r["b"], PONTO_B, "B")):
            lo = trilha[0][1] if letra == "A" else trilha[-1][1]
            x, y = X(lo), Y(lat)
            cv.create_oval(x - 7, y - 7, x + 7, y + 7, fill=cor, outline=PAINEL_2, width=2)
            cv.create_text(x, y - 18, text=letra, fill=cor, font=(FONTE, 11, "bold"))

        # rótulo da distância no meio da rota
        mid = trilha[len(trilha) // 2]
        cv.create_text(X(mid[1]), Y(mid[0]) + 18, fill=ROTA, font=(FONTE, 10, "bold"),
                       text=f"{fmt_num(r['elipsoidal_km'], 0)} km")


if __name__ == "__main__":
    App().mainloop()
