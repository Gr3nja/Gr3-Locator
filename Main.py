import csv
import datetime
import io
import json
import os
import socket
import threading
import webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from urllib.parse import urlparse

import requests
import customtkinter as ctk
from tkintermapview import TkinterMapView
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
from reportlab.lib.units import mm
from reportlab.platypus import (
    SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, HRFlowable
)

import sys
import os
import multiprocessing

def resource_path(relative_path: str) -> str:
    """PyInstaller onefile対応"""
    if getattr(sys, "frozen", False):
        base_path = sys._MEIPASS
    else:
        base_path = os.path.abspath(".")
    return os.path.join(base_path, relative_path)

IS_FROZEN = getattr(sys, "frozen", False)

# Windows DPI安定化（UI崩れ防止）
if sys.platform == "win32":
    try:
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass


ctk.set_appearance_mode("dark")

# ── カラーパレット ───────────────────────────────────────
BG     = "#0f0f0f"
PANEL  = "#161616"
PANEL2 = "#1c1c1c"
LINE   = "#2a2a2a"
ACC    = "#82af3c"
TXT    = "#f0f0f0"
SUB    = "#666666"
OK     = "#4caf7d"
ERR    = "#e05252"
WARN   = "#f0a040"
HEAD   = "#888888"

TILE_OSM       = "https://a.tile.openstreetmap.org/{z}/{x}/{y}.png"
TILE_SATELLITE = "https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}"

# ── ポートリスト ────────────────────────────────────────
PORTS = [
    (21,   "FTP"),
    (22,   "SSH"),
    (23,   "Telnet"),
    (25,   "SMTP"),
    (53,   "DNS"),
    (80,   "HTTP"),
    (110,  "POP3"),
    (143,  "IMAP"),
    (443,  "HTTPS"),
    (445,  "SMB"),
    (3306, "MySQL"),
    (3389, "RDP"),
    (5432, "PostgreSQL"),
    (6379, "Redis"),
    (8080, "HTTP-Alt"),
    (8443, "HTTPS-Alt"),
    (27017,"MongoDB"),
]

# ── 情報セクション ──────────────────────────────────────
SECTIONS = {
    "基本情報": [
        ("IPアドレス",    "query",       ACC),
        ("ホスト名",      "reverse",     TXT),
        ("回線種別",      "type",        TXT),
    ],
    "地理情報": [
        ("国",            "country",     TXT),
        ("国コード",      "countryCode", SUB),
        ("地域",          "regionName",  TXT),
        ("都市",          "city",        TXT),
        ("郵便番号",      "zip",         TXT),
        ("緯度",          "lat",         TXT),
        ("経度",          "lon",         TXT),
        ("タイムゾーン",  "timezone",    TXT),
        ("UTCオフセット", "offset",      TXT),
        ("現地時刻",      "_local",      SUB),
    ],
    "ネットワーク": [
        ("ISP",           "isp",         TXT),
        ("組織",          "org",         TXT),
        ("AS番号",        "as",          TXT),
        ("AS名",          "asname",      SUB),
    ],
    "フラグ": [
        ("モバイル",      "mobile",      TXT),
        ("プロキシ/VPN",  "proxy",       TXT),
        ("ホスティング",  "hosting",     TXT),
    ],
}


# ════════════════════════════════════════════════════════
class App(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title("Gr3 Locator")
        self.geometry("1200x700")
        self.minsize(1000, 620)
        self.configure(fg_color=BG)

        self._marker     = None
        self._bulk_markers: list = []
        self._last_lat   = 35.6895
        self._last_lon   = 139.6917
        self._mode       = "ip"       # "ip" | "url"
        self._current_data: dict | None = None
        self._history: list[dict] = []
        self._history_file = Path.home() / ".ip_locator_history.json"
        self._load_history()
        self._build()
        self.after(300, self._protect_window)

    # ── 履歴永続化 ───────────────────────────────────────
    def _load_history(self):
        try:
            if self._history_file.exists():
                self._history = json.loads(self._history_file.read_text())[:50]
        except Exception:
            self._history = []

    def _save_history(self):
        try:
            self._history_file.write_text(json.dumps(self._history[:50]))
        except Exception:
            pass

    def _protect_window(self):
        if sys.platform != 'win32':
            return
        try:
            hwnd = ctypes.windll.user32.GetParent(self.winfo_id())
            if not hwnd:
                hwnd = self.winfo_id()
            _apply_capture_protection(hwnd)
            WNDENUMPROC = ctypes.WINFUNCTYPE(
                ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
            def _cb(child, _):
                _apply_capture_protection(child)
                return True
            ctypes.windll.user32.EnumChildWindows(hwnd, WNDENUMPROC(_cb), 0)
        except Exception:
            pass

    # ── UI構築 ───────────────────────────────────────────
    def _build(self):
        # 左パネル
        left = ctk.CTkFrame(self, fg_color=PANEL, corner_radius=0, width=290)
        left.pack(side="left", fill="y")
        left.pack_propagate(False)
        self._build_left(left)

        # 右エリア
        right = ctk.CTkFrame(self, fg_color=BG, corner_radius=0)
        right.pack(side="left", fill="both", expand=True)
        self._build_right(right)

    # ── 左パネル ─────────────────────────────────────────
    def _build_left(self, parent):
        # タイトル
        ctk.CTkLabel(parent, text="Gr3 Locator",
                     font=ctk.CTkFont(size=15, weight="bold"),
                     text_color=TXT).pack(anchor="w", padx=20, pady=(20, 2))
        ctk.CTkLabel(parent, text="調査・分析ツール",
                     font=ctk.CTkFont(size=11), text_color=SUB).pack(anchor="w", padx=20)

        self._divider(parent)

        # モード切替
        row = ctk.CTkFrame(parent, fg_color="transparent")
        row.pack(fill="x", padx=20, pady=(0, 8))
        self._btn_ip = ctk.CTkButton(
            row, text="IP", width=80, height=28, corner_radius=6,
            font=ctk.CTkFont(size=11, weight="bold"),
            fg_color=ACC, hover_color="#6a9230", text_color="white",
            command=lambda: self._switch_mode("ip"))
        self._btn_ip.pack(side="left", padx=(0, 4))
        self._btn_url = ctk.CTkButton(
            row, text="URL / ドメイン", width=140, height=28, corner_radius=6,
            font=ctk.CTkFont(size=11),
            fg_color="#222", hover_color="#2a2a2a",
            border_color=LINE, border_width=1, text_color=SUB,
            command=lambda: self._switch_mode("url"))
        self._btn_url.pack(side="left")

        # 入力
        self.entry = ctk.CTkEntry(
            parent, placeholder_text="8.8.8.8",
            font=ctk.CTkFont(size=13),
            fg_color="#111", border_color=LINE,
            text_color=TXT, height=38, corner_radius=6)
        self.entry.pack(fill="x", padx=20)
        self.entry.bind("<Return>", lambda _: self._go())

        self._resolved_lbl = ctk.CTkLabel(
            parent, text="", font=ctk.CTkFont(size=10),
            text_color=WARN, anchor="w")
        self._resolved_lbl.pack(fill="x", padx=22)

        self.btn = ctk.CTkButton(
            parent, text="検索", height=38, corner_radius=6,
            fg_color=ACC, hover_color="#6a9230",
            font=ctk.CTkFont(size=13, weight="bold"),
            command=self._go)
        self.btn.pack(fill="x", padx=20, pady=(8, 4))

        ctk.CTkButton(
            parent, text="自分のIPを調べる", height=30, corner_radius=6,
            fg_color="transparent", text_color=SUB,
            border_color=LINE, border_width=1, hover_color="#222",
            font=ctk.CTkFont(size=11),
            command=self._my_ip).pack(fill="x", padx=20)

        self.status = ctk.CTkLabel(
            parent, text="", font=ctk.CTkFont(size=11),
            text_color=SUB, anchor="w", wraplength=250)
        self.status.pack(fill="x", padx=20, pady=(8, 0))

        self._divider(parent)

        # 情報スクロールエリア
        scroll = ctk.CTkScrollableFrame(
            parent, fg_color="transparent",
            scrollbar_button_color=LINE,
            scrollbar_button_hover_color="#444")
        scroll.pack(fill="both", expand=True)
        self._info_labels = {}
        for section, fields in SECTIONS.items():
            ctk.CTkLabel(scroll, text=section.upper(),
                         font=ctk.CTkFont(size=9, weight="bold"),
                         text_color=HEAD, anchor="w"
                         ).pack(fill="x", padx=20, pady=(12, 3))
            ctk.CTkFrame(scroll, fg_color=LINE, height=1).pack(fill="x", padx=20, pady=(0, 4))
            for label, key, color in fields:
                r = ctk.CTkFrame(scroll, fg_color="transparent")
                r.pack(fill="x", padx=20, pady=2)
                ctk.CTkLabel(r, text=label, width=90,
                             font=ctk.CTkFont(size=10), text_color=SUB, anchor="w"
                             ).pack(side="left")
                v = ctk.CTkLabel(r, text="—",
                                 font=ctk.CTkFont(size=11, weight="bold"),
                                 text_color=color, anchor="w", wraplength=158)
                v.pack(side="left", fill="x", expand=True)
                self._info_labels[key] = v

    # ── 右エリア ─────────────────────────────────────────
    def _build_right(self, parent):
        # ツールバー
        tb = ctk.CTkFrame(parent, fg_color=PANEL, corner_radius=0, height=44)
        tb.pack(fill="x")
        tb.pack_propagate(False)

        self._tile_seg = ctk.CTkSegmentedButton(
            tb, values=["標準", "衛星"],
            font=ctk.CTkFont(size=11),
            selected_color=ACC, selected_hover_color="#6a9230",
            unselected_color="#222", unselected_hover_color="#2a2a2a",
            text_color=TXT, height=28,
            command=self._switch_tile)
        self._tile_seg.set("標準")
        self._tile_seg.pack(side="left", padx=(12, 8), pady=8)

        ctk.CTkButton(
            tb, text="🌐 3D (Google Maps)",
            font=ctk.CTkFont(size=11),
            fg_color="transparent", text_color=SUB,
            border_color=LINE, border_width=1,
            hover_color="#1a1a1a", height=28, corner_radius=6, width=170,
            command=self._open_3d).pack(side="left", padx=4, pady=8)

        # エクスポートボタン群
        ctk.CTkButton(
            tb, text="📄 CSV",
            font=ctk.CTkFont(size=11),
            fg_color="transparent", text_color=SUB,
            border_color=LINE, border_width=1,
            hover_color="#1a1a1a", height=28, corner_radius=6, width=80,
            command=self._export_csv).pack(side="right", padx=(4, 4), pady=8)
        ctk.CTkButton(
            tb, text="📋 PDF",
            font=ctk.CTkFont(size=11),
            fg_color="transparent", text_color=SUB,
            border_color=LINE, border_width=1,
            hover_color="#1a1a1a", height=28, corner_radius=6, width=80,
            command=self._export_pdf).pack(side="right", padx=(4, 0), pady=8)
        ctk.CTkButton(
            tb, text="📋 コピー",
            font=ctk.CTkFont(size=11),
            fg_color="transparent", text_color=SUB,
            border_color=LINE, border_width=1,
            hover_color="#1a1a1a", height=28, corner_radius=6, width=90,
            command=self._copy_info).pack(side="right", padx=(4, 0), pady=8)

        # タブビュー
        tabs = ctk.CTkTabview(parent, fg_color=BG,
                              segmented_button_fg_color=PANEL,
                              segmented_button_selected_color=ACC,
                              segmented_button_selected_hover_color="#6a9230",
                              segmented_button_unselected_color=PANEL,
                              segmented_button_unselected_hover_color="#222",
                              text_color=TXT,
                              border_color=LINE, border_width=1)
        tabs.pack(fill="both", expand=True, padx=0, pady=0)

        tabs.add("🗺 マップ")
        tabs.add("⚡ ポートスキャン")
        tabs.add("🛡 脅威分析")
        tabs.add("📦 一括検索")

        self._build_tab_map(tabs.tab("🗺 マップ"))
        self._build_tab_ports(tabs.tab("⚡ ポートスキャン"))
        self._build_tab_threat(tabs.tab("🛡 脅威分析"))
        self._build_tab_bulk(tabs.tab("📦 一括検索"))

    def _build_tab_map(self, tab):
        self.map = TkinterMapView(tab, corner_radius=0)
        self.map.pack(fill="both", expand=True)
        self.map.set_position(35.6895, 139.6917)
        self.map.set_zoom(4)

    def _build_tab_ports(self, tab):
        head = ctk.CTkFrame(tab, fg_color=PANEL2, corner_radius=0, height=44)
        head.pack(fill="x")
        head.pack_propagate(False)
        ctk.CTkLabel(head, text="共通ポートのオープン状態を確認します",
                     font=ctk.CTkFont(size=11), text_color=SUB
                     ).pack(side="left", padx=14, pady=12)
        self._port_btn = ctk.CTkButton(
            head, text="スキャン開始", height=28, corner_radius=6,
            fg_color=ACC, hover_color="#6a9230",
            font=ctk.CTkFont(size=11, weight="bold"), width=120,
            command=self._start_port_scan)
        self._port_btn.pack(side="right", padx=12, pady=8)

        # ポート結果グリッド
        self._port_scroll = ctk.CTkScrollableFrame(
            tab, fg_color="transparent",
            scrollbar_button_color=LINE)
        self._port_scroll.pack(fill="both", expand=True, padx=12, pady=8)

        ctk.CTkLabel(self._port_scroll,
                     text="IPを検索してからスキャンを実行してください",
                     font=ctk.CTkFont(size=11), text_color=SUB).pack(pady=20)

    def _build_tab_threat(self, tab):
        self._threat_scroll = ctk.CTkScrollableFrame(
            tab, fg_color="transparent",
            scrollbar_button_color=LINE)
        self._threat_scroll.pack(fill="both", expand=True, padx=16, pady=12)
        ctk.CTkLabel(self._threat_scroll,
                     text="IPを検索すると脅威分析結果が表示されます",
                     font=ctk.CTkFont(size=11), text_color=SUB).pack(pady=20)

    def _build_tab_bulk(self, tab):
        head = ctk.CTkFrame(tab, fg_color=PANEL2, corner_radius=0, height=44)
        head.pack(fill="x")
        head.pack_propagate(False)
        ctk.CTkLabel(head, text="複数のIPを一括で検索しマップにピン表示します",
                     font=ctk.CTkFont(size=11), text_color=SUB
                     ).pack(side="left", padx=14)
        self._bulk_btn = ctk.CTkButton(
            head, text="一括検索", height=28, corner_radius=6,
            fg_color=ACC, hover_color="#6a9230",
            font=ctk.CTkFont(size=11, weight="bold"), width=100,
            command=self._start_bulk)
        self._bulk_btn.pack(side="right", padx=12, pady=8)
        ctk.CTkButton(
            head, text="クリア", height=28, corner_radius=6,
            fg_color="transparent", text_color=SUB,
            border_color=LINE, border_width=1,
            hover_color="#222",
            font=ctk.CTkFont(size=11), width=70,
            command=self._clear_bulk).pack(side="right", padx=(0, 4), pady=8)

        body = ctk.CTkFrame(tab, fg_color="transparent")
        body.pack(fill="both", expand=True)

        # 左: 入力テキストエリア
        left_b = ctk.CTkFrame(body, fg_color=PANEL2, width=260)
        left_b.pack(side="left", fill="y")
        left_b.pack_propagate(False)
        ctk.CTkLabel(left_b, text="IPを1行ずつ入力 (最大50件)",
                     font=ctk.CTkFont(size=10), text_color=SUB, anchor="w"
                     ).pack(fill="x", padx=12, pady=(10, 4))
        self._bulk_text = ctk.CTkTextbox(
            left_b, font=ctk.CTkFont(family="Courier", size=12),
            fg_color="#111", text_color=TXT,
            border_color=LINE, border_width=1)
        self._bulk_text.pack(fill="both", expand=True, padx=12, pady=(0, 12))

        # 右: 結果テーブル
        right_b = ctk.CTkFrame(body, fg_color="transparent")
        right_b.pack(side="left", fill="both", expand=True)
        self._bulk_result_scroll = ctk.CTkScrollableFrame(
            right_b, fg_color="transparent",
            scrollbar_button_color=LINE)
        self._bulk_result_scroll.pack(fill="both", expand=True, padx=8, pady=8)

    # ── ユーティリティ ───────────────────────────────────
    def _divider(self, parent, pady=12):
        ctk.CTkFrame(parent, fg_color=LINE, height=1
                     ).pack(fill="x", padx=20, pady=pady)

    def _switch_mode(self, mode: str):
        self._mode = mode
        self._resolved_lbl.configure(text="")
        self.entry.delete(0, "end")
        placeholders = {"ip": "8.8.8.8", "url": "https://example.com"}
        self.entry.configure(placeholder_text=placeholders[mode])
        if mode == "ip":
            self._btn_ip.configure(fg_color=ACC, text_color="white")
            self._btn_url.configure(fg_color="#222", text_color=SUB)
        else:
            self._btn_url.configure(fg_color=ACC, text_color="white")
            self._btn_ip.configure(fg_color="#222", text_color=SUB)

    def _switch_tile(self, val: str):
        if val == "衛星":
            self.map.set_tile_server(TILE_SATELLITE, max_zoom=19)
        else:
            self.map.set_tile_server(TILE_OSM, max_zoom=19)

    def _open_3d(self):
        webbrowser.open(
            f"https://www.google.com/maps/@{self._last_lat},{self._last_lon},"
            "500m/data=!3m1!1e3")

    def _set_status(self, msg: str, color: str = SUB):
        self.status.configure(text=msg, text_color=color)

    # ── メイン検索 ───────────────────────────────────────
    def _go(self):
        raw = self.entry.get().strip()
        if not raw:
            self._set_status("入力してください", ERR)
            return
        self.btn.configure(state="disabled", text="検索中…")
        self._resolved_lbl.configure(text="")
        if self._mode == "url":
            threading.Thread(target=self._resolve_then_fetch, args=(raw,), daemon=True).start()
        else:
            threading.Thread(target=self._fetch, args=(raw,), daemon=True).start()

    def _my_ip(self):
        self._switch_mode("ip")
        self._set_status("取得中…", SUB)
        def task():
            try:
                ip = requests.get("https://api.ipify.org?format=json", timeout=6).json()["ip"]
                self.after(0, lambda: (self.entry.delete(0, "end"), self.entry.insert(0, ip)))
                self._fetch(ip)
            except Exception as e:
                self.after(0, lambda: self._set_status(f"失敗: {e}", ERR))
        threading.Thread(target=task, daemon=True).start()

    def _resolve_then_fetch(self, raw: str):
        try:
            if not raw.startswith(("http://", "https://")):
                raw = "https://" + raw
            hostname = urlparse(raw).hostname or raw
            self.after(0, lambda: self._set_status(f"DNS解決中: {hostname}", SUB))
            ip = socket.gethostbyname(hostname)
            self.after(0, lambda: self._resolved_lbl.configure(
                text=f"→ {ip}", text_color=WARN))
            self._fetch(ip)
        except socket.gaierror:
            self.after(0, lambda: self._set_status("DNS解決失敗", ERR))
            self.after(0, lambda: self.btn.configure(state="normal", text="検索"))
        except Exception as e:
            self.after(0, lambda: self._set_status(f"エラー: {e}", ERR))
            self.after(0, lambda: self.btn.configure(state="normal", text="検索"))

    def _fetch(self, ip: str):
        try:
            fields = ("status,message,country,countryCode,region,regionName,"
                      "city,zip,lat,lon,timezone,offset,isp,org,as,asname,"
                      "reverse,mobile,proxy,hosting,query")
            url = f"http://ip-api.com/json/{ip}?fields={fields}&lang=ja"
            d = requests.get(url, timeout=8).json()
            if d.get("status") != "success":
                self.after(0, lambda: self._set_status(d.get("message", "エラー"), ERR))
            else:
                self.after(0, lambda: self._on_result(d))
        except Exception as e:
            self.after(0, lambda: self._set_status(f"接続エラー: {e}", ERR))
        finally:
            self.after(0, lambda: self.btn.configure(state="normal", text="検索"))

    def _on_result(self, d: dict):
        # 後処理
        offset_sec = d.get("offset", 0)
        offset_h   = offset_sec // 3600
        offset_m   = abs(offset_sec % 3600) // 60
        local_t    = datetime.datetime.utcnow() + datetime.timedelta(seconds=offset_sec)
        d["_local"]  = local_t.strftime("%H:%M:%S (%Y-%m-%d)")
        d["offset"]  = f"UTC{'+' if offset_h >= 0 else ''}{offset_h}:{offset_m:02d}"
        bmap = {True: "はい", False: "いいえ"}
        for bk in ("mobile", "proxy", "hosting"):
            d[bk] = bmap.get(d.get(bk), "—")
        if d.get("hosting") == "はい":
            d["type"] = "ホスティング / DC"
        elif d.get("proxy") == "はい":
            d["type"] = "プロキシ / VPN"
        elif d.get("mobile") == "はい":
            d["type"] = "モバイル回線"
        else:
            d["type"] = "一般回線"

        self._current_data = d
        self._set_status(f"✓  {d.get('city','')}, {d.get('country','')}", OK)

        # 情報ラベル更新
        for key, lbl in self._info_labels.items():
            val = d.get(key, "—")
            lbl.configure(text=str(val) if val not in ("", None) else "—")

        # 履歴
        self._history = [h for h in self._history if h.get("query") != d.get("query")]
        self._history.insert(0, d)
        self._save_history()

        # マップ
        lat, lon = d["lat"], d["lon"]
        self._last_lat, self._last_lon = lat, lon
        self.map.set_position(lat, lon)
        self.map.set_zoom(10)
        if self._marker:
            self._marker.delete()
        self._marker = self.map.set_marker(lat, lon, text=d.get("query", ""))

        # 脅威分析を更新
        self._update_threat_tab(d)

    # ── ポートスキャン ───────────────────────────────────
    def _start_port_scan(self):
        if not self._current_data:
            self._set_status("先にIPを検索してください", WARN)
            return
        ip = self._current_data.get("query", "")
        self._port_btn.configure(state="disabled", text="スキャン中…")

        for w in self._port_scroll.winfo_children():
            w.destroy()

        self._render_port_row(self._port_scroll, "ポート", "サービス", "状態", header=True)

        self._port_results: dict[int, str] = {}
        threading.Thread(target=self._do_port_scan, args=(ip,), daemon=True).start()

    def _do_port_scan(self, ip: str):
        def check(port_name):
            port, name = port_name
            try:
                s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                s.settimeout(1.0)
                result = s.connect_ex((ip, port))
                s.close()
                return port, name, result == 0
            except Exception:
                return port, name, False

        with ThreadPoolExecutor(max_workers=20) as ex:
            futures = {ex.submit(check, pn): pn for pn in PORTS}
            for f in as_completed(futures):
                port, name, is_open = f.result()
                self.after(0, lambda p=port, n=name, o=is_open:
                           self._render_port_row(self._port_scroll, str(p), n,
                                                 "OPEN" if o else "closed", open=o))

        self.after(0, lambda: self._port_btn.configure(state="normal", text="スキャン開始"))
        self.after(0, lambda: self._set_status("ポートスキャン完了", OK))

    def _render_port_row(self, parent, port, service, state, header=False, open=False):
        row = ctk.CTkFrame(parent,
                           fg_color="#1e1e1e" if header else ("transparent" if not open else "#1a2a1a"),
                           corner_radius=4)
        row.pack(fill="x", pady=1)
        color_state = HEAD if header else (OK if open else SUB)
        font = ctk.CTkFont(size=10, weight="bold" if header else "normal")
        for text, width in [(port, 60), (service, 120), (state, 80)]:
            ctk.CTkLabel(row, text=text, width=width,
                         font=font,
                         text_color=HEAD if header else (OK if (open and text == state) else TXT),
                         anchor="w").pack(side="left", padx=8, pady=4)

    def _update_threat_tab(self, d: dict):
        for w in self._threat_scroll.winfo_children():
            w.destroy()


        score = 0
        reasons = []
        if d.get("proxy") == "はい":
            score += 40
            reasons.append(("プロキシ/VPN検出", WARN))
        if d.get("hosting") == "はい":
            score += 30
            reasons.append(("ホスティング/DC IP", WARN))
        if d.get("mobile") == "はい":
            score += 5
            reasons.append(("モバイル回線", SUB))
        if not d.get("reverse"):
            score += 10
            reasons.append(("逆引きホスト名なし", SUB))
        if score == 0:
            reasons.append(("特記事項なし", OK))

        score = min(score, 100)
        score_color = OK if score < 30 else (WARN if score < 60 else ERR)
        level = "低リスク" if score < 30 else ("中リスク" if score < 60 else "高リスク")


        score_frame = ctk.CTkFrame(self._threat_scroll, fg_color=PANEL2, corner_radius=8)
        score_frame.pack(fill="x", pady=(0, 10))
        ctk.CTkLabel(score_frame, text=f"リスクスコア",
                     font=ctk.CTkFont(size=10), text_color=SUB
                     ).pack(anchor="w", padx=14, pady=(12, 2))
        ctk.CTkLabel(score_frame, text=f"{score}  /  100  —  {level}",
                     font=ctk.CTkFont(size=22, weight="bold"),
                     text_color=score_color
                     ).pack(anchor="w", padx=14)
        bar_bg = ctk.CTkFrame(score_frame, fg_color=LINE, height=6, corner_radius=3)
        bar_bg.pack(fill="x", padx=14, pady=(6, 12))
        bar_bg.update()
        w = max(int(bar_bg.winfo_width() * score / 100), 4)
        ctk.CTkFrame(bar_bg, fg_color=score_color, height=6,
                     width=w, corner_radius=3).place(x=0, y=0)

 
        ctk.CTkLabel(self._threat_scroll, text="判定理由",
                     font=ctk.CTkFont(size=10, weight="bold"),
                     text_color=HEAD, anchor="w"
                     ).pack(fill="x", pady=(4, 6))
        for reason, color in reasons:
            r = ctk.CTkFrame(self._threat_scroll, fg_color=PANEL2, corner_radius=6)
            r.pack(fill="x", pady=2)
            ctk.CTkLabel(r, text=f"  ●  {reason}",
                         font=ctk.CTkFont(size=12),
                         text_color=color, anchor="w"
                         ).pack(fill="x", padx=8, pady=6)


        ip = d.get("query", "")
        threading.Thread(target=self._check_tor, args=(ip,), daemon=True).start()

    def _check_tor(self, ip: str):
        try:
            resp = requests.get(
                "https://check.torproject.org/torbulkexitlist", timeout=6)
            is_tor = ip in resp.text
        except Exception:
            is_tor = None

        def update():
            if is_tor is None:
                return
            r = ctk.CTkFrame(self._threat_scroll, fg_color=PANEL2, corner_radius=6)
            r.pack(fill="x", pady=2)
            label = "Tor出口ノード: 検出" if is_tor else "Tor出口ノード: なし"
            color = ERR if is_tor else OK
            ctk.CTkLabel(r, text=f"  ●  {label}",
                         font=ctk.CTkFont(size=12),
                         text_color=color, anchor="w"
                         ).pack(fill="x", padx=8, pady=6)

        self.after(0, update)

    def _start_bulk(self):
        text = self._bulk_text.get("1.0", "end").strip()
        ips  = [line.strip() for line in text.splitlines()
                if line.strip() and not line.strip().startswith("#")][:50]
        if not ips:
            self._set_status("IPを入力してください", WARN)
            return

        self._bulk_btn.configure(state="disabled", text="検索中…")
        for w in self._bulk_result_scroll.winfo_children():
            w.destroy()

        self._render_bulk_header()


        for m in self._bulk_markers:
            try: m.delete()
            except Exception: pass
        self._bulk_markers.clear()

        threading.Thread(target=self._do_bulk, args=(ips,), daemon=True).start()

    def _do_bulk(self, ips: list[str]):
        results = []
        for ip in ips:
            try:
                fields = "status,country,city,lat,lon,isp,proxy,hosting,query"
                url = f"http://ip-api.com/json/{ip}?fields={fields}&lang=ja"
                d = requests.get(url, timeout=8).json()
                if d.get("status") == "success":
                    results.append(d)
                    self.after(0, lambda d=d: self._add_bulk_row(d))
                else:
                    self.after(0, lambda ip=ip: self._add_bulk_error(ip))
            except Exception:
                self.after(0, lambda ip=ip: self._add_bulk_error(ip))

        self.after(0, lambda: self._bulk_btn.configure(state="normal", text="一括検索"))
        self.after(0, lambda: self._set_status(f"一括検索完了: {len(results)}/{len(ips)} 件", OK))

    def _render_bulk_header(self):
        row = ctk.CTkFrame(self._bulk_result_scroll, fg_color=PANEL2, corner_radius=4)
        row.pack(fill="x", pady=1)
        for text, width in [("IP", 120), ("国", 80), ("都市", 100), ("ISP", 150), ("フラグ", 100)]:
            ctk.CTkLabel(row, text=text, width=width,
                         font=ctk.CTkFont(size=10, weight="bold"),
                         text_color=HEAD, anchor="w"
                         ).pack(side="left", padx=8, pady=5)

    def _add_bulk_row(self, d: dict):
        bmap = {True: "VPN", False: ""}
        hmap = {True: "DC", False: ""}
        flags = " ".join(filter(None, [
            bmap.get(d.get("proxy"), ""),
            hmap.get(d.get("hosting"), "")
        ])) or "—"

        row = ctk.CTkFrame(self._bulk_result_scroll, fg_color="transparent", corner_radius=4)
        row.pack(fill="x", pady=1)
        for text, width, color in [
            (d.get("query", ""), 120, ACC),
            (d.get("country", "—"), 80, TXT),
            (d.get("city", "—"), 100, TXT),
            (d.get("isp", "—"), 150, SUB),
            (flags, 100, WARN if flags != "—" else SUB),
        ]:
            ctk.CTkLabel(row, text=text, width=width,
                         font=ctk.CTkFont(size=11),
                         text_color=color, anchor="w"
                         ).pack(side="left", padx=8, pady=3)
        lat, lon = d.get("lat"), d.get("lon")
        if lat and lon:
            m = self.map.set_marker(lat, lon, text=d.get("query", ""))
            self._bulk_markers.append(m)

    def _add_bulk_error(self, ip: str):
        row = ctk.CTkFrame(self._bulk_result_scroll, fg_color="transparent", corner_radius=4)
        row.pack(fill="x", pady=1)
        ctk.CTkLabel(row, text=f"{ip}  —  取得失敗",
                     font=ctk.CTkFont(size=11), text_color=ERR, anchor="w"
                     ).pack(side="left", padx=8, pady=3)

    def _clear_bulk(self):
        self._bulk_text.delete("1.0", "end")
        for w in self._bulk_result_scroll.winfo_children():
            w.destroy()
        for m in self._bulk_markers:
            try: m.delete()
            except Exception: pass
        self._bulk_markers.clear()

    # ── エクスポート ─────────────────────────────────────
    def _export_csv(self):
        if not self._current_data:
            self._set_status("先にIPを検索してください", WARN)
            return
        d = self._current_data
        filename = f"ip_report_{d.get('query','unknown').replace('.','_')}.csv"
        path = Path.home() / "Downloads" / filename
        path.parent.mkdir(exist_ok=True)
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(["項目", "値"])
            for section, fields in SECTIONS.items():
                writer.writerow([f"=== {section} ===", ""])
                for label, key, _ in fields:
                    writer.writerow([label, d.get(key, "—")])
        self._set_status(f"CSV保存: {path}", OK)

    def _export_pdf(self):
        if not self._current_data:
            self._set_status("先にIPを検索してください", WARN)
            return
        d = self._current_data
        filename = f"ip_report_{d.get('query','unknown').replace('.','_')}.pdf"
        path = str(Path.home() / "Downloads" / filename)

        doc = SimpleDocTemplate(path, pagesize=A4,
                                leftMargin=20*mm, rightMargin=20*mm,
                                topMargin=20*mm, bottomMargin=20*mm)
        styles = getSampleStyleSheet()
        story  = []

        # タイトル
        title_style = ParagraphStyle("title", parent=styles["Title"],
                                     fontSize=18, textColor=colors.HexColor("#82af3c"),
                                     spaceAfter=4)
        story.append(Paragraph("Gr3 Locator — 調査レポート", title_style))
        story.append(Paragraph(
            f"生成日時: {datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
            ParagraphStyle("sub", parent=styles["Normal"],
                           fontSize=9, textColor=colors.grey)))
        story.append(HRFlowable(width="100%", thickness=1,
                                color=colors.HexColor("#dddddd"), spaceAfter=12))

        # セクションごとにテーブル
        for section, fields in SECTIONS.items():
            story.append(Paragraph(section,
                                   ParagraphStyle("sec", parent=styles["Heading2"],
                                                  fontSize=12,
                                                  textColor=colors.HexColor("#333333"),
                                                  spaceBefore=12, spaceAfter=6)))
            rows = [["項目", "値"]]
            for label, key, _ in fields:
                rows.append([label, str(d.get(key, "—"))])
            t = Table(rows, colWidths=[50*mm, 120*mm])
            t.setStyle(TableStyle([
                ("BACKGROUND",  (0, 0), (-1, 0),  colors.HexColor("#82af3c")),
                ("TEXTCOLOR",   (0, 0), (-1, 0),  colors.white),
                ("FONTNAME",    (0, 0), (-1, 0),  "Helvetica-Bold"),
                ("FONTSIZE",    (0, 0), (-1, -1), 9),
                ("ROWBACKGROUNDS", (0, 1), (-1, -1),
                 [colors.HexColor("#f8f8f8"), colors.white]),
                ("GRID",        (0, 0), (-1, -1), 0.4, colors.HexColor("#cccccc")),
                ("LEFTPADDING", (0, 0), (-1, -1), 8),
                ("RIGHTPADDING",(0, 0), (-1, -1), 8),
                ("TOPPADDING",  (0, 0), (-1, -1), 5),
                ("BOTTOMPADDING",(0,0), (-1, -1), 5),
            ]))
            story.append(t)

        doc.build(story)
        self._set_status(f"PDF保存: {path}", OK)

    def _copy_info(self):
        if not self._current_data:
            self._set_status("先にIPを検索してください", WARN)
            return
        d = self._current_data
        lines = [f"Gr3 Locator — {datetime.datetime.now().strftime('%Y-%m-%d %H:%M')}"]
        lines.append("=" * 40)
        for section, fields in SECTIONS.items():
            lines.append(f"\n[{section}]")
            for label, key, _ in fields:
                lines.append(f"  {label:<14}: {d.get(key,'—')}")
        self.clipboard_clear()
        self.clipboard_append("\n".join(lines))
        self._set_status("クリップボードにコピーしました", OK)


def main():
    try:
        App().mainloop()
    except Exception as e:
        print("Fatal Error:", e)
        if not IS_FROZEN:
            raise

if __name__ == "__main__":
    multiprocessing.freeze_support()
    main()