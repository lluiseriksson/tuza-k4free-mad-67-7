#!/usr/bin/env python3
"""
Generate 3 publication-grade vector PDF figures for:
  "Tuza's Conjecture for K4-Free Graphs with Maximum Average Degree Below 67/7
   via Matching-Subtracted Star Reducibility"
"""
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

OUT_DIR = "/srv/work/lenovo-ym/hilo4-gen2/paper/figs"
os.makedirs(OUT_DIR, exist_ok=True)

NAVY = "#1B365D"
CRIMSON = "#C02942"
GOLD = "#D9822B"
TEAL = "#2A8C82"
SLATE = "#5B6770"
LIGHT_BG = "#F7F9FC"


def draw_graph(ax, pos, edges, matching=None, cover=None, highlight_edges=None,
               node_colors=None, labels=None, node_size=260, title="", subtitle=""):
    matching = set(tuple(sorted(e)) for e in (matching or []))
    highlight_edges = set(tuple(sorted(e)) for e in (highlight_edges or []))
    cover = set(cover or [])
    for u, v in edges:
        e = tuple(sorted((u, v)))
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        if e in matching:
            ax.plot([x1, x2], [y1, y2], color=CRIMSON, lw=3.0, zorder=2)
        elif e in highlight_edges:
            ax.plot([x1, x2], [y1, y2], color=TEAL, lw=2.3, ls="--", zorder=2)
        else:
            ax.plot([x1, x2], [y1, y2], color="#8C99A6", lw=1.3, zorder=1)
    for u, (x, y) in pos.items():
        fc = node_colors[u] if node_colors else "#FFFFFF"
        ec = GOLD if u in cover else NAVY
        lw = 2.8 if u in cover else 1.4
        ax.scatter([x], [y], s=node_size, facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3)
        if u in cover:
            ax.scatter([x], [y], s=node_size * 1.45, facecolor="none", edgecolor=GOLD, linewidth=1.3, ls=":", zorder=2.5)
        lbl = labels[u] if labels else str(u)
        tc = "#FFFFFF" if fc in (NAVY, CRIMSON, TEAL) else "#111111"
        ax.text(x, y, lbl, ha="center", va="center", fontsize=8.5, fontweight="bold", color=tc, zorder=4)
    ax.set_title(title, fontweight="bold", pad=6, color=NAVY)
    if subtitle:
        ax.text(0.5, -0.09, subtitle, transform=ax.transAxes, ha="center", va="top",
                fontsize=8.2, color=SLATE, style="italic")
    ax.set_aspect("equal")
    ax.axis("off")


# =========================================================================
# FIGURE 1: Star-Reducible d<=8 (C5, V8) vs Non-Star-Reducible Thresholds (B9, Petersen)
# =========================================================================
def make_fig1():
    fig, axes = plt.subplots(2, 2, figsize=(8.8, 7.8))
    fig.subplots_adjust(hspace=0.34, wspace=0.18, left=0.04, right=0.96, top=0.93, bottom=0.08)

    # (a) C5 (d=5, star-reducible)
    pos_c5 = {i: (math.cos(math.pi/2 - 2*math.pi*i/5), math.sin(math.pi/2 - 2*math.pi*i/5)) for i in range(5)}
    edges_c5 = [(i, (i+1) % 5) for i in range(5)]
    draw_graph(
        axes[0, 0], pos_c5, edges_c5,
        matching=[(0, 1), (2, 3)], cover=[1, 4],
        title=r"(a) $C_5$ ($d=5$): Star-Reducible",
        subtitle=r"$M=\{(0,1),(2,3)\}$ (red), $C=\{1,4\}$ (gold), $|C|=|M|=2$"
    )
    axes[0, 0].set_xlim(-1.32, 1.32); axes[0, 0].set_ylim(-1.25, 1.30)

    # (b) Wagner V8 (d=8, star-reducible via diagonal matching leaving bipartite C8)
    pos_v8 = {i: (math.cos(math.pi/2 - 2*math.pi*i/8), math.sin(math.pi/2 - 2*math.pi*i/8)) for i in range(8)}
    edges_v8 = [(i, (i+1) % 8) for i in range(8)] + [(0, 4), (1, 5), (2, 6), (3, 7)]
    draw_graph(
        axes[0, 1], pos_v8, edges_v8,
        matching=[(0, 4), (1, 5), (2, 6), (3, 7)], cover=[0, 2, 4, 6],
        title=r"(b) Wagner $V_8$ ($d=8$): Star-Reducible",
        subtitle=r"$M=$ 4 diagonals (red), $V_8 - M = C_8$ bipartite, $C=\{0,2,4,6\}$"
    )
    axes[0, 1].set_xlim(-1.32, 1.32); axes[0, 1].set_ylim(-1.28, 1.30)

    # (c) B9 = C5[1, 2, 2, 2, 2] (d=9, SHARP non-star-reducible obstruction)
    # Place 5 blow-up parts around a pentagon
    angles = [math.pi/2 - 2*math.pi*k/5 for k in range(5)]
    R = 1.05
    pos_b9 = {0: (R*math.cos(angles[0]), R*math.sin(angles[0]))}
    parts_pairs = [(1, 2), (3, 4), (5, 6), (7, 8)]
    for idx, (u, v) in enumerate(parts_pairs, start=1):
        ang = angles[idx]
        cx, cy = R * math.cos(ang), R * math.sin(ang)
        tx, ty = -math.sin(ang), math.cos(ang)
        pos_b9[u] = (cx - 0.22 * tx, cy - 0.22 * ty)
        pos_b9[v] = (cx + 0.22 * tx, cy + 0.22 * ty)
    b9_base = [(0,1),(0,2),(0,7),(0,8),(1,3),(1,4),(2,3),(2,4),(5,7),(5,8),(6,7),(6,8)]
    b9_p23 = [(3,5),(3,6),(4,5),(4,6)]
    b9_colors = {0: CRIMSON, 1: "#DCE6F2", 2: "#DCE6F2", 3: "#D8F0EC", 4: "#D8F0EC",
                 5: "#D8F0EC", 6: "#D8F0EC", 7: "#DCE6F2", 8: "#DCE6F2"}
    draw_graph(
        axes[1, 0], pos_b9, b9_base + b9_p23,
        highlight_edges=b9_p23, node_colors=b9_colors,
        title=r"(c) $B_9 = C_5[1,2,2,2,2]$ ($d=9$): Non-Star-Reducible",
        subtitle=r"Singleton $P_0=\{0\}$ (red); deleting $0,1,2$ dashed edges yields all 4 $d=9$ links"
    )
    axes[1, 0].set_xlim(-1.45, 1.45); axes[1, 0].set_ylim(-1.35, 1.38)

    # (d) Petersen graph (d=10, non-star-reducible)
    pos_pet = {}
    for i in range(5):
        a = math.pi/2 - 2*math.pi*i/5
        pos_pet[i] = (1.12*math.cos(a), 1.12*math.sin(a))
        pos_pet[i+5] = (0.54*math.cos(a), 0.54*math.sin(a))
    pet_edges = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    pet_colors = {i: "#EEF2F7" for i in range(10)}
    draw_graph(
        axes[1, 1], pos_pet, pet_edges, node_colors=pet_colors, node_size=220,
        title=r"(d) Petersen Graph ($d=10$): Non-Star-Reducible",
        subtitle=r"3-regular, triangle-free, Strict-Hall, $\tau_{\mathrm{vc}}(E(V(M))\setminus M)\geq |M|+1$"
    )
    axes[1, 1].set_xlim(-1.38, 1.38); axes[1, 1].set_ylim(-1.28, 1.35)

    out = os.path.join(OUT_DIR, "fig1_links_and_sharpness.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


# =========================================================================
# FIGURE 2: Unique Twisted Survivor B9 bowtie B9 + Star-Expansion Cap Schematic
# =========================================================================
def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 4.3), gridspec_kw={"width_ratios": [1.18, 1.0]})
    fig.subplots_adjust(wspace=0.20, left=0.03, right=0.97, top=0.88, bottom=0.14)

    # Left panel: B9 bowtie B9 (14 vertices, 41 edges)
    pos = {
        "v": (-2.05, 0.0),
        "w": (2.05, 0.0),
        "c0": (0.0, 1.25),
        "c1": (0.0, 0.42),
        "c2": (0.0, -0.42),
        "c3": (0.0, -1.25),
        "a0": (-1.15, 1.35),
        "a1": (-1.15, 0.55),
        "a2": (-1.15, -0.55),
        "a3": (-1.15, -1.35),
        "b0": (1.15, 1.35),
        "b1": (1.15, 0.55),
        "b2": (1.15, -0.55),
        "b3": (1.15, -1.35),
    }
    # Edges of B9_full(0) -- B9_full(0) with twisted perm (0, 2, 1, 3)
    # For v: P1={c0,c1} -> P2={a0,a1}; P4={c2,c3} -> P3={a2,a3}; P2-P3 = K_{2,2}
    # For w: twisted! P1'={c0,c2} -> P2'={b0,b1}; P4'={c1,c3} -> P3'={b2,b3}; P2'-P3' = K_{2,2}
    edges_v_spokes = [("v", "w")] + [("v", x) for x in ["c0","c1","c2","c3","a0","a1","a2","a3"]]
    edges_w_spokes = [("w", x) for x in ["c0","c1","c2","c3","b0","b1","b2","b3"]]
    edges_A = [(x, y) for x in ["a0","a1"] for y in ["a2","a3"]]
    edges_B = [(x, y) for x in ["b0","b1"] for y in ["b2","b3"]]
    edges_CA = [(c, a) for c in ["c0","c1"] for a in ["a0","a1"]] + [(c, a) for c in ["c2","c3"] for a in ["a2","a3"]]
    edges_CB = [(c, b) for c in ["c0","c2"] for b in ["b0","b1"]] + [(c, b) for c in ["c1","c3"] for b in ["b2","b3"]]

    for u, v in edges_v_spokes + edges_w_spokes:
        col = CRIMSON if (u, v) == ("v", "w") else "#C2CDD8"
        lw = 2.6 if (u, v) == ("v", "w") else 0.9
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color=col, lw=lw, zorder=1)
    for u, v in edges_A + edges_B:
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color=NAVY, lw=1.3, zorder=1.5)
    for u, v in edges_CA:
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color=TEAL, lw=1.4, alpha=0.85, zorder=2)
    for u, v in edges_CB:
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color=GOLD, lw=1.4, alpha=0.85, zorder=2)

    for u, (x, y) in pos.items():
        if u in ("v", "w"):
            fc, tc, sz = CRIMSON, "#FFFFFF", 300
        elif u.startswith("c"):
            fc, tc, sz = NAVY, "#FFFFFF", 240
        else:
            fc, tc, sz = "#FFFFFF", "#111111", 210
        ax1.scatter([x], [y], s=sz, facecolor=fc, edgecolor=NAVY, lw=1.4, zorder=3)
        lbl = f"${u[0]}_{u[1]}$" if len(u) == 2 else f"${u}$"
        ax1.text(x, y, lbl, ha="center", va="center", fontsize=8.0, fontweight="bold", color=tc, zorder=4)

    ax1.text(-1.15, 1.72, r"$A \cong K_{2,2}$", ha="center", fontsize=8.5, color=NAVY, fontweight="bold")
    ax1.text(0.0, 1.72, r"$C = N(v)\cap N(w)$", ha="center", fontsize=8.5, color=NAVY, fontweight="bold")
    ax1.text(1.15, 1.72, r"$B \cong K_{2,2}$", ha="center", fontsize=8.5, color=NAVY, fontweight="bold")
    ax1.set_title(r"(a) Unique Surviving 9-9 Cluster $B_9 \bowtie B_9$", fontweight="bold", color=NAVY, pad=8)
    ax1.text(0.5, -0.08, r"1 of 132 orbits (16/4,106 raw); twisted $\{c_0,c_1\}\leftrightarrow\{c_0,c_2\}$ forces $\Delta(G[V_9])\leq 1$",
             transform=ax1.transAxes, ha="center", va="top", fontsize=7.8, color=SLATE, style="italic")
    ax1.set_xlim(-2.45, 2.45); ax1.set_ylim(-1.75, 1.95)
    ax1.set_aspect("equal"); ax1.axis("off")

    # Right panel: Star-Expansion Neighbor Cap schematic inside H_u (d >= 10)
    ax2.set_xlim(0, 10); ax2.set_ylim(0, 8.2)
    ax2.axis("off")
    # Box for S = N_9(u)
    rect_S = patches.FancyBboxPatch((0.5, 3.7), 9.0, 3.8, boxstyle="round,pad=0.18",
                                    facecolor="#FDF2F4", edgecolor=CRIMSON, lw=1.6)
    ax2.add_patch(rect_S)
    ax2.text(5.0, 7.15, r"$S = N(u) \cap V_9$  (induced max degree $\leq 1$, $|S| = 2m + i$)",
             ha="center", va="center", fontsize=8.6, fontweight="bold", color=CRIMSON)

    # Matching M (m edges) on left of S
    for k in range(3):
        x1, x2 = 1.2 + k * 1.45, 2.0 + k * 1.45
        ax2.plot([x1, x2], [5.4, 5.4], color=CRIMSON, lw=2.8, zorder=2)
        ax2.scatter([x1], [5.4], s=140, facecolor=NAVY, edgecolor=NAVY, zorder=3)
        ax2.scatter([x2], [5.4], s=140, facecolor="#FFFFFF", edgecolor=CRIMSON, lw=1.6, zorder=3)
    ax2.text(3.05, 4.35, r"Matching $M$ ($m$ edges; dark $\in I$)", ha="center", fontsize=8.0, color=NAVY)

    # Isolated vertices I_0 (i vertices) on right of S
    for k in range(3):
        x = 6.3 + k * 1.1
        ax2.scatter([x], [5.4], s=140, facecolor=NAVY, edgecolor=NAVY, zorder=3)
    ax2.text(7.4, 4.35, r"Isolated ($i$ vertices $\subseteq I$)", ha="center", fontsize=8.0, color=NAVY)

    # Box for C = V(H_u) \ S
    rect_C = patches.FancyBboxPatch((1.3, 0.9), 7.4, 1.85, boxstyle="round,pad=0.18",
                                    facecolor="#EEF6F5", edgecolor=TEAL, lw=1.6)
    ax2.add_patch(rect_C)
    ax2.text(5.0, 2.25, r"$C = V(H_u) \setminus S$  ($|C| = d - |S|$)",
             ha="center", va="center", fontsize=8.6, fontweight="bold", color=TEAL)
    ax2.text(5.0, 1.42, r"Covers all $E(H_u)\setminus M$ touching $V(M)$ $\Rightarrow |C| \geq m+1$",
             ha="center", va="center", fontsize=8.0, color=NAVY)

    # Cross arrows from M to C
    for x in [1.6, 3.05, 4.5]:
        ax2.annotate("", xy=(x + 0.4, 2.85), xytext=(x, 5.15),
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=1.1, ls="--"))

    # Equation callout box at bottom
    ax2.text(5.0, 0.25, r"$(|S|-m \leq \frac{d-1}{2}) + (|S|+m \leq d-1) \;\Longrightarrow\; |N_9(u)| \leq \lfloor \frac{3(d-1)}{4} \rfloor$",
             ha="center", va="center", fontsize=8.5, fontweight="bold", color=NAVY,
             bbox=dict(boxstyle="round,pad=0.28", facecolor=LIGHT_BG, edgecolor=NAVY, lw=1.1))

    ax2.set_title(r"(b) Star-Expansion Cap Inside $H_u$ ($d \geq 10$)", fontweight="bold", color=NAVY, pad=8)

    out = os.path.join(OUT_DIR, "fig2_twisted_bowtie_and_cap.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


# =========================================================================
# FIGURE 3: Exact Discharging Profile + Historical MAD Frontier
# =========================================================================
def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 4.0), gridspec_kw={"width_ratios": [1.1, 1.0]})
    fig.subplots_adjust(wspace=0.26, left=0.07, right=0.97, top=0.87, bottom=0.16)

    # Panel (a): Final charge c*(d) at theta = 1/14
    ds = list(range(9, 19))
    theta = 1.0 / 14.0
    charges = [9 + 8*theta] + [d - ((3*(d-1))//4)*theta for d in range(10, 19)]
    target = 67.0 / 7.0

    ax1.axhline(target, color=CRIMSON, lw=1.7, ls="--", label=r"Threshold $\frac{67}{7} \approx 9.5714$")
    ax1.plot(ds, charges, color=NAVY, lw=2.0, marker="o", markersize=5.5, zorder=3, label=r"Final charge $c^*(d)$ ($\theta=\frac{1}{14}$)")
    ax1.scatter([9, 10], [target, target], color=CRIMSON, s=65, zorder=4)
    ax1.annotate(r"Tight pinch: $c^*(9)=c^*(10)=\frac{67}{7}$",
                 xy=(9.5, target), xytext=(11.3, 9.9),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.2),
                 fontsize=8.2, fontweight="bold", color=CRIMSON)
    ax1.fill_between(ds, target, charges, color=TEAL, alpha=0.12)
    ax1.set_xlabel(r"Vertex degree $d(v)$")
    ax1.set_ylabel(r"Guaranteed final charge $c^*(d)$")
    ax1.set_title(r"(a) Exact Discharging Lower Bound ($\theta = 1/14$)", fontweight="bold", color=NAVY)
    ax1.set_xticks(ds)
    ax1.set_ylim(9.1, 17.8)
    ax1.grid(True, ls=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)

    # Panel (b): Sparsity thresholds (explicitly separating General vs K4-free classes)
    labels = [
        "Planar (Tuza 1990)\n[planar subclass]",
        "General (Puleo 2015)\n[all graphs]",
        "$K_4$-free 1-vtx\n(This work, Thm. 1.2)",
        "$K_4$-free 2-vtx\n(Naive $\\theta=1/18$)",
        "$K_4$-free Full\n(This work, Thm. 1.6)"
    ]
    vals = [6.0, 7.0, 9.0, 85.0/9.0, 67.0/7.0]
    colors = ["#9AA8B6", "#7E94A8", TEAL, GOLD, CRIMSON]
    y_pos = np.arange(len(labels))
    bars = ax2.barh(y_pos, vals, color=colors, edgecolor=NAVY, linewidth=0.9, height=0.56)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.0)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 12.6)
    ax2.set_xlabel(r"Maximum Average Degree Bound $\mathrm{mad}(G)$")
    ax2.set_title(r"(b) $\mathrm{mad}(G)$ Thresholds by Graph Class", fontweight="bold", color=NAVY)
    ax2.grid(True, axis="x", ls=":", alpha=0.5)

    val_texts = ["planar (< 6)", "< 7 (general)", "< 9 ($K_4$-free)", "< 85/9 ≈ 9.44", "< 67/7 ≈ 9.57"]
    for bar, txt in zip(bars, val_texts):
        w = bar.get_width()
        ax2.text(w + 0.15, bar.get_y() + bar.get_height()/2, txt,
                 va="center", ha="left", fontsize=7.9, fontweight="bold", color=NAVY)
    ax2.text(0.5, -0.22, r"Separately, treewidth: $\mathrm{tw}\leq 6$ for general graphs (BFG 2021) vs. $\mathrm{tw}\leq 8$ for $K_4$-free graphs (Thm. 1.2).",
             transform=ax2.transAxes, ha="center", va="top", fontsize=7.2, color=SLATE, style="italic")

    out = os.path.join(OUT_DIR, "fig3_discharging_and_frontier.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("All 3 publication figures generated successfully!")
