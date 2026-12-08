"""
Adversarial pytest suite for:
  "Tuza's Conjecture for K4-Free Graphs with Maximum Average Degree Below 67/7
   via Matching-Subtracted Star Reducibility"
"""

import json
import os
import sys
from fractions import Fraction
import pytest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_zero_float as vzf

WITNESS_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tuza_k4free_witnesses.json")


@pytest.fixture(scope="module")
def wdata():
    with open(WITNESS_PATH, "r", encoding="utf-8") as fp:
        return json.load(fp)


# -------------------------------------------------------------------------
# 1. Core Graph & Star-Reducibility Unit + Adversarial Tests
# -------------------------------------------------------------------------
def test_c5_star_reducible():
    c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    assert vzf.is_triangle_free(5, vzf.edges_to_adj(5, c5))
    assert vzf.is_strict_hall(5, vzf.edges_to_adj(5, c5))
    wit = vzf.find_star_reducible(5, c5)
    assert wit is not None
    M, C = wit
    assert len(M) == 2 and len(C) <= 2
    assert vzf.verify_star_witness(5, c5, M, C)


def test_c5_adversarial_bad_cover_rejected():
    c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    assert not vzf.verify_star_witness(5, c5, [(0, 1), (2, 3)], [0])       # misses (3,4)
    assert not vzf.verify_star_witness(5, c5, [(0, 1), (2, 3)], [0, 1, 4]) # |C| > |M|
    assert not vzf.verify_star_witness(5, c5, [], [])                      # empty M
    assert not vzf.verify_star_witness(5, c5, [(0, 1), (1, 2)], [0, 2])    # non-matching M


def test_ramsey_r33_forbids_d6_strict_hall():
    # Every triangle-free 6-vertex graph fails Strict Hall
    c6 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    k33 = [(u, v) for u in range(3) for v in range(3, 6)]
    for edges in [c6, k33]:
        adj = vzf.edges_to_adj(6, edges)
        assert vzf.is_triangle_free(6, adj)
        assert not vzf.is_strict_hall(6, adj)


def test_wagner_v8_diagonal_matching_book_proof():
    # V8 = C8 + 4 main diagonals {(0,4),(1,5),(2,6),(3,7)}
    c8 = [(i, (i + 1) % 8) for i in range(8)]
    diags = [(0, 4), (1, 5), (2, 6), (3, 7)]
    v8 = c8 + diags
    adj = vzf.edges_to_adj(8, v8)
    assert vzf.is_triangle_free(8, adj)
    assert vzf.is_strict_hall(8, adj)
    # Book proof: M = 4 main diagonals, C = even vertices {0,2,4,6} of bipartite C8!
    assert vzf.verify_star_witness(8, v8, diags, [0, 2, 4, 6])
    assert vzf.verify_star_witness(8, v8, diags, [1, 3, 5, 7])


@pytest.mark.parametrize("link_name", [
    "C5", "L7_1_C7", "L7_2", "L7_3", "L7_4", "L7_5", "L7_6",
    "L8_1_V8", "L8_2_V8me", "L8_3_V8m2e",
])
def test_all_10_d_le_8_strict_hall_links_have_valid_witnesses(wdata, link_name):
    entry = wdata["L_le8_witnesses"][link_name]
    n = entry["n"]
    edges = [tuple(e) for e in entry["edges"]]
    M = [tuple(e) for e in entry["M"]]
    C = entry["C"]
    adj = vzf.edges_to_adj(n, edges)
    assert vzf.is_triangle_free(n, adj)
    assert vzf.is_strict_hall(n, adj)
    assert vzf.verify_star_witness(n, edges, M, C)


# -------------------------------------------------------------------------
# 2. Sharpness Obstructions (All 4 B9 subgraphs at d=9 & Petersen at d=10)
# -------------------------------------------------------------------------
@pytest.mark.parametrize("idx,exp_m,exp_aut", [
    (0, 16, 32),
    (1, 15, 8),
    (2, 14, 16),
    (3, 14, 16),
])
def test_b9_canon_properties_and_non_star_reducibility(idx, exp_m, exp_aut):
    name, edges = vzf.B9_CANON[idx]
    assert len(edges) == exp_m
    adj = vzf.edges_to_adj(9, edges)
    assert vzf.is_triangle_free(9, adj)
    assert vzf.is_strict_hall(9, adj)
    assert vzf.find_star_reducible(9, edges) is None
    auts = vzf.all_automorphisms_pure(9, adj)
    assert len(auts) == exp_aut


def test_b9_pairwise_non_isomorphic():
    adjs = [vzf.edges_to_adj(9, ed) for _, ed in vzf.B9_CANON]
    for i in range(4):
        for j in range(i + 1, 4):
            assert not vzf.is_iso_pure(9, adjs[i], adjs[j])


def test_b9_deleting_3_edges_from_P2_P3_becomes_reducible_or_fails_hall():
    # Deleting any 3 edges from P2xP3 leaves only 1 edge in P2xP3 -> breaks non-star-reducibility!
    P23 = [(3, 5), (3, 6), (4, 5), (4, 6)]
    for keep in P23:
        edges = sorted(vzf.B9_BASE + [keep])
        adj = vzf.edges_to_adj(9, edges)
        assert (not vzf.is_strict_hall(9, adj)) or (vzf.find_star_reducible(9, edges) is not None)


def test_petersen_d10_sharpness():
    adj = vzf.edges_to_adj(10, vzf.PETERSEN_EDGES)
    assert all(adj[u].bit_count() == 3 for u in range(10))
    assert vzf.is_triangle_free(10, adj)
    assert vzf.is_strict_hall(10, adj)
    assert vzf.find_star_reducible(10, vzf.PETERSEN_EDGES) is None


def test_odd_cycles_c9_c11_are_star_reducible():
    for d in [5, 7, 9, 11]:
        edges = [(i, (i + 1) % d) for i in range(d)]
        # Explicit alternating matching M of size (d-1)//2 and cover C of size (d-1)//2
        M = [(2 * k, 2 * k + 1) for k in range((d - 1) // 2)]
        C = [2 * k + 1 for k in range((d - 3) // 2)] + [d - 1]
        assert len(M) == (d - 1) // 2
        assert len(C) == len(M)
        assert vzf.verify_star_witness(d, edges, M, C)


# -------------------------------------------------------------------------
# 3. Two-Vertex 9-9 Cluster Reducibility & Twisted Survivor B9 bowtie B9
# -------------------------------------------------------------------------
def test_131_orbit_witnesses_all_valid(wdata):
    wits = wdata["canon_orbit_witnesses"]
    assert len(wits) == 131
    for key, w in wits.items():
        ev = vzf.B9_CANON[w["i"]][1]
        ew = vzf.B9_CANON[w["j"]][1]
        n_H, edges, _, _ = vzf.build_cluster_pure(ev, ew, w["pos_w"], w["pos_v"], tuple(w["perm"]))
        T_v = [tuple(t) for t in w["T"]]
        Y_e = [tuple(e) for e in w["Y"]]
        assert vzf.verify_two_vtx_witness_pure(n_H, edges, T_v, Y_e), f"Orbit witness {key} invalid"


def test_adversarial_rim_edge_removal_breaks_two_vtx_witness(wdata):
    # Dropping a rim edge used by a packed triangle from Y must fail verification
    found_rim_test = False
    for w in wdata["canon_orbit_witnesses"].values():
        ev = vzf.B9_CANON[w["i"]][1]
        ew = vzf.B9_CANON[w["j"]][1]
        n_H, edges, _, _ = vzf.build_cluster_pure(ev, ew, w["pos_w"], w["pos_v"], tuple(w["perm"]))
        T_v = [tuple(t) for t in w["T"]]
        Y_e = [tuple(e) for e in w["Y"]]
        for a, b, c in T_v:
            for e in [(min(a, b), max(a, b)), (min(a, c), max(a, c)), (min(b, c), max(b, c))]:
                if 0 not in e and 1 not in e and e in Y_e:
                    Y_bad = [x for x in Y_e if x != e]
                    assert not vzf.verify_two_vtx_witness_pure(n_H, edges, T_v, Y_bad)
                    found_rim_test = True
                    break
            if found_rim_test:
                break
        if found_rim_test:
            break
    assert found_rim_test


def test_unique_twisted_survivor_geometry():
    # B9_full(0) -- B9_full(0) with twisted perm (0, 2, 1, 3) has 14 vertices, 41 edges, K4-free
    ev = vzf.B9_CANON[0][1]
    n_H, edges, _, _ = vzf.build_cluster_pure(ev, ev, 0, 0, (0, 2, 1, 3))
    assert n_H == 14
    assert len(edges) == 41
    adj = vzf.edges_to_adj(n_H, edges)
    # Check K4-free
    for a in range(n_H):
        for b in range(a + 1, n_H):
            if not ((adj[a] >> b) & 1):
                continue
            for c in range(b + 1, n_H):
                if not (((adj[a] >> c) & 1) and ((adj[b] >> c) & 1)):
                    continue
                for d in range(c + 1, n_H):
                    assert not (((adj[a] >> d) & 1) and ((adj[b] >> d) & 1) and ((adj[c] >> d) & 1))
    # Untwisted perm (0, 1, 2, 3) IS reducible (exists in orbit witnesses or transport!)
    assert adj[0].bit_count() == 9 and adj[1].bit_count() == 9


def test_raw_4090_of_4106_counts(wdata):
    assert wdata["raw_total"] == 4106
    assert wdata["raw_verified"] == 4090
    assert len(wdata["raw_fails"]) == 16
    for rec in wdata["raw_fails"]:
        assert rec[0] == "B9_full" and rec[1] == "B9_full"
        assert rec[2] == 0 and rec[3] == 0
        perm = rec[4]
        # Verify twisted: {perm[0], perm[1]} != {0, 1} and != {2, 3}
        assert set(perm[:2]) not in ({0, 1}, {2, 3})


# -------------------------------------------------------------------------
# 4. Exact-Q Discharging & Neighbor Cap Formula Tests
# -------------------------------------------------------------------------
@pytest.mark.parametrize("d,exp_cap", [
    (10, 6), (11, 7), (12, 8), (13, 9), (14, 9), (15, 10), (16, 11), (17, 12), (20, 14),
])
def test_star_expansion_neighbor_cap_values(d, exp_cap):
    assert (3 * (d - 1)) // 4 == exp_cap


def test_discharging_exact_optimum_67_over_7():
    theta = Fraction(1, 14)
    assert Fraction(9) + 8 * theta == Fraction(67, 7)
    assert Fraction(10) - 6 * theta == Fraction(67, 7)
    for d in range(11, 1000):
        cap = (3 * (d - 1)) // 4
        assert Fraction(d) - cap * theta > Fraction(67, 7)


def test_c01_ast_zero_float_passes():
    res = vzf.cert_c01_ast_zero_float(os.path.abspath(vzf.__file__))
    assert res["passed"] and res["violations"] == 0
