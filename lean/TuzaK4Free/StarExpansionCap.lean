/-
  TuzaK4Free/StarExpansionCap.lean
  Standalone structural theorems (Init-only, 0 sorry, 0 native_decide):
    1. Intrinsic Star-Reducibility & Link-Graph Lifting
    2. Halmos-Vaughan proof of Hall's Marriage Theorem
    3. Strict Hall Independent-Set Expansion (Theorem 3)
    4. Ramsey R(3,3) = 6 and R(3,4) = 9 (Theorem 4)
    5. Star-Expansion Degree-9 Neighbor Cap: 4 * |N_9(u)| ≤ 3 * (d(u) - 1) (Theorem 5)
    6. Exact Integer Discharging: 7 * (∑ d(v)) ≥ 67 * n (Theorem 6)
-/
import TuzaK4Free.Basic

namespace TuzaK4Free
namespace SGraph

variable {n d : Nat}

-- =========================================================================
-- TINY INIT-ONLY LIST HELPERS
-- =========================================================================

theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, hnd, 0, 0, _, _, _ => rfl
  | a :: rest, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hmem : rest[j]'(Nat.lt_of_succ_lt_succ hj) ∈ rest := List.getElem_mem _
    have heq' : a = rest[j]'(Nat.lt_of_succ_lt_succ hj) := heq
    exact absurd (heq' ▸ hmem) hnd.1
  | a :: rest, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    have hmem : rest[i]'(Nat.lt_of_succ_lt_succ hi) ∈ rest := List.getElem_mem _
    have heq' : a = rest[i]'(Nat.lt_of_succ_lt_succ hi) := heq.symm
    exact absurd (heq' ▸ hmem) hnd.1
  | a :: rest, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem_inj rest hnd.2 i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem not_mem_erase_self_of_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ a : α, a ∉ l.erase a
  | [], _, _ => by simp
  | x :: rest, hnd, a => by
    rw [List.nodup_cons] at hnd
    by_cases h : x = a
    · subst h; simp [hnd.1]
    · have hne : (x == a) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne]
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact h rfl
      · exact not_mem_erase_self_of_nodup rest hnd.2 a hrest

theorem nodup_singleton_list {α : Type} (a : α) : ([a] : List α).Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

theorem filter_const_false_nil {α : Type} : ∀ (l : List α), l.filter (fun _ => false) = []
  | [] => rfl
  | _ :: rest => filter_const_false_nil rest

theorem sum_map_zero {α : Type} : ∀ (l : List α), (l.map (fun _ => (0 : Nat))).sum = 0
  | [] => rfl
  | _ :: rest => by simp [sum_map_zero rest]

-- =========================================================================
-- 1. INTRINSIC STAR-REDUCIBILITY & LINK-GRAPH LIFTING
-- =========================================================================

/-- Intrinsic Star-Reducibility predicate on a finite simple graph `H : SGraph d`. -/
def IsStarReducible (H : SGraph d) : Prop :=
  ∃ (M : List (Edge d)) (C : List (Fin d)),
    M.length ≥ 1 ∧
    (∀ e ∈ M, H.hasEdge e = true) ∧
    M.Pairwise (fun e1 e2 => e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v) ∧
    C.length ≤ M.length ∧
    (∀ e : Edge d, H.hasEdge e = true → e ∉ M →
      (∃ m ∈ M, e.u = m.u ∨ e.u = m.v ∨ e.v = m.u ∨ e.v = m.v) →
      e.u ∈ C ∨ e.v ∈ C)

/-- Neighbor list of vertex `v` in `G`. -/
def nbList (G : SGraph n) (v : Fin n) : List (Fin n) :=
  (allFin n).filter (fun u => G.adj v u)

theorem nbList_nodup (G : SGraph n) (v : Fin n) : (G.nbList v).Nodup :=
  (List.nodup_finRange n).filter _

theorem nbList_length (G : SGraph n) (v : Fin n) : (G.nbList v).length = G.deg v := rfl

theorem mem_nbList_iff (G : SGraph n) (v u : Fin n) :
    u ∈ G.nbList v ↔ G.adj v u = true := by
  unfold nbList allFin
  simp [List.mem_filter, List.mem_finRange]

/-- Induced link graph `H_v = G[N(v)]` on `Fin (G.deg v)`. -/
def linkGraph (G : SGraph n) (v : Fin n) : SGraph (G.deg v) where
  adj i j := G.adj ((G.nbList v)[i.val]'i.isLt) ((G.nbList v)[j.val]'j.isLt)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

theorem linkGraph_triangleFree_of_K4Free (G : SGraph n) (v : Fin n) (hk4 : G.IsK4Free) :
    (G.linkGraph v).IsTriangleFree := by
  intro a b c hab hac hbc
  let ua := (G.nbList v)[a.val]'a.isLt
  let ub := (G.nbList v)[b.val]'b.isLt
  let uc := (G.nbList v)[c.val]'c.isLt
  have hva : G.adj v ua = true := (mem_nbList_iff G v ua).mp (List.getElem_mem a.isLt)
  have hvb : G.adj v ub = true := (mem_nbList_iff G v ub).mp (List.getElem_mem b.isLt)
  have hvc : G.adj v uc = true := (mem_nbList_iff G v uc).mp (List.getElem_mem c.isLt)
  exact hk4 v ua ub uc hva hvb hvc hab hac hbc

/-- Lifting intrinsic star-reducibility of `G.linkGraph v` to a Tuza reduction of `G`. -/
theorem star_reducible_link_reduces_G (G : SGraph n) (v : Fin n)
    (hred : (G.linkGraph v).IsStarReducible) :
    ∃ Y : List (Edge n),
      (G.delEdges Y).numEdges < G.numEdges ∧
      ((G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu) := by
  rcases hred with ⟨M, C, hMne, hMed, hMdisj, hClen, hCov⟩
  let emb : Fin (G.deg v) → Fin n := fun i => (G.nbList v)[i.val]'i.isLt
  have hemb_inj : ∀ i j : Fin (G.deg v), emb i = emb j → i = j := by
    intro i j heq
    exact Fin.ext (nodup_getElem_inj (G.nbList v) (G.nbList_nodup v) i.val j.val i.isLt j.isLt heq)
  have hemb_nb : ∀ i : Fin (G.deg v), G.adj v (emb i) = true := fun i =>
    (mem_nbList_iff G v (emb i)).mp (List.getElem_mem i.isLt)
  let liftE : Edge (G.deg v) → Edge n := fun e =>
    mkEdge (emb e.u) (emb e.v) (fun h => Nat.ne_of_lt e.hlt (congrArg Fin.val (hemb_inj e.u e.v h)))
  let M' : List (Edge n) := M.map liftE
  let C' : List (Fin n) := C.map emb
  have hM'ne : M'.length ≥ 1 := by simp [M', hMne]
  have hC'len : C'.length ≤ M'.length := by simp [M', C', hClen]
  have hM'_edges : ∀ e' ∈ M', G.hasEdge e' = true ∧ G.adj v e'.u = true ∧ G.adj v e'.v = true := by
    intro e' he'
    rw [List.mem_map] at he'
    rcases he' with ⟨e, heM, rfl⟩
    have hme := hMed e heM
    have hep := (mkEdge_mem_iff (emb e.u) (emb e.v) _ (liftE e)).mp rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hasEdge_mkEdge]; exact hme
    · rcases hep with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> exact hemb_nb _
    · rcases hep with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> exact hemb_nb _
  have hM'_disj : M'.Pairwise (fun e1 e2 => e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v) := by
    unfold M'
    rw [List.pairwise_map]
    refine hMdisj.imp ?_
    intro e1 e2 hd
    have hp1 := (mkEdge_mem_iff (emb e1.u) (emb e1.v) _ (liftE e1)).mp rfl
    have hp2 := (mkEdge_mem_iff (emb e2.u) (emb e2.v) _ (liftE e2)).mp rfl
    have hne_emb : ∀ a b, a ≠ b → emb a ≠ emb b := fun a b h h2 => h (hemb_inj a b h2)
    rcases hp1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hp2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
      rw [hu1, hv1, hu2, hv2]
    · exact ⟨hne_emb _ _ hd.1, hne_emb _ _ hd.2.1, hne_emb _ _ hd.2.2.1, hne_emb _ _ hd.2.2.2⟩
    · exact ⟨hne_emb _ _ hd.2.1, hne_emb _ _ hd.1, hne_emb _ _ hd.2.2.2, hne_emb _ _ hd.2.2.1⟩
    · exact ⟨hne_emb _ _ hd.2.2.1, hne_emb _ _ hd.2.2.2, hne_emb _ _ hd.1, hne_emb _ _ hd.2.1⟩
    · exact ⟨hne_emb _ _ hd.2.2.2, hne_emb _ _ hd.2.2.1, hne_emb _ _ hd.2.1, hne_emb _ _ hd.1⟩
  have hC'_nb : ∀ x ∈ C', G.adj v x = true := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hemb_nb i
  have hCover' : ∀ e' : Edge n, G.hasEdge e' = true → G.adj v e'.u = true → G.adj v e'.v = true →
      e' ∉ M' →
      (∃ m' ∈ M', e'.u = m'.u ∨ e'.u = m'.v ∨ e'.v = m'.u ∨ e'.v = m'.v) →
      e'.u ∈ C' ∨ e'.v ∈ C' := by
    intro e' he'G hvu hvv he'notM ⟨m', hm'M, hinc⟩
    have hu_mem : e'.u ∈ G.nbList v := (mem_nbList_iff G v e'.u).mpr hvu
    have hv_mem : e'.v ∈ G.nbList v := (mem_nbList_iff G v e'.v).mpr hvv
    rcases List.getElem_of_mem hu_mem with ⟨iu, hiu, heu⟩
    rcases List.getElem_of_mem hv_mem with ⟨iv, hiv, hev⟩
    let fi : Fin (G.deg v) := ⟨iu, hiu⟩
    let fj : Fin (G.deg v) := ⟨iv, hiv⟩
    have hfi : emb fi = e'.u := heu
    have hfj : emb fj = e'.v := hev
    have hfne : fi ≠ fj := fun heq => by
      have : e'.u = e'.v := hfi.symm.trans ((congrArg emb heq).trans hfj)
      exact Nat.ne_of_lt e'.hlt (congrArg Fin.val this)
    let e0 : Edge (G.deg v) := mkEdge fi fj hfne
    have he0_ep := (mkEdge_mem_iff fi fj hfne e0).mp rfl
    have he0_adj : (G.linkGraph v).hasEdge e0 = true := by
      rw [hasEdge_mkEdge]
      change G.adj (emb fi) (emb fj) = true
      rw [hfi, hfj]; exact he'G
    have hlift_eq : liftE e0 = e' := by
      rw [mkEdge_mem_iff]
      rcases he0_ep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2, hfi, hfj]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2, hfi, hfj]; exact ⟨rfl, rfl⟩
    have he0notM : e0 ∉ M := fun hm => he'notM (List.mem_map.mpr ⟨e0, hm, hlift_eq⟩)
    rw [List.mem_map] at hm'M
    rcases hm'M with ⟨m0, hm0M, rfl⟩
    have hm0_ep := (mkEdge_mem_iff (emb m0.u) (emb m0.v) _ (liftE m0)).mp rfl
    have hinc0 : ∃ m ∈ M, e0.u = m.u ∨ e0.u = m.v ∨ e0.v = m.u ∨ e0.v = m.v := by
      refine ⟨m0, hm0M, ?_⟩
      have hinc_fi : fi = m0.u ∨ fi = m0.v ∨ fj = m0.u ∨ fj = m0.v := by
        rcases hm0_ep with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv, ← hfi, ← hfj] at hinc
        · rcases hinc with h | h | h | h
          · left; exact hemb_inj _ _ h
          · right; left; exact hemb_inj _ _ h
          · right; right; left; exact hemb_inj _ _ h
          · right; right; right; exact hemb_inj _ _ h
        · rcases hinc with h | h | h | h
          · right; left; exact hemb_inj _ _ h
          · left; exact hemb_inj _ _ h
          · right; right; right; exact hemb_inj _ _ h
          · right; right; left; exact hemb_inj _ _ h
      rcases he0_ep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hinc_fi
      · rcases hinc_fi with h | h | h | h
        · right; right; left; exact h
        · right; right; right; exact h
        · left; exact h
        · right; left; exact h
    have hcov0 := hCov e0 he0_adj he0notM hinc0
    rcases he0_ep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hcov0 with hc | hc
      · left; rw [← hfi, ← h1]; exact List.mem_map.mpr ⟨e0.u, hc, rfl⟩
      · right; rw [← hfj, ← h2]; exact List.mem_map.mpr ⟨e0.v, hc, rfl⟩
    · rcases hcov0 with hc | hc
      · right; rw [← hfj, ← h1]; exact List.mem_map.mpr ⟨e0.u, hc, rfl⟩
      · left; rw [← hfi, ← h2]; exact List.mem_map.mpr ⟨e0.v, hc, rfl⟩
  exact star_reducibility_lemma G v M' C' hM'ne hM'_edges hM'_disj hC'_nb hC'len hCover'

-- =========================================================================
-- LIST SET-THEORY HELPERS (NO MATHLIB, 0 CLASSICAL CHOICE)
-- =========================================================================

/-- Neighborhood of a vertex subset `S` inside `H`. -/
def nbSet (H : SGraph d) (S : List (Fin d)) : List (Fin d) :=
  (allFin d).filter (fun w => S.any (fun u => H.adj u w))

theorem nbSet_nodup (H : SGraph d) (S : List (Fin d)) : (H.nbSet S).Nodup :=
  (List.nodup_finRange d).filter _

theorem mem_nbSet_iff (H : SGraph d) (S : List (Fin d)) (w : Fin d) :
    w ∈ H.nbSet S ↔ ∃ u ∈ S, H.adj u w = true := by
  unfold nbSet allFin
  simp [List.mem_filter, List.mem_finRange, List.any_eq_true]

/-- Whether `I` is an independent set in `H`. -/
def IsIndep (H : SGraph d) (I : List (Fin d)) : Prop :=
  I.Nodup ∧ ∀ u ∈ I, ∀ w ∈ I, H.adj u w = false

theorem disjoint_indep_nbSet (H : SGraph d) (I : List (Fin d)) (hI : H.IsIndep I) :
    ∀ x ∈ I, x ∉ H.nbSet I := by
  intro x hx hnb
  rw [mem_nbSet_iff] at hnb
  rcases hnb with ⟨u, hu, hadj⟩
  have hf := hI.2 u hu x hx
  rw [hadj] at hf; cases hf

/-- Partition length identity for `filter`. -/
theorem length_filter_add_filter_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases h : p a <;> simp [h] <;> omega

/-- Length of disjoint nodup lists inside `U`. -/
theorem disjoint_nodup_length_sum {α : Type} [DecidableEq α] {l1 l2 U : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2)
    (hsub1 : ∀ x ∈ l1, x ∈ U) (hsub2 : ∀ x ∈ l2, x ∈ U) :
    l1.length + l2.length ≤ U.length := by
  have hnd : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨h1, h2, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ U := fun x hx =>
    (List.mem_append.mp hx).elim (hsub1 x) (hsub2 x)
  have hle := nodup_length_le_of_subset hnd hsub
  rw [List.length_append] at hle
  exact hle

-- =========================================================================
-- 2. HALMOS-VAUGHAN PROOF OF HALL'S MARRIAGE THEOREM (STANDALONE, INIT-ONLY)
-- =========================================================================

/-- Bipartite neighborhood of `S` inside `B` under relation `rel : α → β → Bool`. -/
def bipNb {α β : Type} (rel : α → β → Bool) (B : List β) (S : List α) : List β :=
  B.filter (fun b => S.any (fun a => rel a b))

/-- A matching saturating `A` into `B` under `rel`. -/
def IsSaturatingMatching {α β : Type} (rel : α → β → Bool) (A : List α) (B : List β)
    (M : List (α × β)) : Prop :=
  M.map Prod.fst = A ∧
  (M.map Prod.snd).Nodup ∧
  (∀ p ∈ M, p.2 ∈ B ∧ rel p.1 p.2 = true)

/-- Enumerate all sublists of a list. -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: rest =>
    let sub := allSublists rest
    sub ++ sub.map (a :: ·)

theorem mem_allSublists_of_subset {α : Type} [DecidableEq α] (A : List α) :
    ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ A) →
      ∃ S' ∈ allSublists A, (∀ x, x ∈ S' ↔ x ∈ S) ∧ S'.length = S.length := by
  induction A with
  | nil =>
    intro S _ hsub
    cases S with
    | nil => exact ⟨[], by simp [allSublists], fun _ => Iff.rfl, rfl⟩
    | cons x _ => exact absurd (hsub x List.mem_cons_self) (by simp)
  | cons a rest ih =>
    intro S hSnd hsub
    by_cases ha : a ∈ S
    · let S0 := S.erase a
      have hS0nd : S0.Nodup := hSnd.erase a
      have hS0sub : ∀ x ∈ S0, x ∈ rest := by
        intro x hx
        have hne : x ≠ a := fun heq => by
          subst heq
          exact not_mem_erase_self_of_nodup S hSnd x hx
        have hxS : x ∈ S := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp (hsub x hxS) with rfl | hxr
        · exact absurd rfl hne
        · exact hxr
      rcases ih S0 hS0nd hS0sub with ⟨S', hS'mem, hS'iff, hS'len⟩
      refine ⟨a :: S', ?_, ?_, ?_⟩
      · unfold allSublists
        exact List.mem_append_right _ (List.mem_map.mpr ⟨S', hS'mem, rfl⟩)
      · intro x
        rw [List.mem_cons, hS'iff]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa, S0, List.mem_erase_of_ne hxa]
      · simp only [List.length_cons, hS'len, S0]
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < S.length := List.length_pos_of_mem ha
        omega
    · have hsub' : ∀ x ∈ S, x ∈ rest := fun x hx =>
        (List.mem_cons.mp (hsub x hx)).elim (fun heq => absurd (heq ▸ hx) ha) id
      rcases ih S hSnd hsub' with ⟨S', hS'mem, hS'iff, hS'len⟩
      exact ⟨S', List.mem_append_left _ hS'mem, hS'iff, hS'len⟩

theorem allSublists_subset {α : Type} {A S : List α} (hS : S ∈ allSublists A) :
    ∀ x ∈ S, x ∈ A := by
  induction A generalizing S with
  | nil =>
    simp [allSublists] at hS; subst hS; intro _ hc; cases hc
  | cons a rest ih =>
    unfold allSublists at hS
    rw [List.mem_append] at hS
    rcases hS with h1 | h2
    · intro x hx; exact List.mem_cons_of_mem a (ih h1 x hx)
    · rw [List.mem_map] at h2
      rcases h2 with ⟨S', hS', rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hS' x hx')

theorem allSublists_nodup {α : Type} {A S : List α} (hA : A.Nodup) (hS : S ∈ allSublists A) :
    S.Nodup := by
  induction A generalizing S with
  | nil =>
    simp [allSublists] at hS; subst hS; exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    unfold allSublists at hS
    rw [List.mem_append] at hS
    rcases hS with h1 | h2
    · exact ih hA.2 h1
    · rw [List.mem_map] at h2
      rcases h2 with ⟨S', hS', rfl⟩
      exact List.nodup_cons.mpr ⟨fun ha => hA.1 (allSublists_subset hS' a ha), ih hA.2 hS'⟩

theorem bipNb_ext {α β : Type} (rel : α → β → Bool) (B : List β) (S1 S2 : List α)
    (heq : ∀ x, x ∈ S1 ↔ x ∈ S2) :
    bipNb rel B S1 = bipNb rel B S2 := by
  unfold bipNb
  congr 1; funext b
  cases h1 : S1.any (fun a => rel a b)
  · symm
    cases h2 : S2.any (fun a => rel a b)
    · rfl
    · rw [List.any_eq_true] at h2
      rcases h2 with ⟨a, ha2, hr⟩
      have ha1 := (heq a).mpr ha2
      have ht : S1.any (fun a => rel a b) = true := List.any_eq_true.mpr ⟨a, ha1, hr⟩
      rw [ht] at h1; cases h1
  · symm
    rw [List.any_eq_true] at h1 ⊢
    rcases h1 with ⟨a, ha1, hr⟩
    exact ⟨a, (heq a).mp ha1, hr⟩

/-- **Hall's Marriage Theorem (Halmos-Vaughan induction, Init-only)**:
    If `A` and `B` are duplicate-free lists and every `S ⊆ A` satisfies `|bipNb rel B S| ≥ |S|`,
    then there exists a matching saturating `A` into `B`. -/
theorem hall_marriage_theorem {α β : Type} [DecidableEq α] [DecidableEq β]
    (rel : α → β → Bool) :
    ∀ (k : Nat) (A : List α) (B : List β),
      A.length = k → A.Nodup → B.Nodup →
      (∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ A) → S.length ≤ (bipNb rel B S).length) →
      ∃ M : List (α × β), IsSaturatingMatching rel A B M := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A B hAk hAnd hBnd hHall
    cases A with
    | nil =>
      exact ⟨[], rfl, List.nodup_nil, fun _ hc => by cases hc⟩
    | cons a0 Arest =>
      let A := a0 :: Arest
      have hAk' : A.length = k := hAk
      let critList := (allSublists A).filter (fun S =>
        decide (0 < S.length ∧ S.length < A.length ∧ (bipNb rel B S).length = S.length))
      cases hcrit : critList with
      | cons A1 _ =>
        have hA1mem : A1 ∈ critList := by rw [hcrit]; exact List.mem_cons_self
        rw [List.mem_filter] at hA1mem
        have hA1sub := allSublists_subset hA1mem.1
        have hA1nd := allSublists_nodup hAnd hA1mem.1
        have hA1prop : 0 < A1.length ∧ A1.length < A.length ∧ (bipNb rel B A1).length = A1.length := by
          simpa using hA1mem.2
        let B1 := bipNb rel B A1
        have hB1nd : B1.Nodup := hBnd.filter _
        have hHall1 : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ A1) → S.length ≤ (bipNb rel B1 S).length := by
          intro S hSnd hSsub
          have hsubB : ∀ b ∈ bipNb rel B S, b ∈ bipNb rel B1 S := by
            intro b hb
            unfold bipNb at hb ⊢
            rw [List.mem_filter] at hb ⊢
            refine ⟨?_, hb.2⟩
            unfold B1 bipNb
            rw [List.mem_filter]
            refine ⟨hb.1, ?_⟩
            rw [List.any_eq_true] at hb ⊢
            rcases hb.2 with ⟨x, hxS, hrx⟩
            exact ⟨x, hSsub x hxS, hrx⟩
          have hle1 := hHall S hSnd (fun x hx => hA1sub x (hSsub x hx))
          have hle2 := nodup_length_le_of_subset (hBnd.filter _) hsubB
          exact Nat.le_trans hle1 hle2
        rcases ih A1.length (by rw [← hAk']; exact hA1prop.2.1) A1 B1 rfl hA1nd hB1nd hHall1 with ⟨M1, hM1⟩
        let A2 := A.filter (fun x => !A1.contains x)
        let B2 := B.filter (fun b => !B1.contains b)
        have hA2nd : A2.Nodup := hAnd.filter _
        have hB2nd : B2.Nodup := hBnd.filter _
        have hA2lt : A2.length < k := by
          have hA1in : ∀ x ∈ A1, x ∈ A.filter (fun x => A1.contains x) := fun x hx =>
            List.mem_filter.mpr ⟨hA1sub x hx, List.contains_iff_mem.mpr hx⟩
          have hleA1 := nodup_length_le_of_subset hA1nd hA1in
          have hpart := length_filter_add_filter_not (fun x => A1.contains x) A
          change (A.filter (fun x => A1.contains x)).length + A2.length = A.length at hpart
          omega
        have hHall2 : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ A2) → S.length ≤ (bipNb rel B2 S).length := by
          intro S hSnd hSsub
          have hdisjA : ∀ x ∈ S, x ∉ A1 := by
            intro x hx hxa1
            have hx2 := hSsub x hx
            rw [List.mem_filter] at hx2
            have hnot : x ∉ A1 := by simpa using hx2.2
            exact hnot hxa1
          have hU_nd : (A1 ++ S).Nodup := List.nodup_append.mpr
            ⟨hA1nd, hSnd, fun a ha b hb heq => hdisjA b hb (heq ▸ ha)⟩
          have hU_sub : ∀ x ∈ A1 ++ S, x ∈ A := fun x hx =>
            (List.mem_append.mp hx).elim (hA1sub x) (fun h => (List.mem_filter.mp (hSsub x h)).1)
          have hHallU := hHall (A1 ++ S) hU_nd hU_sub
          rw [List.length_append] at hHallU
          have hsubNb : ∀ b ∈ bipNb rel B (A1 ++ S), b ∈ B1 ++ bipNb rel B2 S := by
            intro b hb
            unfold bipNb at hb
            rw [List.mem_filter] at hb
            by_cases hb1 : b ∈ B1
            · exact List.mem_append_left _ hb1
            · apply List.mem_append_right
              unfold bipNb
              rw [List.mem_filter]
              refine ⟨?_, ?_⟩
              · unfold B2
                rw [List.mem_filter]
                refine ⟨hb.1, ?_⟩
                cases hc : B1.contains b
                · rfl
                · exact absurd (List.contains_iff_mem.mp hc) hb1
              · rw [List.any_eq_true] at hb ⊢
                rcases hb.2 with ⟨x, hx, hrx⟩
                rw [List.mem_append] at hx
                rcases hx with hx1 | hx2
                · exfalso
                  exact hb1 (List.mem_filter.mpr ⟨hb.1, List.any_eq_true.mpr ⟨x, hx1, hrx⟩⟩)
                · exact ⟨x, hx2, hrx⟩
          have hleU : (bipNb rel B (A1 ++ S)).length ≤ (B1 ++ bipNb rel B2 S).length :=
            nodup_length_le_of_subset (hBnd.filter _) hsubNb
          rw [List.length_append] at hleU
          change (bipNb rel B (A1 ++ S)).length ≤ (bipNb rel B A1).length + (bipNb rel B2 S).length at hleU
          omega
        rcases ih A2.length hA2lt A2 B2 rfl hA2nd hB2nd hHall2 with ⟨M2, hM2⟩
        let Mcomb := M1 ++ M2
        have hMcomb_mem : ∀ x ∈ A, ∃ b, (x, b) ∈ Mcomb := by
          intro x hx
          by_cases hx1 : x ∈ A1
          · have hmem : x ∈ M1.map Prod.fst := hM1.1.symm ▸ hx1
            rw [List.mem_map] at hmem
            rcases hmem with ⟨⟨x', b⟩, hm, rfl⟩
            exact ⟨b, List.mem_append_left _ hm⟩
          · have hx2 : x ∈ A2 := by
              rw [List.mem_filter]
              refine ⟨hx, ?_⟩
              cases hc : A1.contains x
              · rfl
              · exact absurd (List.contains_iff_mem.mp hc) hx1
            have hmem : x ∈ M2.map Prod.fst := hM2.1.symm ▸ hx2
            rw [List.mem_map] at hmem
            rcases hmem with ⟨⟨x', b⟩, hm, rfl⟩
            exact ⟨b, List.mem_append_right _ hm⟩
        have hMcomb_snd_nd : (Mcomb.map Prod.snd).Nodup := by
          unfold Mcomb
          rw [List.map_append, List.nodup_append]
          refine ⟨hM1.2.1, hM2.2.1, ?_⟩
          intro b1 hb1 b2 hb2 heq
          subst heq
          rw [List.mem_map] at hb1 hb2
          rcases hb1 with ⟨p1, hp1, rfl⟩
          rcases hb2 with ⟨p2, hp2, hp2eq⟩
          have hp1B1 : p1.2 ∈ B1 := (hM1.2.2 p1 hp1).1
          have hp2B2 : p1.2 ∈ B2 := hp2eq ▸ (hM2.2.2 p2 hp2).1
          rw [List.mem_filter] at hp2B2
          have hnot : p1.2 ∉ B1 := by simpa using hp2B2.2
          exact hnot hp1B1
        have hB1ne : B1 ≠ [] := by
          intro hnil
          have hlen : B1.length = 0 := by rw [hnil]; rfl
          change (bipNb rel B A1).length = 0 at hlen
          omega
        let defaultB : β := B1.head hB1ne
        let findB : α → β := fun x =>
          match Mcomb.find? (fun p => decide (p.1 = x)) with
          | some p => p.2
          | none => defaultB
        have hfindB_mem : ∀ x ∈ A, (x, findB x) ∈ Mcomb := by
          intro x hx
          rcases hMcomb_mem x hx with ⟨b, hxb⟩
          unfold findB
          cases hf : Mcomb.find? (fun p => decide (p.1 = x)) with
          | none =>
            have hnone := List.find?_eq_none.mp hf (x, b) hxb
            simp at hnone
          | some p =>
            have hp := List.mem_of_find?_eq_some hf
            have hpx : p.1 = x := by
              have h := List.find?_some hf; simpa using h
            cases p; dsimp only at hpx ⊢; subst hpx; exact hp
        let Mfinal := A.map (fun x => (x, findB x))
        refine ⟨Mfinal, ?_, ?_, ?_⟩
        · unfold Mfinal
          rw [List.map_map]
          have hid : (Prod.fst ∘ fun x => (x, findB x)) = id := funext (fun _ => rfl)
          rw [hid, List.map_id]
        · unfold Mfinal
          rw [List.map_map]
          have hinj : ∀ x ∈ A, ∀ y ∈ A, findB x = findB y → x = y := by
            intro x hx y hy hfb
            have hmx := hfindB_mem x hx
            have hmy := hfindB_mem y hy
            rw [← hfb] at hmy
            by_cases hxy : x = y
            · exact hxy
            · exfalso
              have hne : (x, findB x) ≠ (y, findB x) := fun h => hxy (congrArg Prod.fst h)
              have hdup : ∀ (L : List (α × β)), (L.map Prod.snd).Nodup →
                  ∀ p q, p ∈ L → q ∈ L → p.2 = q.2 → p = q := by
                intro L hLnd
                induction L with
                | nil => intro _ _ hp; cases hp
                | cons r rest ihL =>
                  rw [List.map_cons, List.nodup_cons] at hLnd
                  intro p q hp hq hpq
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · rcases List.mem_cons.mp hq with rfl | hq'
                    · rfl
                    · exact absurd (List.mem_map.mpr ⟨q, hq', hpq.symm⟩) hLnd.1
                  · rcases List.mem_cons.mp hq with rfl | hq'
                    · exact absurd (List.mem_map.mpr ⟨p, hp', hpq⟩) hLnd.1
                    · exact ihL hLnd.2 p q hp' hq' hpq
              exact hne (hdup Mcomb hMcomb_snd_nd _ _ hmx hmy rfl)
          have hmap_nd : ∀ (L : List α), L.Nodup → (∀ x ∈ L, ∀ y ∈ L, findB x = findB y → x = y) →
              (L.map findB).Nodup := by
            intro L hLnd hLinj
            induction L with
            | nil => exact List.nodup_nil
            | cons x rest ihL =>
              rw [List.nodup_cons] at hLnd
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihL hLnd.2 (fun a ha b hb => hLinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨y, hy, hyx⟩
              have heq := hLinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hyx.symm
              exact hLnd.1 (heq ▸ hy)
          exact hmap_nd A hAnd hinj
        · intro p hp
          rw [List.mem_map] at hp
          rcases hp with ⟨x, hx, rfl⟩
          have hmem := hfindB_mem x hx
          rw [List.mem_append] at hmem
          rcases hmem with h1 | h2
          · have hp1 := hM1.2.2 _ h1
            exact ⟨(List.mem_filter.mp hp1.1).1, hp1.2⟩
          · have hp2 := hM2.2.2 _ h2
            exact ⟨(List.mem_filter.mp hp2.1).1, hp2.2⟩
      | nil =>
        have hStrict : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ A) →
            0 < S.length → S.length < A.length → S.length + 1 ≤ (bipNb rel B S).length := by
          intro S hSnd hSsub hSpos hSlt
          have hle := hHall S hSnd hSsub
          rcases mem_allSublists_of_subset A S hSnd hSsub with ⟨S', hS'mem, hS'iff, hS'len⟩
          have hnbEq := bipNb_ext rel B S' S hS'iff
          by_cases heq : (bipNb rel B S).length = S.length
          · exfalso
            have hS'crit : S' ∈ critList := by
              unfold critList
              rw [List.mem_filter]
              refine ⟨hS'mem, ?_⟩
              simp [hS'len, hnbEq, hSpos, hSlt, heq]
            rw [hcrit] at hS'crit; cases hS'crit
          · omega
        have ha0Hall : 1 ≤ (bipNb rel B [a0]).length :=
          hHall [a0] (nodup_singleton_list a0) (fun x hx => by
            rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
        cases hb0 : bipNb rel B [a0] with
        | nil => rw [hb0] at ha0Hall; simp at ha0Hall
        | cons b0 _ =>
          have hb0mem : b0 ∈ bipNb rel B [a0] := by rw [hb0]; exact List.mem_cons_self
          unfold bipNb at hb0mem
          rw [List.mem_filter] at hb0mem
          have hb0B : b0 ∈ B := hb0mem.1
          have hrel0 : rel a0 b0 = true := by simpa using hb0mem.2
          let B' := B.erase b0
          have hB'nd : B'.Nodup := hBnd.erase b0
          rw [List.nodup_cons] at hAnd
          have hHall' : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ Arest) →
              S.length ≤ (bipNb rel B' S).length := by
            intro S hSnd hSsub
            cases hSlen : S.length with
            | zero => exact Nat.zero_le _
            | succ m =>
              have hSlt : S.length < A.length := by
                have hle := nodup_length_le_of_subset hSnd hSsub
                simp only [A, List.length_cons]
                omega
              have hsurp := hStrict S hSnd (fun x hx => List.mem_cons_of_mem a0 (hSsub x hx))
                (by omega) hSlt
              have hsubEr : ∀ b ∈ (bipNb rel B S).erase b0, b ∈ bipNb rel B' S := by
                intro b hb
                have hne : b ≠ b0 := fun heq =>
                  not_mem_erase_self_of_nodup (bipNb rel B S) (hBnd.filter _) b0 (heq ▸ hb)
                have hbin := List.mem_of_mem_erase hb
                unfold bipNb at hbin ⊢
                rw [List.mem_filter] at hbin ⊢
                exact ⟨(List.mem_erase_of_ne hne).mpr hbin.1, hbin.2⟩
              have hleEr : ((bipNb rel B S).erase b0).length ≤ (bipNb rel B' S).length :=
                nodup_length_le_of_subset ((hBnd.filter _).erase b0) hsubEr
              have herLen : (bipNb rel B S).length ≤ ((bipNb rel B S).erase b0).length + 1 := by
                by_cases hbin : b0 ∈ bipNb rel B S
                · rw [List.length_erase_of_mem hbin]
                  have hpos : 0 < (bipNb rel B S).length := List.length_pos_of_mem hbin
                  omega
                · rw [List.erase_of_not_mem hbin]; omega
              omega
          have hrestLen : Arest.length < k := by
            simp only [A, List.length_cons] at hAk'; omega
          rcases ih Arest.length hrestLen Arest B' rfl hAnd.2 hB'nd hHall' with ⟨M', hM'⟩
          refine ⟨(a0, b0) :: M', ?_, ?_, ?_⟩
          · simp [hM'.1]
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hM'.2.1⟩
            intro hb0M'
            rw [List.mem_map] at hb0M'
            rcases hb0M' with ⟨p, hp, hpb⟩
            have hpB' : p.2 ∈ B' := (hM'.2.2 p hp).1
            rw [hpb] at hpB'
            exact not_mem_erase_self_of_nodup B hBnd b0 hpB'
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hb0B, hrel0⟩
            · have hp2 := hM'.2.2 p hp'
              exact ⟨List.mem_of_mem_erase hp2.1, hp2.2⟩

-- =========================================================================
-- 3. THEOREM 3: STRICT HALL INDEPENDENT-SET EXPANSION
-- =========================================================================

/-- **Theorem 3 (Strict Hall Independent-Set Expansion)**:
    If `H : SGraph d` has minimum degree `≥ 1` and is NOT star-reducible, then
    every nonempty independent set `I` of `H` satisfies `|N_H(I)| > |I|`. -/
theorem strict_hall_from_non_star_reducible (H : SGraph d)
    (hmin : ∀ u : Fin d, H.deg u ≥ 1)
    (hnotred : ¬ H.IsStarReducible) :
    ∀ I : List (Fin d), H.IsIndep I → I.length ≥ 1 → (H.nbSet I).length > I.length := by
  intro I
  generalize hk : I.length = k
  induction k using Nat.strongRecOn generalizing I with
  | ind k ih =>
    intro hI hIpos
    by_cases hgt : (H.nbSet I).length > I.length
    · rw [← hk]; exact hgt
    · exfalso
      have hle : (H.nbSet I).length ≤ I.length := Nat.le_of_not_lt hgt
      let A := H.nbSet I
      have hAnd : A.Nodup := H.nbSet_nodup I
      have hAne : A.length ≥ 1 := by
        cases hIlist : I with
        | nil => rw [hIlist] at hk; simp at hk; omega
        | cons u0 _ =>
          have hdeg := hmin u0
          unfold deg at hdeg
          cases hfilt : (allFin d).filter (fun w => H.adj u0 w) with
          | nil => rw [hfilt] at hdeg; cases hdeg
          | cons w0 _ =>
            have hw0 : w0 ∈ (allFin d).filter (fun w => H.adj u0 w) := by
              rw [hfilt]; exact List.mem_cons_self
            have hadj : H.adj u0 w0 = true := (List.mem_filter.mp hw0).2
            have hw0A : w0 ∈ A := (mem_nbSet_iff H I w0).mpr
              ⟨u0, by rw [hIlist]; exact List.mem_cons_self, hadj⟩
            exact List.length_pos_of_mem hw0A
      have hHall : ∀ S : List (Fin d), S.Nodup → (∀ x ∈ S, x ∈ A) →
          S.length ≤ (bipNb H.adj I S).length := by
        intro S hSnd hSsub
        by_cases hleS : S.length ≤ (bipNb H.adj I S).length
        · exact hleS
        · exfalso
          let NS := bipNb H.adj I S
          let I' := I.filter (fun u => !NS.contains u)
          have hI'nd : I'.Nodup := hI.1.filter _
          have hI'ind : H.IsIndep I' :=
            ⟨hI'nd, fun u hu w hw => hI.2 u (List.mem_filter.mp hu).1 w (List.mem_filter.mp hw).1⟩
          have hnbI'sub : ∀ w ∈ H.nbSet I', w ∈ A.filter (fun x => !S.contains x) := by
            intro w hw
            rw [mem_nbSet_iff] at hw
            rcases hw with ⟨u, huI', huw⟩
            rw [List.mem_filter] at huI'
            rw [List.mem_filter]
            refine ⟨(mem_nbSet_iff H I w).mpr ⟨u, huI'.1, huw⟩, ?_⟩
            cases hc : S.contains w
            · rfl
            · exfalso
              have hwS : w ∈ S := List.contains_iff_mem.mp hc
              have huNS : u ∈ NS := List.mem_filter.mpr
                ⟨huI'.1, List.any_eq_true.mpr ⟨w, hwS, H.symm u w ▸ huw⟩⟩
              have hnot : u ∉ NS := by simpa using huI'.2
              exact hnot huNS
          have hpartI := length_filter_add_filter_not (fun u => NS.contains u) I
          have hpartA := length_filter_add_filter_not (fun x => S.contains x) A
          have hNS_eq : (I.filter (fun u => NS.contains u)).length = NS.length := by
            apply Nat.le_antisymm
            · exact nodup_length_le_of_subset (hI.1.filter _) (fun u hu =>
                List.contains_iff_mem.mp (List.mem_filter.mp hu).2)
            · exact nodup_length_le_of_subset (hI.1.filter _) (fun u hu =>
                List.mem_filter.mpr ⟨(List.mem_filter.mp hu).1, List.contains_iff_mem.mpr hu⟩)
          have hS_eq : (A.filter (fun x => S.contains x)).length = S.length := by
            apply Nat.le_antisymm
            · exact nodup_length_le_of_subset (hAnd.filter _) (fun x hx =>
                List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
            · exact nodup_length_le_of_subset hSnd (fun x hx =>
                List.mem_filter.mpr ⟨hSsub x hx, List.contains_iff_mem.mpr hx⟩)
          have hnbI'le : (H.nbSet I').length ≤ (A.filter (fun x => !S.contains x)).length :=
            nodup_length_le_of_subset (H.nbSet_nodup I') hnbI'sub
          have hNSpos : NS.length ≥ 1 := by
            cases hSlist : S with
            | nil => rw [hSlist] at hleS; simp at hleS
            | cons x0 _ =>
              have hx0A : x0 ∈ A := hSsub x0 (by rw [hSlist]; exact List.mem_cons_self)
              rw [mem_nbSet_iff] at hx0A
              rcases hx0A with ⟨u0, hu0I, hu0x0⟩
              have hu0NS : u0 ∈ NS := List.mem_filter.mpr
                ⟨hu0I, List.any_eq_true.mpr ⟨x0, by rw [hSlist]; exact List.mem_cons_self, H.symm u0 x0 ▸ hu0x0⟩⟩
              exact List.length_pos_of_mem hu0NS
          have hS_le_A : S.length ≤ A.length := nodup_length_le_of_subset hSnd hSsub
          have hpartI' : NS.length + I'.length = I.length := by
            change (I.filter (fun u => NS.contains u)).length + I'.length = I.length at hpartI
            omega
          have hpartA' : S.length + (A.filter (fun x => !S.contains x)).length = A.length := by
            omega
          have hNSltS : NS.length < S.length := by
            change ¬ (S.length ≤ NS.length) at hleS; omega
          have hAleI : A.length ≤ I.length := hle
          have hI'pos : I'.length ≥ 1 := by omega
          have hI'lt : I'.length < k := by omega
          have hIH := ih I'.length hI'lt I' rfl hI'ind hI'pos
          omega
      rcases hall_marriage_theorem H.adj A.length A I rfl hAnd hI.1 hHall with ⟨Mp, hMp⟩
      let mkMatchEdge : (p : Fin d × Fin d) → p ∈ Mp → Edge d := fun p hp =>
        have hrel := (hMp.2.2 p hp).2
        mkEdge p.1 p.2 (fun heq => by rw [heq, H.loopless] at hrel; cases hrel)
      let M : List (Edge d) := Mp.attach.map (fun ⟨p, hp⟩ => mkMatchEdge p hp)
      have hMlen_eq_A : M.length = A.length := by
        have h1 : M.length = Mp.length := by simp [M]
        have h2 : Mp.length = A.length := by
          have := congrArg List.length hMp.1
          simpa using this
        omega
      apply hnotred
      refine ⟨M, A, by omega, ?_, ?_, by omega, ?_⟩
      · intro e he
        rw [List.mem_map] at he
        rcases he with ⟨⟨p, hp⟩, _, rfl⟩
        simp only [mkMatchEdge, hasEdge_mkEdge]
        exact (hMp.2.2 p hp).2
      · unfold M
        rw [List.pairwise_map]
        have hdisjAI : ∀ x ∈ A, x ∉ I := fun x hxA hxI =>
          disjoint_indep_nbSet H I hI x hxI hxA
        have hMp_pair : Mp.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
          have hfnd : (Mp.map Prod.fst).Nodup := hMp.1.symm ▸ hAnd
          have hsnd : (Mp.map Prod.snd).Nodup := hMp.2.1
          have haux : ∀ (L : List (Fin d × Fin d)), (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
              L.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
            intro L hf hs
            induction L with
            | nil => exact List.Pairwise.nil
            | cons p rest ihL =>
              rw [List.map_cons, List.nodup_cons] at hf hs
              rw [List.pairwise_cons]
              refine ⟨fun q hq => ⟨?_, ?_⟩, ihL hf.2 hs.2⟩
              · intro h; exact hf.1 (List.mem_map.mpr ⟨q, hq, h.symm⟩)
              · intro h; exact hs.1 (List.mem_map.mpr ⟨q, hq, h.symm⟩)
          exact haux Mp hfnd hsnd
        have hpa : Mp.attach.Pairwise (fun a b => a.1.1 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) := by
          have hEq : Mp.attach.map Subtype.val = Mp := by
            unfold List.attach
            have hgen : ∀ (l : List (Fin d × Fin d)) (P : (Fin d × Fin d) → Prop) (H : ∀ a ∈ l, P a),
                (l.attachWith P H).map Subtype.val = l := by
              intro l P H
              induction l with
              | nil => rfl
              | cons a rest ih =>
                simp only [List.attachWith, List.pmap, List.map_cons]
                exact congrArg (a :: ·) (ih (fun x hx => H x (List.mem_cons_of_mem a hx)))
            exact hgen Mp _ _
          have h2 : (Mp.attach.map Subtype.val).Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
            rw [hEq]; exact hMp_pair
          exact List.pairwise_map.mp h2
        refine hpa.imp ?_
        intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ hne
        have hp1A : p1.1 ∈ A := hMp.1 ▸ List.mem_map.mpr ⟨p1, hp1, rfl⟩
        have hp2A : p2.1 ∈ A := hMp.1 ▸ List.mem_map.mpr ⟨p2, hp2, rfl⟩
        have hp1I : p1.2 ∈ I := (hMp.2.2 p1 hp1).1
        have hp2I : p2.2 ∈ I := (hMp.2.2 p2 hp2).1
        have h12_1 : p1.1 ≠ p2.2 := fun h => hdisjAI p1.1 hp1A (h ▸ hp2I)
        have h12_2 : p1.2 ≠ p2.1 := fun h => hdisjAI p2.1 hp2A (h ▸ hp1I)
        have he1 := (mkEdge_mem_iff p1.1 p1.2 _ (mkMatchEdge p1 hp1)).mp rfl
        have he2 := (mkEdge_mem_iff p2.1 p2.2 _ (mkMatchEdge p2 hp2)).mp rfl
        rcases he1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases he2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
          rw [hu1, hv1, hu2, hv2]
        · exact ⟨hne.1, h12_1, h12_2, hne.2⟩
        · exact ⟨h12_1, hne.1, hne.2, h12_2⟩
        · exact ⟨h12_2, hne.2, hne.1, h12_1⟩
        · exact ⟨hne.2, h12_2, h12_1, hne.1⟩
      · intro e heG _ ⟨m, hmM, hinc⟩
        rw [List.mem_map] at hmM
        rcases hmM with ⟨⟨p, hp⟩, _, rfl⟩
        have hpA : p.1 ∈ A := hMp.1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        have hpI : p.2 ∈ I := (hMp.2.2 p hp).1
        have hmp := (mkEdge_mem_iff p.1 p.2 _ (mkMatchEdge p hp)).mp rfl
        have he_in_AI : (e.u ∈ A ∨ e.u ∈ I) ∨ (e.v ∈ A ∨ e.v ∈ I) := by
          rcases hmp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hinc
          · rcases hinc with h | h | h | h
            · left; left; exact h ▸ hpA
            · left; right; exact h ▸ hpI
            · right; left; exact h ▸ hpA
            · right; right; exact h ▸ hpI
          · rcases hinc with h | h | h | h
            · left; right; exact h ▸ hpI
            · left; left; exact h ▸ hpA
            · right; right; exact h ▸ hpI
            · right; left; exact h ▸ hpA
        rcases he_in_AI with (huA | huI) | (hvA | hvI)
        · left; exact huA
        · right; exact (mem_nbSet_iff H I e.v).mpr ⟨e.u, huI, heG⟩
        · right; exact hvA
        · left; exact (mem_nbSet_iff H I e.u).mpr ⟨e.v, hvI, H.symm e.u e.v ▸ heG⟩

/-- Corollary 3a: Every non-star-reducible graph with `δ ≥ 1` has `δ ≥ 2`. -/
theorem minDeg_ge_two_of_non_star_reducible (H : SGraph d)
    (hmin : ∀ u : Fin d, H.deg u ≥ 1) (hnotred : ¬ H.IsStarReducible) (u : Fin d) :
    H.deg u ≥ 2 := by
  have hI : H.IsIndep [u] := ⟨nodup_singleton_list u, fun a ha b hb => by
    rw [List.mem_singleton] at ha hb; subst ha; subst hb; exact H.loopless _⟩
  have hgt := strict_hall_from_non_star_reducible H hmin hnotred [u] hI (Nat.le_refl 1)
  have heq : (H.nbSet [u]).length = H.deg u := by
    unfold nbSet deg; congr 1; congr 1; funext w; simp
  rw [heq] at hgt
  exact hgt

/-- Corollary 3b: Every independent set `I` in a non-star-reducible graph satisfies `2 * |I| + 1 ≤ d`. -/
theorem indep_bound_of_non_star_reducible (H : SGraph d)
    (hmin : ∀ u : Fin d, H.deg u ≥ 1) (hnotred : ¬ H.IsStarReducible)
    (I : List (Fin d)) (hI : H.IsIndep I) (hIpos : I.length ≥ 1) :
    2 * I.length + 1 ≤ d := by
  have hgt := strict_hall_from_non_star_reducible H hmin hnotred I hI hIpos
  have hsum := disjoint_nodup_length_sum hI.1 (H.nbSet_nodup I)
    (disjoint_indep_nbSet H I hI)
    (fun x _ => List.mem_finRange x) (fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at hsum
  omega

/-- Corollary 3c: In a triangle-free non-star-reducible graph, `2 * deg(u) + 1 ≤ d`. -/
theorem maxDeg_bound_of_tf_non_star_reducible (H : SGraph d)
    (htf : H.IsTriangleFree) (hmin : ∀ u : Fin d, H.deg u ≥ 1)
    (hnotred : ¬ H.IsStarReducible) (u : Fin d) :
    2 * H.deg u + 1 ≤ d := by
  let I := H.nbList u
  have hInd : H.IsIndep I := by
    refine ⟨H.nbList_nodup u, ?_⟩
    intro a ha b hb
    have hua := (mem_nbList_iff H u a).mp ha
    have hub := (mem_nbList_iff H u b).mp hb
    cases hab : H.adj a b
    · rfl
    · exact absurd (htf u a b hua hub hab) False.elim
  have hIpos : I.length ≥ 1 := hmin u
  exact indep_bound_of_non_star_reducible H hmin hnotred I hInd hIpos

-- =========================================================================
-- 4. THEOREM 4: RAMSEY R(3,3) = 6 AND R(3,4) = 9
-- =========================================================================

/-- **Ramsey R(3,3) = 6**: Every triangle-free graph on 6 vertices contains an independent 3-set. -/
theorem ramsey_r33 (H : SGraph 6) (htf : H.IsTriangleFree) :
    ∃ I : List (Fin 6), H.IsIndep I ∧ I.length = 3 := by
  let v0 : Fin 6 := ⟨0, by omega⟩
  by_cases hdeg : H.deg v0 ≥ 3
  · let nb := H.nbList v0
    have hnb_len : nb.length ≥ 3 := hdeg
    let I := nb.take 3
    have hIlen : I.length = 3 := by simp [I]; omega
    have hInd : H.IsIndep I := by
      refine ⟨(H.nbList_nodup v0).sublist (List.take_sublist 3 nb), ?_⟩
      intro a ha b hb
      have ha' := (mem_nbList_iff H v0 a).mp (List.mem_of_mem_take ha)
      have hb' := (mem_nbList_iff H v0 b).mp (List.mem_of_mem_take hb)
      cases hab : H.adj a b
      · rfl
      · exact False.elim (htf v0 a b ha' hb' hab)
    exact ⟨I, hInd, hIlen⟩
  · let R := (allFin 6).filter (fun u => !(u == v0 || H.adj v0 u))
    have hRnd : R.Nodup := (List.nodup_finRange 6).filter _
    have hRlen : R.length ≥ 3 := by
      have hnb_le : (H.nbList v0).length ≤ 2 := by rw [nbList_length]; omega
      have hpart := length_filter_add_filter_not (fun u : Fin 6 => u == v0 || H.adj v0 u) (allFin 6)
      have hU : (allFin 6).length = 6 := List.length_finRange
      have hsub1 : ∀ u ∈ (allFin 6).filter (fun u => u == v0 || H.adj v0 u), u ∈ v0 :: H.nbList v0 := by
        intro u hu
        rw [List.mem_filter, Bool.or_eq_true] at hu
        rcases hu.2 with h1 | h2
        · have heq : u = v0 := beq_iff_eq.mp h1
          rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem v0 ((mem_nbList_iff H v0 u).mpr h2)
      have hle1 : ((allFin 6).filter (fun u => u == v0 || H.adj v0 u)).length ≤ (v0 :: H.nbList v0).length :=
        nodup_length_le_of_subset ((List.nodup_finRange 6).filter _) hsub1
      change ((allFin 6).filter (fun u => u == v0 || H.adj v0 u)).length + R.length = (allFin 6).length at hpart
      simp only [List.length_cons] at hle1
      omega
    match hRlist : R with
    | a :: b :: c :: tail =>
      have hmem : ∀ x ∈ [a, b, c], x ∈ R := fun x hx => by
        rw [hRlist]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have hRprop : ∀ x ∈ R, x ≠ v0 ∧ H.adj v0 x = false := by
        intro x hx
        unfold R at hx
        rw [List.mem_filter] at hx
        have h2 := hx.2
        rw [Bool.not_eq_true', Bool.or_eq_false_iff] at h2
        exact ⟨fun heq => by subst heq; simp at h2, h2.2⟩
      have haP := hRprop a (hmem a (by simp))
      have hbP := hRprop b (hmem b (by simp))
      have hcP := hRprop c (hmem c (by simp))
      have hRnd' : (a :: b :: c :: tail).Nodup := hRlist ▸ hRnd
      rw [List.nodup_cons, List.nodup_cons] at hRnd'
      have hab_ne : a ≠ b := fun h => hRnd'.1 (by simp [h])
      have hac_ne : a ≠ c := fun h => hRnd'.1 (by simp [h])
      have hbc_ne : b ≠ c := fun h => hRnd'.2.1 (by simp [h])
      have hpair : ∀ x y : Fin 6, x ≠ v0 → y ≠ v0 → x ≠ y →
          H.adj v0 x = false → H.adj v0 y = false → H.adj x y = false →
          ∃ I : List (Fin 6), H.IsIndep I ∧ I.length = 3 := by
        intro x y hxv hyv hxy hvx hvy hxyf
        refine ⟨[v0, x, y], ⟨?_, ?_⟩, rfl⟩
        · simp [hxv.symm, hyv.symm, hxy]
        · intro p hp q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact H.loopless _
          · exact hvx
          · exact hvy
          · rw [H.symm]; exact hvx
          · exact H.loopless _
          · exact hxyf
          · rw [H.symm]; exact hvy
          · rw [H.symm]; exact hxyf
          · exact H.loopless _
      cases hab : H.adj a b
      · exact hpair a b haP.1 hbP.1 hab_ne haP.2 hbP.2 hab
      · cases hac : H.adj a c
        · exact hpair a c haP.1 hcP.1 hac_ne haP.2 hcP.2 hac
        · cases hbc : H.adj b c
          · exact hpair b c hbP.1 hcP.1 hbc_ne hbP.2 hcP.2 hbc
          · exact False.elim (htf a b c hab hac hbc)
    | [] => simp at hRlen
    | [_] => simp at hRlen
    | [_, _] => simp at hRlen

/-- Handshaking Lemma: the sum of all degrees of any finite simple graph is even. -/
theorem sum_deg_even (G : SGraph n) : 2 ∣ ((allFin n).map G.deg).sum := by
  have hsum_eq : ((allFin n).map G.deg).sum = 2 * G.numEdges := by
    unfold deg numEdges edgeList allFin
    have hsplit : ∀ u : Fin n,
        ((List.finRange n).filter (fun v => G.adj u v)).length =
        ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length +
        ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length := by
      intro u
      have h1 := length_filter_add_filter_not (fun v : Fin n => decide (u.val < v.val))
        ((List.finRange n).filter (fun v => G.adj u v))
      rw [List.filter_filter, List.filter_filter] at h1
      have heq2 : (List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v) =
          (List.finRange n).filter (fun v => !decide (u.val < v.val) && G.adj u v) := by
        congr 1; funext v
        by_cases huv : u = v
        · subst huv; simp [G.loopless]
        · by_cases hlt : u.val < v.val
          · have hgt : ¬ (v.val < u.val) := by omega
            simp [hlt, hgt]
          · have hgt : v.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              (fun h => huv (Fin.ext h.symm))
            simp [hlt, hgt]
      rw [heq2, h1]
    have hsum_add : ∀ (L : List (Fin n)) (f g : Fin n → Nat),
        (L.map (fun u => f u + g u)).sum = (L.map f).sum + (L.map g).sum := by
      intro L f g
      induction L with
      | nil => simp
      | cons a rest ih => simp [ih]; omega
    have hupper_eq_edges :
        ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length)).sum =
        ((List.finRange n).flatMap fun u =>
          (List.finRange n).filterMap fun v =>
            if h : u.val < v.val then if G.adj u v then some (⟨u, v, h⟩ : Edge n) else none else none).length := by
      rw [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro u _
      induction (List.finRange n) with
      | nil => simp
      | cons v rest ih =>
        by_cases hlt : u.val < v.val
        · cases hadj : G.adj u v <;> simp [hlt, hadj, ih]
        · simp [hlt, ih]
    have hswap : ∀ (L1 L2 : List (Fin n)) (p : Fin n → Fin n → Bool),
        (L1.map (fun u => (L2.filter (fun v => p u v)).length)).sum =
        (L2.map (fun v => (L1.filter (fun u => p u v)).length)).sum := by
      intro L1 L2 p
      induction L1 with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
        exact (sum_map_zero L2).symm
      | cons u rest ih1 =>
        simp only [List.map_cons, List.sum_cons, ih1]
        have hstep : ∀ (L : List (Fin n)),
            (L.filter (fun v => p u v)).length + (L.map (fun v => (rest.filter (fun x => p x v)).length)).sum =
            (L.map (fun v => ((u :: rest).filter (fun x => p x v)).length)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons v rL ihL =>
            cases hp : p u v <;> simp [hp, ← ihL] <;> omega
        exact hstep L2
    have hlower_eq_upper :
        ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length)).sum =
        ((List.finRange n).map (fun u => ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length)).sum := by
      rw [hswap (List.finRange n) (List.finRange n) (fun u v => decide (v.val < u.val) && G.adj u v)]
      congr 1
      apply List.map_congr_left
      intro v _
      congr 1; congr 1; funext u
      rw [G.symm u v]
    have hmap_eq : (List.finRange n).map (fun u => ((List.finRange n).filter (fun v => G.adj u v)).length) =
        (List.finRange n).map (fun u =>
          ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length +
          ((List.finRange n).filter (fun v => decide (v.val < u.val) && G.adj u v)).length) :=
      List.map_congr_left (fun u _ => hsplit u)
    rw [hmap_eq, hsum_add, hlower_eq_upper, hupper_eq_edges]
    omega
  exact ⟨G.numEdges, hsum_eq⟩

/-- **Ramsey R(3,4) = 9**: Every triangle-free graph on 9 vertices contains an independent 4-set. -/
theorem ramsey_r34 (H : SGraph 9) (htf : H.IsTriangleFree) :
    ∃ I : List (Fin 9), H.IsIndep I ∧ I.length = 4 := by
  by_cases hex4 : ∃ v : Fin 9, H.deg v ≥ 4
  · rcases hex4 with ⟨v, hv⟩
    let I := (H.nbList v).take 4
    have hIlen : I.length = 4 := by
      have hlen : (H.nbList v).length = H.deg v := rfl
      simp [I]; omega
    have hInd : H.IsIndep I := by
      refine ⟨(H.nbList_nodup v).sublist (List.take_sublist 4 _), ?_⟩
      intro a ha b hb
      have ha' := (mem_nbList_iff H v a).mp (List.mem_of_mem_take ha)
      have hb' := (mem_nbList_iff H v b).mp (List.mem_of_mem_take hb)
      cases hab : H.adj a b
      · rfl
      · exact False.elim (htf v a b ha' hb' hab)
    exact ⟨I, hInd, hIlen⟩
  · have hex2 : ∃ v : Fin 9, H.deg v ≤ 2 := by
      by_cases h : (allFin 9).any (fun v => decide (H.deg v ≤ 2)) = true
      · rw [List.any_eq_true] at h
        rcases h with ⟨v, _, hv⟩
        exact ⟨v, by simpa using hv⟩
      · exfalso
        have hall3 : ∀ v : Fin 9, H.deg v = 3 := by
          intro v
          have hle3 : H.deg v ≤ 3 := by
            by_cases h4 : H.deg v ≥ 4
            · exact False.elim (hex4 ⟨v, h4⟩)
            · omega
          have hge3 : ¬ (H.deg v ≤ 2) := fun h2 => h (List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simpa using h2⟩)
          omega
        have hsum27 : ((allFin 9).map H.deg).sum = 27 := by
          have hmap : (allFin 9).map H.deg = (allFin 9).map (fun _ => 3) :=
            List.map_congr_left (fun v _ => hall3 v)
          rw [hmap]; decide
        rcases sum_deg_even H with ⟨m, hm⟩
        rw [hsum27] at hm
        omega
    rcases hex2 with ⟨v0, hv0⟩
    let R := (allFin 9).filter (fun u => !(u == v0 || H.adj v0 u))
    have hRnd : R.Nodup := (List.nodup_finRange 9).filter _
    have hRlen : R.length ≥ 6 := by
      have hnb_le : (H.nbList v0).length ≤ 2 := by rw [nbList_length]; omega
      have hpart := length_filter_add_filter_not (fun u : Fin 9 => u == v0 || H.adj v0 u) (allFin 9)
      have hU : (allFin 9).length = 9 := List.length_finRange
      have hsub1 : ∀ u ∈ (allFin 9).filter (fun u => u == v0 || H.adj v0 u), u ∈ v0 :: H.nbList v0 := by
        intro u hu
        rw [List.mem_filter, Bool.or_eq_true] at hu
        rcases hu.2 with h1 | h2
        · have heq : u = v0 := beq_iff_eq.mp h1
          rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem v0 ((mem_nbList_iff H v0 u).mpr h2)
      have hle1 : ((allFin 9).filter (fun u => u == v0 || H.adj v0 u)).length ≤ (v0 :: H.nbList v0).length :=
        nodup_length_le_of_subset ((List.nodup_finRange 9).filter _) hsub1
      change ((allFin 9).filter (fun u => u == v0 || H.adj v0 u)).length + R.length = (allFin 9).length at hpart
      simp only [List.length_cons] at hle1
      omega
    let R6 := R.take 6
    have hR6len : R6.length = 6 := by simp [R6]; omega
    have hR6nd : R6.Nodup := hRnd.sublist (List.take_sublist 6 R)
    let emb6 : Fin 6 → Fin 9 := fun i => R6[i.val]'(by rw [hR6len]; exact i.isLt)
    have hemb6_inj : ∀ i j : Fin 6, emb6 i = emb6 j → i = j := by
      intro i j heq
      exact Fin.ext (nodup_getElem_inj R6 hR6nd i.val j.val (by rw [hR6len]; exact i.isLt) (by rw [hR6len]; exact j.isLt) heq)
    let H6 : SGraph 6 := {
      adj := fun i j => H.adj (emb6 i) (emb6 j)
      symm := fun i j => H.symm _ _
      loopless := fun i => H.loopless _
    }
    have htf6 : H6.IsTriangleFree := fun a b c h1 h2 h3 => htf _ _ _ h1 h2 h3
    rcases ramsey_r33 H6 htf6 with ⟨I3, hI3ind, hI3len⟩
    let I4 := v0 :: I3.map emb6
    have hRprop : ∀ x ∈ R, x ≠ v0 ∧ H.adj v0 x = false := by
      intro x hx
      unfold R at hx
      rw [List.mem_filter] at hx
      have h2 := hx.2
      rw [Bool.not_eq_true', Bool.or_eq_false_iff] at h2
      exact ⟨fun heq => by subst heq; simp at h2, h2.2⟩
    refine ⟨I4, ⟨?_, ?_⟩, by simp [I4, hI3len]⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hv0mem
        rw [List.mem_map] at hv0mem
        rcases hv0mem with ⟨i, _, hi⟩
        have hmemR : emb6 i ∈ R := List.mem_of_mem_take (List.getElem_mem (by rw [hR6len]; exact i.isLt))
        exact (hRprop (emb6 i) hmemR).1 hi
      · have hmap_nd : ∀ (L : List (Fin 6)), L.Nodup → (L.map emb6).Nodup := by
          intro L hL
          induction L with
          | nil => exact List.nodup_nil
          | cons a rest ihL =>
            rw [List.nodup_cons] at hL
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihL hL.2⟩
            intro hmem; rw [List.mem_map] at hmem
            rcases hmem with ⟨b, hb, hba⟩
            exact hL.1 (hemb6_inj b a hba ▸ hb)
        exact hmap_nd I3 hI3ind.1
    · intro x hx y hy
      have hnoAdj : ∀ i : Fin 6, H.adj v0 (emb6 i) = false := fun i =>
        (hRprop (emb6 i) (List.mem_of_mem_take (List.getElem_mem (by rw [hR6len]; exact i.isLt)))).2
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact H.loopless _
        · rw [List.mem_map] at hy'; rcases hy' with ⟨j, _, rfl⟩; exact hnoAdj j
      · rw [List.mem_map] at hx'; rcases hx' with ⟨i, hi, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [H.symm]; exact hnoAdj i
        · rw [List.mem_map] at hy'; rcases hy' with ⟨j, hj, rfl⟩
          exact hI3ind.2 i hi j hj

-- =========================================================================
-- 5. THEOREM 5: STAR-EXPANSION DEGREE-9 NEIGHBOR CAP (4 * |S| ≤ 3 * (d - 1))
-- =========================================================================

/-- **Theorem 5 (Star-Expansion Neighbor Cap)**:
    Let `H : SGraph d` be a non-star-reducible graph with `δ(H) ≥ 1`, and let `S ⊆ Fin d`
    be a duplicate-free vertex list such that `H[S]` has maximum degree `≤ 1`.
    Then `4 * S.length ≤ 3 * (d - 1)`. -/
theorem deg9_neighbor_cap (H : SGraph d)
    (hmin : ∀ u : Fin d, H.deg u ≥ 1)
    (hnotred : ¬ H.IsStarReducible)
    (S : List (Fin d)) (hSnd : S.Nodup)
    (hMaxDeg1 : ∀ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, H.adj u x = true → H.adj u y = true → x = y) :
    4 * S.length ≤ 3 * (d - 1) := by
  let M : List (Edge d) := H.edgeList.filter (fun e => S.contains e.u && S.contains e.v)
  have hMnd : M.Nodup := H.edgeList_nodup.filter _
  have hMed : ∀ e ∈ M, H.hasEdge e = true := fun e he =>
    (mem_edgeList_iff H e).mp (List.mem_filter.mp he).1
  have hMS : ∀ e ∈ M, e.u ∈ S ∧ e.v ∈ S := fun e he => by
    have hf := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hf
    exact hf
  have hMdisj : M.Pairwise (fun e1 e2 => e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v) := by
    have hdisjNe : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
        e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v := by
      intro e1 h1 e2 h2 hne
      have hs1 := hMS e1 h1; have hs2 := hMS e2 h2
      have ha1 := hMed e1 h1; have ha2 := hMed e2 h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq
        have hv : e1.v = e2.v := hMaxDeg1 e1.u hs1.1 e1.v hs1.2 e2.v hs2.2 ha1 (heq ▸ ha2)
        cases e1; cases e2; simp_all
      · intro heq
        have hv : e1.v = e2.u := hMaxDeg1 e1.u hs1.1 e1.v hs1.2 e2.u hs2.1 ha1 (heq ▸ H.symm e2.u e2.v ▸ ha2)
        have hlt1 := e1.hlt; have hlt2 := e2.hlt; rw [heq, hv] at hlt1; omega
      · intro heq
        have hu : e1.u = e2.v := hMaxDeg1 e1.v hs1.2 e1.u hs1.1 e2.v hs2.2 (H.symm _ _ ▸ ha1) (heq ▸ ha2)
        have hlt1 := e1.hlt; have hlt2 := e2.hlt; rw [heq, hu] at hlt1; omega
      · intro heq
        have hu : e1.u = e2.u := hMaxDeg1 e1.v hs1.2 e1.u hs1.1 e2.u hs2.1 (H.symm _ _ ▸ ha1) (heq ▸ H.symm _ _ ▸ ha2)
        cases e1; cases e2; simp_all
    have hpw : ∀ (L : List (Edge d)), L.Nodup → (∀ a ∈ L, ∀ b ∈ L, a ≠ b →
        a.u ≠ b.u ∧ a.u ≠ b.v ∧ a.v ≠ b.u ∧ a.v ≠ b.v) →
        L.Pairwise (fun a b => a.u ≠ b.u ∧ a.u ≠ b.v ∧ a.v ≠ b.u ∧ a.v ≠ b.v) := by
      intro L hLnd hL
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x rest ihL =>
        rw [List.nodup_cons] at hLnd
        rw [List.pairwise_cons]
        refine ⟨fun y hy => hL x List.mem_cons_self y (List.mem_cons_of_mem x hy) (fun h => hLnd.1 (h ▸ hy)),
          ihL hLnd.2 (fun a ha b hb => hL a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    exact hpw M hMnd hdisjNe
  let dropV := M.map Edge.v
  let I := S.filter (fun u => !dropV.contains u)
  have hdropNd : dropV.Nodup := List.pairwise_map.mpr (hMdisj.imp fun h => h.2.2.2)
  have hdropSub : ∀ u ∈ dropV, u ∈ S := by
    intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨e, he, rfl⟩; exact (hMS e he).2
  have hpartS := length_filter_add_filter_not (fun u => dropV.contains u) S
  have hdropEq : (S.filter (fun u => dropV.contains u)).length = M.length := by
    have h1 : (S.filter (fun u => dropV.contains u)).length = dropV.length := by
      apply Nat.le_antisymm
      · exact nodup_length_le_of_subset (hSnd.filter _) (fun u hu =>
          List.contains_iff_mem.mp (List.mem_filter.mp hu).2)
      · exact nodup_length_le_of_subset hdropNd (fun u hu =>
          List.mem_filter.mpr ⟨hdropSub u hu, List.contains_iff_mem.mpr hu⟩)
    rw [h1]; simp [dropV]
  have hIlen : I.length + M.length = S.length := by
    change (S.filter (fun u => dropV.contains u)).length + I.length = S.length at hpartS
    omega
  have hIind : H.IsIndep I := by
    refine ⟨hSnd.filter _, ?_⟩
    intro a ha b hb
    cases hab : H.adj a b
    · rfl
    · exfalso
      have hne : a ≠ b := fun h => by subst h; rw [H.loopless] at hab; cases hab
      let eab := mkEdge a b hne
      have haS := (List.mem_filter.mp ha).1
      have hbS := (List.mem_filter.mp hb).1
      have heab_ep := (mkEdge_mem_iff a b hne eab).mp rfl
      have heabM : eab ∈ M := by
        unfold M
        rw [List.mem_filter]
        refine ⟨(mem_edgeList_iff H eab).mpr (by rw [hasEdge_mkEdge]; exact hab), ?_⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem]
        rcases heab_ep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact ⟨haS, hbS⟩
        · exact ⟨hbS, haS⟩
      have hv_drop : eab.v ∈ dropV := List.mem_map.mpr ⟨eab, heabM, rfl⟩
      rcases heab_ep with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2] at hv_drop
        have hnot : b ∉ dropV := by simpa using (List.mem_filter.mp hb).2
        exact hnot hv_drop
      · rw [h2] at hv_drop
        have hnot : a ∉ dropV := by simpa using (List.mem_filter.mp ha).2
        exact hnot hv_drop
  have hBound1 : 2 * I.length ≤ d - 1 := by
    by_cases hIpos : I.length ≥ 1
    · have hb := indep_bound_of_non_star_reducible H hmin hnotred I hIind hIpos
      omega
    · omega
  by_cases hMpos : M.length ≥ 1
  · let C := (allFin d).filter (fun u => !S.contains u)
    have hClen_eq : S.length + C.length = d := by
      have hpart := length_filter_add_filter_not (fun u => S.contains u) (allFin d)
      have hSeq : ((allFin d).filter (fun u => S.contains u)).length = S.length := by
        apply Nat.le_antisymm
        · exact nodup_length_le_of_subset ((List.nodup_finRange d).filter _) (fun u hu =>
            List.contains_iff_mem.mp (List.mem_filter.mp hu).2)
        · exact nodup_length_le_of_subset hSnd (fun u hu =>
            List.mem_filter.mpr ⟨List.mem_finRange u, List.contains_iff_mem.mpr hu⟩)
      have hUlen : (allFin d).length = d := List.length_finRange
      change ((allFin d).filter (fun u => S.contains u)).length + C.length = (allFin d).length at hpart
      omega
    have hCgtM : C.length > M.length := by
      by_cases hle : C.length ≤ M.length
      · exfalso
        apply hnotred
        refine ⟨M, C, hMpos, hMed, hMdisj, hle, ?_⟩
        intro e heG heNotM _
        by_cases huS : e.u ∈ S
        · by_cases hvS : e.v ∈ S
          · exfalso
            apply heNotM
            unfold M
            rw [List.mem_filter]
            exact ⟨(mem_edgeList_iff H e).mpr heG, by simp [huS, hvS]⟩
          · right
            unfold C; rw [List.mem_filter]
            refine ⟨List.mem_finRange e.v, ?_⟩
            cases hc : S.contains e.v
            · rfl
            · exact absurd (List.contains_iff_mem.mp hc) hvS
        · left
          unfold C; rw [List.mem_filter]
          refine ⟨List.mem_finRange e.u, ?_⟩
          cases hc : S.contains e.u
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) huS
      · omega
    omega
  · omega

-- =========================================================================
-- 6. THEOREM 6: EXACT INTEGER DISCHARGING (7 * ∑ d(v) ≥ 67 * n)
-- =========================================================================

/-- Number of degree-9 neighbors of vertex `u` in `G`. -/
def deg9Nb (G : SGraph n) (u : Fin n) : Nat :=
  ((allFin n).filter (fun v => G.adj u v && decide (G.deg v = 9))).length

/-- Number of neighbors of vertex `v` of degree `≥ 10` in `G`. -/
def degGe10Nb (G : SGraph n) (v : Fin n) : Nat :=
  ((allFin n).filter (fun u => G.adj v u && decide (G.deg u ≥ 10))).length

/-- **Theorem 6 (Exact Integer Discharging — MAD ≥ 67/7)**:
    If `G : SGraph n` satisfies:
      (1) `δ(G) ≥ 9`,
      (2) every degree-9 vertex has at most 1 degree-9 neighbor (`Δ(G[V_9]) ≤ 1`),
      (3) every vertex `u` of degree `d ≥ 10` satisfies `4 * deg9Nb(u) ≤ 3 * (d - 1)`,
    then `7 * (∑ v, G.deg v) ≥ 67 * n`. -/
theorem discharging_mad_67_div_7 (G : SGraph n)
    (hmin9 : ∀ v : Fin n, G.deg v ≥ 9)
    (hmax9 : ∀ v : Fin n, G.deg v = 9 → G.deg9Nb v ≤ 1)
    (hcap : ∀ u : Fin n, G.deg u ≥ 10 → 4 * G.deg9Nb u ≤ 3 * (G.deg u - 1)) :
    7 * ((allFin n).map G.deg).sum ≥ 67 * n := by
  have hswap : ∀ (L1 L2 : List (Fin n)) (p : Fin n → Fin n → Bool),
      (L1.map (fun u => (L2.filter (fun v => p u v)).length)).sum =
      (L2.map (fun v => (L1.filter (fun u => p u v)).length)).sum := by
    intro L1 L2 p
    induction L1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
      exact (sum_map_zero L2).symm
    | cons u rest ih1 =>
      simp only [List.map_cons, List.sum_cons, ih1]
      have hstep : ∀ (L : List (Fin n)),
          (L.filter (fun v => p u v)).length + (L.map (fun v => (rest.filter (fun x => p x v)).length)).sum =
          (L.map (fun v => ((u :: rest).filter (fun x => p x v)).length)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons v rL ihL =>
          cases hp : p u v <;> simp [hp, ← ihL] <;> omega
      exact hstep L2
  let send : Fin n → Nat := fun u => if G.deg u ≥ 10 then G.deg9Nb u else 0
  let recv : Fin n → Nat := fun v => if G.deg v = 9 then G.degGe10Nb v else 0
  have hcut : ((allFin n).map recv).sum = ((allFin n).map send).sum := by
    have hrecv_eq : ∀ v : Fin n, recv v =
        ((allFin n).filter (fun u => decide (G.deg v = 9) && G.adj v u && decide (G.deg u ≥ 10))).length := by
      intro v
      unfold recv degGe10Nb
      by_cases h9 : G.deg v = 9
      · simp only [h9, ↓reduceIte, decide_true, Bool.true_and]
      · simp only [h9, ↓reduceIte, decide_false, Bool.false_and]
        rw [filter_const_false_nil]; rfl
    have hsend_eq : ∀ u : Fin n, send u =
        ((allFin n).filter (fun v => decide (G.deg v = 9) && G.adj v u && decide (G.deg u ≥ 10))).length := by
      intro u
      unfold send deg9Nb
      by_cases h10 : G.deg u ≥ 10
      · simp only [h10, ↓reduceIte, decide_true, Bool.and_true]
        congr 1; congr 1; funext v
        rw [G.symm v u, Bool.and_comm]
      · simp only [h10, ↓reduceIte, decide_false, Bool.and_false]
        rw [filter_const_false_nil]; rfl
    rw [List.map_congr_left (fun v _ => hrecv_eq v),
        List.map_congr_left (fun u _ => hsend_eq u)]
    exact hswap (allFin n) (allFin n) (fun v u => decide (G.deg v = 9) && G.adj v u && decide (G.deg u ≥ 10))
  have hlocal : ∀ v : Fin n, 14 * G.deg v + recv v ≥ 134 + send v := by
    intro v
    have hd9 := hmin9 v
    by_cases hv9 : G.deg v = 9
    · have hnot10 : ¬ (G.deg v ≥ 10) := by omega
      have hpart := length_filter_add_filter_not (fun u => decide (G.deg u = 9))
        ((allFin n).filter (fun u => G.adj v u))
      rw [List.filter_filter, List.filter_filter] at hpart
      have h9_eq : (allFin n).filter (fun u => decide (G.deg u = 9) && G.adj v u) =
          (allFin n).filter (fun u => G.adj v u && decide (G.deg u = 9)) := by
        congr 1; funext u; exact Bool.and_comm _ _
      have hge10_eq : (allFin n).filter (fun u => !decide (G.deg u = 9) && G.adj v u) =
          (allFin n).filter (fun u => G.adj v u && decide (G.deg u ≥ 10)) := by
        congr 1; funext u
        have hdu := hmin9 u
        by_cases h9u : G.deg u = 9
        · simp [h9u]
        · have hy10 : G.deg u ≥ 10 := by omega
          simp [h9u, hy10]
      rw [h9_eq, hge10_eq] at hpart
      change G.deg9Nb v + G.degGe10Nb v = G.deg v at hpart
      have hm9 := hmax9 v hv9
      have hsend0 : send v = 0 := by unfold send; simp [hnot10]
      have hrecv9 : recv v = G.degGe10Nb v := by unfold recv; simp [hv9]
      rw [hsend0, hrecv9]
      omega
    · have hv10 : G.deg v ≥ 10 := by omega
      have hcapv := hcap v hv10
      simp only [recv, send, hv9, hv10, ↓reduceIte]
      omega
  have hsum_ineq : ∀ (L : List (Fin n)),
      14 * (L.map G.deg).sum + (L.map recv).sum ≥ 134 * L.length + (L.map send).sum := by
    intro L
    induction L with
    | nil => simp
    | cons v rest ih =>
      have hv := hlocal v
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have htot := hsum_ineq (allFin n)
  have hUlen : (allFin n).length = n := List.length_finRange
  rw [hcut, hUlen] at htot
  omega

end SGraph
end TuzaK4Free
