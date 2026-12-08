/-
  TuzaK4Free/Basic.lean
  Core graph-theoretic framework for Tuza's Conjecture on K4-free graphs (Init-only, 0 sorry):
    - SGraph n, Edge n, Tri n, delEdges, numEdges
    - Constructive nu(G) and tau(G) with complete universal specifications
    - Master Packing-Transversal Reduction Lemma
    - Triangle-Free Edge Removal Lemma
    - Matching-Subtracted Star Reducibility Lemma (Theorem 1)
    - Two-Vertex Rim-Covered Cluster Reducibility Lemma (Theorem 2)
-/

namespace TuzaK4Free

/-- A finite simple graph on `Fin n` with decidable Boolean adjacency. -/
structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace SGraph

variable {n : Nat}

/-- Canonical undirected edge represented as a pair `(u, v)` with `u.val < v.val`. -/
structure Edge (n : Nat) where
  u : Fin n
  v : Fin n
  hlt : u.val < v.val
deriving DecidableEq, Repr

/-- Canonical edge constructor from two distinct vertices. -/
def mkEdge {n : Nat} (a b : Fin n) (hne : a ≠ b) : Edge n :=
  if h : a.val < b.val then ⟨a, b, h⟩
  else ⟨b, a, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hne (Fin.ext heq.symm))⟩

theorem mkEdge_symm {n : Nat} (a b : Fin n) (hne : a ≠ b) :
    mkEdge a b hne = mkEdge b a hne.symm := by
  unfold mkEdge
  by_cases h : a.val < b.val
  · have h2 : ¬ (b.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt h)
    simp [h, h2]
  · have h2 : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hne (Fin.ext heq.symm))
    simp [h, h2]

theorem mkEdge_mem_iff {n : Nat} (a b : Fin n) (hne : a ≠ b) (e : Edge n) :
    mkEdge a b hne = e ↔ (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a) := by
  unfold mkEdge
  by_cases h : a.val < b.val
  · simp only [h, ↓reduceDIte]
    constructor
    · intro heq; subst heq; left; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd e.hlt (Nat.not_lt.mpr (Nat.le_of_lt h))
  · simp only [h, ↓reduceDIte]
    constructor
    · intro heq; subst heq; right; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd e.hlt h
      · rfl

/-- Whether an edge belongs to `G`. -/
def hasEdge (G : SGraph n) (e : Edge n) : Bool := G.adj e.u e.v

theorem hasEdge_mkEdge (G : SGraph n) (a b : Fin n) (hne : a ≠ b) :
    G.hasEdge (mkEdge a b hne) = G.adj a b := by
  unfold hasEdge mkEdge
  by_cases h : a.val < b.val
  · simp [h]
  · simp [h, G.symm]

/-- Canonical triangle represented as `(a, b, c)` with `a < b < c`. -/
structure Tri (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  hab : a.val < b.val
  hbc : b.val < c.val
deriving DecidableEq, Repr

/-- Whether a triple is a triangle of `G`. -/
def hasTri (G : SGraph n) (t : Tri n) : Bool :=
  G.adj t.a t.b && G.adj t.a t.c && G.adj t.b t.c

/-- The three edges of a triangle. -/
def triEdges {n : Nat} (t : Tri n) : List (Edge n) :=
  [ ⟨t.a, t.b, t.hab⟩,
    ⟨t.a, t.c, Nat.lt_trans t.hab t.hbc⟩,
    ⟨t.b, t.c, t.hbc⟩ ]

/-- Whether two triangles share at least one edge. -/
def sharesEdge {n : Nat} (t1 t2 : Tri n) : Bool :=
  (triEdges t1).any (fun e => (triEdges t2).contains e)

theorem sharesEdge_symm {n : Nat} (t1 t2 : Tri n) :
    sharesEdge t1 t2 = sharesEdge t2 t1 := by
  unfold sharesEdge
  cases h1 : (triEdges t1).any (fun e => (triEdges t2).contains e)
  · symm
    rw [Bool.eq_false_iff]
    intro h2
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨e, he2, he1⟩
    have he1' : e ∈ triEdges t1 := List.contains_iff_mem.mp he1
    have htrue : (triEdges t1).any (fun e => (triEdges t2).contains e) = true :=
      List.any_eq_true.mpr ⟨e, he1', List.contains_iff_mem.mpr he2⟩
    rw [htrue] at h1; cases h1
  · symm
    rw [List.any_eq_true] at h1 ⊢
    rcases h1 with ⟨e, he1, he2⟩
    exact ⟨e, List.contains_iff_mem.mp he2, List.contains_iff_mem.mpr he1⟩

theorem sharesEdge_self {n : Nat} (t : Tri n) : sharesEdge t t = true := by
  unfold sharesEdge triEdges
  simp

theorem sharesEdge_iff {n : Nat} (t1 t2 : Tri n) :
    sharesEdge t1 t2 = true ↔ ∃ e, e ∈ triEdges t1 ∧ e ∈ triEdges t2 := by
  unfold sharesEdge
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, h1, h2⟩; exact ⟨e, h1, List.contains_iff_mem.mp h2⟩
  · rintro ⟨e, h1, h2⟩; exact ⟨e, h1, List.contains_iff_mem.mpr h2⟩

/-- Whether an edge set `Y` hits triangle `t`. -/
def hitsTri {n : Nat} (Y : List (Edge n)) (t : Tri n) : Bool :=
  (triEdges t).any (fun e => Y.contains e)

theorem hitsTri_iff {n : Nat} (Y : List (Edge n)) (t : Tri n) :
    hitsTri Y t = true ↔ ∃ e, e ∈ triEdges t ∧ e ∈ Y := by
  unfold hitsTri
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, h1, h2⟩; exact ⟨e, h1, List.contains_iff_mem.mp h2⟩
  · rintro ⟨e, h1, h2⟩; exact ⟨e, h1, List.contains_iff_mem.mpr h2⟩

theorem hitsTri_append {n : Nat} (Y1 Y2 : List (Edge n)) (t : Tri n) :
    hitsTri (Y1 ++ Y2) t = (hitsTri Y1 t || hitsTri Y2 t) := by
  cases h : hitsTri (Y1 ++ Y2) t
  · symm; rw [Bool.or_eq_false_iff]
    constructor
    · cases h1 : hitsTri Y1 t
      · rfl
      · rw [hitsTri_iff] at h1
        rcases h1 with ⟨e, he, hy⟩
        have ht : hitsTri (Y1 ++ Y2) t = true := (hitsTri_iff _ _).mpr ⟨e, he, List.mem_append_left Y2 hy⟩
        rw [ht] at h; cases h
    · cases h2 : hitsTri Y2 t
      · rfl
      · rw [hitsTri_iff] at h2
        rcases h2 with ⟨e, he, hy⟩
        have ht : hitsTri (Y1 ++ Y2) t = true := (hitsTri_iff _ _).mpr ⟨e, he, List.mem_append_right Y1 hy⟩
        rw [ht] at h; cases h
  · rw [hitsTri_iff] at h
    rcases h with ⟨e, he, hy⟩
    rw [List.mem_append] at hy
    rcases hy with hy1 | hy2
    · have h1 : hitsTri Y1 t = true := (hitsTri_iff _ _).mpr ⟨e, he, hy1⟩
      simp [h1]
    · have h2 : hitsTri Y2 t = true := (hitsTri_iff _ _).mpr ⟨e, he, hy2⟩
      simp [h2]

/-- All vertices `Fin n` as a list without duplicates. -/
def allFin (n : Nat) : List (Fin n) := List.finRange n

/-- All edges of `G` (without duplicates). -/
def edgeList (G : SGraph n) : List (Edge n) :=
  (allFin n).flatMap fun u =>
    (allFin n).filterMap fun v =>
      if h : u.val < v.val then
        if G.adj u v then some ⟨u, v, h⟩ else none
      else none

/-- All triangles of `G` (without duplicates). -/
def triList (G : SGraph n) : List (Tri n) :=
  (allFin n).flatMap fun a =>
    (allFin n).flatMap fun b =>
      (allFin n).filterMap fun c =>
        if h1 : a.val < b.val then
          if h2 : b.val < c.val then
            if G.adj a b && G.adj a c && G.adj b c then
              some ⟨a, b, c, h1, h2⟩
            else none
          else none
        else none

theorem mem_edgeList_iff (G : SGraph n) (e : Edge n) :
    e ∈ G.edgeList ↔ G.hasEdge e = true := by
  unfold edgeList allFin hasEdge
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨u, v, h⟩
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · intro hadj
    refine ⟨e.u, e.v, ?_⟩
    simp [e.hlt, hadj]

theorem mem_triList_iff (G : SGraph n) (t : Tri n) :
    t ∈ G.triList ↔ G.hasTri t = true := by
  unfold triList allFin hasTri
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨a, b, c, h⟩
    split at h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
    · cases h
  · intro htri
    refine ⟨t.a, t.b, t.c, ?_⟩
    simp [t.hab, t.hbc, htri]

/-- Helper: `flatMap` preserves `Nodup` when each fiber is `Nodup` and fibers are pairwise disjoint. -/
theorem nodup_flatMap_of {α β : Type} (l : List α) (f : α → List β)
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ?_, ?_⟩
    · exact ih hnd.2
        (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
    · intro b hb1 c hc2 heq
      subst heq
      rw [List.mem_flatMap] at hc2
      rcases hc2 with ⟨x, hx, hbx⟩
      have hne : a ≠ x := fun h => hnd.1 (h ▸ hx)
      exact hdisj a List.mem_cons_self x (List.mem_cons_of_mem a hx) hne b hb1 hbx

/-- Helper: `filterMap` preserves `Nodup` when `f` is injective on `some` outputs. -/
theorem nodup_filterMap_of {α β : Type} (l : List α) (f : α → Option β)
    (hnd : l.Nodup)
    (hinj : ∀ a1 a2 b, f a1 = some b → f a2 = some b → a1 = a2) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons_none hfa]
      exact ih hnd.2
    | some b =>
      simp only [List.filterMap_cons_some hfa]
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hb
      rw [List.mem_filterMap] at hb
      rcases hb with ⟨a2, ha2, hfa2⟩
      have heq := hinj a a2 b hfa hfa2
      exact hnd.1 (heq ▸ ha2)

/-- Helper: Nodup of `edgeList`. -/
theorem edgeList_nodup (G : SGraph n) : G.edgeList.Nodup := by
  unfold edgeList allFin
  refine nodup_flatMap_of (List.finRange n) _ (List.nodup_finRange n) ?_ ?_
  · intro u _
    refine nodup_filterMap_of (List.finRange n) _ (List.nodup_finRange n) ?_
    intro v1 v2 e h1 h2
    split at h1
    · split at h1
      · cases h1
        split at h2
        · split at h2
          · cases h2; rfl
          · cases h2
        · cases h2
      · cases h1
    · cases h1
  · intro u1 _ u2 _ hne e he1 he2
    rw [List.mem_filterMap] at he1 he2
    rcases he1 with ⟨v1, _, h1⟩
    rcases he2 with ⟨v2, _, h2⟩
    split at h1
    · split at h1
      · cases h1
        split at h2
        · split at h2
          · cases h2; exact hne rfl
          · cases h2
        · cases h2
      · cases h1
    · cases h1

/-- Number of edges of `G`. -/
def numEdges (G : SGraph n) : Nat := G.edgeList.length

/-- Delete a set of edges `Y` from `G`. -/
def delEdges (G : SGraph n) (Y : List (Edge n)) : SGraph n where
  adj u v :=
    if h : u = v then false
    else if Y.contains (mkEdge u v h) then false
    else G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp only [h, h', ↓reduceDIte, mkEdge_symm u v h, G.symm u v]
  loopless u := by simp

theorem delEdges_adj_imp (G : SGraph n) (Y : List (Edge n)) (u v : Fin n) :
    (G.delEdges Y).adj u v = true → G.adj u v = true := by
  unfold delEdges
  by_cases h : u = v
  · simp [h]
  · simp only [h, ↓reduceDIte]
    split
    · intro hc; cases hc
    · exact id

theorem delEdges_hasEdge_iff (G : SGraph n) (Y : List (Edge n)) (e : Edge n) :
    (G.delEdges Y).hasEdge e = true ↔ G.hasEdge e = true ∧ e ∉ Y := by
  unfold hasEdge delEdges
  have hne : e.u ≠ e.v := fun heq => Nat.ne_of_lt e.hlt (congrArg Fin.val heq)
  simp only [hne, ↓reduceDIte]
  have hmk : mkEdge e.u e.v hne = e := by
    rw [mkEdge_mem_iff]; left; exact ⟨rfl, rfl⟩
  rw [hmk]
  by_cases hmem : e ∈ Y
  · simp [hmem]
  · simp [hmem]

theorem delEdges_hasTri_iff (G : SGraph n) (Y : List (Edge n)) (t : Tri n) :
    (G.delEdges Y).hasTri t = true ↔ G.hasTri t = true ∧ hitsTri Y t = false := by
  unfold hasTri hitsTri triEdges
  have h1 := delEdges_hasEdge_iff G Y ⟨t.a, t.b, t.hab⟩
  have h2 := delEdges_hasEdge_iff G Y ⟨t.a, t.c, Nat.lt_trans t.hab t.hbc⟩
  have h3 := delEdges_hasEdge_iff G Y ⟨t.b, t.c, t.hbc⟩
  unfold hasEdge at h1 h2 h3
  simp only [Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff]
  rw [h1, h2, h3]
  have hc : ∀ e : Edge n, Y.contains e = false ↔ e ∉ Y := fun e => by
    constructor
    · intro hf hm; rw [List.contains_iff_mem.mpr hm] at hf; cases hf
    · intro hnm; cases h : Y.contains e
      · rfl
      · exact absurd (List.contains_iff_mem.mp h) hnm
  simp only [hc]
  constructor
  · rintro ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩
    exact ⟨⟨⟨h1a, h2a⟩, h3a⟩, h1b, h2b, h3b⟩
  · rintro ⟨⟨⟨h1a, h2a⟩, h3a⟩, h1b, h2b, h3b⟩
    exact ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩

/-- Helper: length of a Nodup list subset of another list. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ rest, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Deleting an edge present in `G` strictly decreases `numEdges`. -/
theorem delEdges_numEdges_lt (G : SGraph n) (Y : List (Edge n))
    (e0 : Edge n) (he0G : G.hasEdge e0 = true) (he0Y : e0 ∈ Y) :
    (G.delEdges Y).numEdges < G.numEdges := by
  unfold numEdges
  have hsub : ∀ e ∈ (G.delEdges Y).edgeList, e ∈ G.edgeList := by
    intro e he
    rw [mem_edgeList_iff] at he ⊢
    exact ((delEdges_hasEdge_iff G Y e).mp he).1
  have hne : e0 ∉ (G.delEdges Y).edgeList := by
    intro he
    rw [mem_edgeList_iff, delEdges_hasEdge_iff] at he
    exact he.2 he0Y
  have he0in : e0 ∈ G.edgeList := (mem_edgeList_iff G e0).mpr he0G
  have hnd : (e0 :: (G.delEdges Y).edgeList).Nodup :=
    List.nodup_cons.mpr ⟨hne, (G.delEdges Y).edgeList_nodup⟩
  have hsub2 : ∀ e ∈ e0 :: (G.delEdges Y).edgeList, e ∈ G.edgeList := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact he0in
    · exact hsub e he'
  have hle := nodup_length_le_of_subset hnd hsub2
  exact Nat.lt_of_succ_le hle

/-- Helper: Pairwise on a symmetric relation gives the relation between any two distinct elements. -/
theorem pairwise_mem_of_ne {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (hsym : ∀ x y, R x y → R y x)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsym _ _ (hp.1 a ha')
      · exact ih hp.2 ha' hb'

/-- A list of triangles `P` is a valid edge-disjoint triangle packing in `G`. -/
def IsTriPacking (G : SGraph n) (P : List (Tri n)) : Prop :=
  (∀ t ∈ P, G.hasTri t = true) ∧
  P.Pairwise (fun t1 t2 => sharesEdge t1 t2 = false)

/-- A list of edges `Y` is a valid triangle transversal of `G` (using edges of `G`). -/
def IsTriTransversal (G : SGraph n) (Y : List (Edge n)) : Prop :=
  (∀ e ∈ Y, G.hasEdge e = true) ∧
  (∀ t : Tri n, G.hasTri t = true → hitsTri Y t = true)

/-- Maximum cardinality of an edge-disjoint triangle packing. -/
def maxPackingAux (rem : List (Tri n)) (acc : List (Tri n)) : Nat :=
  match rem with
  | [] => acc.length
  | t :: rest =>
    let withoutT := maxPackingAux rest acc
    if acc.all (fun s => !sharesEdge t s) then
      max withoutT (maxPackingAux rest (t :: acc))
    else
      withoutT

def nu (G : SGraph n) : Nat := maxPackingAux G.triList []

private theorem maxPackingAux_spec (G : SGraph n) (rem acc : List (Tri n))
    (hrem : ∀ t ∈ rem, G.hasTri t = true)
    (hacc : G.IsTriPacking acc) :
    (∃ P, G.IsTriPacking P ∧ P.length = maxPackingAux rem acc) ∧
    (∀ P, G.IsTriPacking P → (∀ t ∈ P, t ∈ rem ∨ t ∈ acc) →
      (∀ t ∈ acc, t ∈ P) → P.length ≤ maxPackingAux rem acc) := by
  induction rem generalizing acc with
  | nil =>
    constructor
    · exact ⟨acc, hacc, rfl⟩
    · intro P hP hsub _
      have hPnd : P.Nodup := hP.2.imp (fun {a b} hne heq => by
        subst heq; rw [sharesEdge_self] at hne; cases hne)
      have hsub' : ∀ t ∈ P, t ∈ acc := fun t ht => by
        rcases hsub t ht with hc | ha
        · cases hc
        · exact ha
      exact nodup_length_le_of_subset hPnd hsub'
  | cons t rest ih =>
    have htG : G.hasTri t = true := hrem t List.mem_cons_self
    have hrest : ∀ s ∈ rest, G.hasTri s = true := fun s hs => hrem s (List.mem_cons_of_mem t hs)
    have ihWithout := ih acc hrest hacc
    unfold maxPackingAux
    by_cases hcompat : acc.all (fun s => !sharesEdge t s) = true
    · simp only [hcompat, ↓reduceIte]
      have haccT : G.IsTriPacking (t :: acc) := by
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact htG
          · exact hacc.1 s hs'
        · refine List.pairwise_cons.mpr ⟨?_, hacc.2⟩
          intro s hs
          have hball := List.all_eq_true.mp hcompat s hs
          simpa using hball
      have ihWith := ih (t :: acc) hrest haccT
      constructor
      · by_cases hle : maxPackingAux rest acc ≤ maxPackingAux rest (t :: acc)
        · rw [Nat.max_eq_right hle]; exact ihWith.1
        · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact ihWithout.1
      · intro P hP hsub haccIn
        by_cases htInP : t ∈ P
        · refine Nat.le_trans (ihWith.2 P hP ?_ ?_) (Nat.le_max_right _ _)
          · intro s hs
            rcases hsub s hs with hsm | hsa
            · rcases List.mem_cons.mp hsm with rfl | hsr
              · right; exact List.mem_cons_self
              · left; exact hsr
            · right; exact List.mem_cons_of_mem t hsa
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hsa
            · exact htInP
            · exact haccIn s hsa
        · refine Nat.le_trans (ihWithout.2 P hP ?_ haccIn) (Nat.le_max_left _ _)
          intro s hs
          rcases hsub s hs with hsm | hsa
          · rcases List.mem_cons.mp hsm with rfl | hsr
            · exact absurd hs htInP
            · left; exact hsr
          · right; exact hsa
    · simp only [hcompat, Bool.false_eq_true, ↓reduceIte]
      constructor
      · exact ihWithout.1
      · intro P hP hsub haccIn
        refine ihWithout.2 P hP (fun s hs => ?_) haccIn
        rcases hsub s hs with hsm | hsa
        · rcases List.mem_cons.mp hsm with rfl | hsr
          · by_cases htAcc : s ∈ acc
            · right; exact htAcc
            · exfalso
              have hnotall : acc.all (fun x => !sharesEdge s x) = false :=
                Bool.eq_false_iff.mpr hcompat
              rw [List.all_eq_false] at hnotall
              rcases hnotall with ⟨x, hxacc, hxsh⟩
              have hxsh' : sharesEdge s x = true := by
                cases h : sharesEdge s x
                · simp [h] at hxsh
                · rfl
              have hne : s ≠ x := fun heq => htAcc (heq ▸ hxacc)
              have hdisj := pairwise_mem_of_ne hP.2
                (fun a b hab => by rw [sharesEdge_symm]; exact hab) hs (haccIn x hxacc) hne
              rw [hxsh'] at hdisj; cases hdisj
          · left; exact hsr
        · right; exact hsa

theorem exists_max_packing (G : SGraph n) : ∃ P, G.IsTriPacking P ∧ P.length = G.nu := by
  have hspec := maxPackingAux_spec G G.triList [] (fun t ht => (mem_triList_iff G t).mp ht)
    ⟨(fun _ hc => by cases hc), List.Pairwise.nil⟩
  exact hspec.1

theorem packing_le_nu (G : SGraph n) (P : List (Tri n)) (hP : G.IsTriPacking P) :
    P.length ≤ G.nu := by
  have hspec := maxPackingAux_spec G G.triList [] (fun t ht => (mem_triList_iff G t).mp ht)
    ⟨(fun _ hc => by cases hc), List.Pairwise.nil⟩
  exact hspec.2 P hP (fun t ht => Or.inl ((mem_triList_iff G t).mpr (hP.1 t ht)))
    (fun _ hc => by cases hc)

/-- Minimum cardinality of a triangle transversal. -/
def minTransAux (tris : List (Tri n)) (remEdges : List (Edge n)) (chosen : List (Edge n)) : Nat :=
  match remEdges with
  | [] => if tris.all (fun t => hitsTri chosen t) then chosen.length else tris.length * 3 + 1
  | e :: rest =>
    min (minTransAux tris rest chosen) (minTransAux tris rest (e :: chosen))

def tau (G : SGraph n) : Nat := minTransAux G.triList G.edgeList []

/-- Helper: every edge of a triangle in `G` is an edge of `G`. -/
theorem triEdges_hasEdge (G : SGraph n) (t : Tri n) (ht : G.hasTri t = true)
    (e : Edge n) (he : e ∈ triEdges t) : G.hasEdge e = true := by
  unfold hasTri at ht
  simp only [Bool.and_eq_true] at ht
  unfold triEdges at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ht.1.1
  · exact ht.1.2
  · exact ht.2

/-- Deduplicate a list preserving membership and not increasing length. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => if a ∈ rest then dedupList rest else a :: dedupList rest

theorem mem_dedupList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a rest ih =>
    unfold dedupList
    by_cases ha : a ∈ rest
    · simp only [ha, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ ha) id⟩
    · simp only [ha, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    unfold dedupList
    by_cases ha : a ∈ rest
    · simp only [ha, ↓reduceIte]; exact ih
    · simp only [ha, ↓reduceIte, List.nodup_cons]
      exact ⟨fun h => ha ((mem_dedupList rest a).mp h), ih⟩

theorem length_dedupList_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    unfold dedupList
    by_cases ha : a ∈ rest
    · simp only [ha, ↓reduceIte, List.length_cons]; omega
    · simp only [ha, ↓reduceIte, List.length_cons]; omega

private theorem minTransAux_spec (G : SGraph n) (rem chosen : List (Edge n))
    (hrem : ∀ e ∈ rem, G.hasEdge e = true)
    (hch : ∀ e ∈ chosen, G.hasEdge e = true)
    (hchNd : chosen.Nodup)
    (hdisj : ∀ e ∈ rem, e ∉ chosen)
    (hremNd : rem.Nodup) :
    ((∃ Y, G.IsTriTransversal Y ∧ Y.length = minTransAux G.triList rem chosen) ∨
      minTransAux G.triList rem chosen = G.triList.length * 3 + 1) ∧
    (∀ Y, G.IsTriTransversal Y → Y.Nodup → (∀ e ∈ Y, e ∈ rem ∨ e ∈ chosen) →
      (∀ e ∈ chosen, e ∈ Y) → minTransAux G.triList rem chosen ≤ Y.length) := by
  induction rem generalizing chosen with
  | nil =>
    unfold minTransAux
    constructor
    · by_cases hall : G.triList.all (fun t => hitsTri chosen t) = true
      · simp only [hall, ↓reduceIte]
        left
        refine ⟨chosen, ⟨hch, fun t ht => ?_⟩, rfl⟩
        exact List.all_eq_true.mp hall t ((mem_triList_iff G t).mpr ht)
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        right; trivial
    · intro Y hY hYNd hsub hchIn
      have hall : G.triList.all (fun t => hitsTri chosen t) = true := by
        rw [List.all_eq_true]
        intro t ht
        have hhit := hY.2 t ((mem_triList_iff G t).mp ht)
        rw [hitsTri_iff] at hhit ⊢
        rcases hhit with ⟨e, he, heY⟩
        rcases hsub e heY with hc | hech
        · cases hc
        · exact ⟨e, he, hech⟩
      simp only [hall, ↓reduceIte]
      exact nodup_length_le_of_subset hchNd hchIn
  | cons e rest ih =>
    rw [List.nodup_cons] at hremNd
    have heG : G.hasEdge e = true := hrem e List.mem_cons_self
    have hrest : ∀ x ∈ rest, G.hasEdge x = true := fun x hx => hrem x (List.mem_cons_of_mem e hx)
    have hdisjRest : ∀ x ∈ rest, x ∉ chosen := fun x hx => hdisj x (List.mem_cons_of_mem e hx)
    have heNotCh : e ∉ chosen := hdisj e List.mem_cons_self
    have ihWithout := ih chosen hrest hch hchNd hdisjRest hremNd.2
    have ihWith := ih (e :: chosen) hrest
      (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ heG) (hch x))
      (List.nodup_cons.mpr ⟨heNotCh, hchNd⟩)
      (fun x hx hxmem => (List.mem_cons.mp hxmem).elim
        (fun h => hremNd.1 (h ▸ hx))
        (hdisjRest x hx))
      hremNd.2
    unfold minTransAux
    constructor
    · by_cases hle : minTransAux G.triList rest chosen ≤ minTransAux G.triList rest (e :: chosen)
      · rw [Nat.min_eq_left hle]; exact ihWithout.1
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact ihWith.1
    · intro Y hY hYNd hsub hchIn
      by_cases heY : e ∈ Y
      · refine Nat.le_trans (Nat.min_le_right _ _) (ihWith.2 Y hY hYNd ?_ ?_)
        · intro x hx
          rcases hsub x hx with hxm | hxc
          · rcases List.mem_cons.mp hxm with rfl | hxr
            · right; exact List.mem_cons_self
            · left; exact hxr
          · right; exact List.mem_cons_of_mem e hxc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxc
          · exact heY
          · exact hchIn x hxc
      · refine Nat.le_trans (Nat.min_le_left _ _) (ihWithout.2 Y hY hYNd ?_ hchIn)
        intro x hx
        rcases hsub x hx with hxm | hxc
        · rcases List.mem_cons.mp hxm with rfl | hxr
          · exact absurd hx heY
          · left; exact hxr
        · right; exact hxc

theorem tau_le_transversal (G : SGraph n) (Y : List (Edge n)) (hY : G.IsTriTransversal Y) :
    G.tau ≤ Y.length := by
  have hspec := minTransAux_spec G G.edgeList []
    (fun e he => (mem_edgeList_iff G e).mp he)
    (fun _ hc => by cases hc) List.nodup_nil (fun _ _ hc => by cases hc) G.edgeList_nodup
  let Y' := dedupList Y
  have hY' : G.IsTriTransversal Y' := by
    refine ⟨fun e he => hY.1 e ((mem_dedupList Y e).mp he), fun t ht => ?_⟩
    have hhit := hY.2 t ht
    rw [hitsTri_iff] at hhit ⊢
    rcases hhit with ⟨e, he, heY⟩
    exact ⟨e, he, (mem_dedupList Y e).mpr heY⟩
  have hle := hspec.2 Y' hY' (nodup_dedupList Y)
    (fun e he => Or.inl ((mem_edgeList_iff G e).mpr (hY'.1 e he)))
    (fun _ hc => by cases hc)
  exact Nat.le_trans hle (length_dedupList_le Y)

theorem exists_min_transversal (G : SGraph n) : ∃ Y, G.IsTriTransversal Y ∧ Y.length = G.tau := by
  have hspec := minTransAux_spec G G.edgeList []
    (fun e he => (mem_edgeList_iff G e).mp he)
    (fun _ hc => by cases hc) List.nodup_nil (fun _ _ hc => by cases hc) G.edgeList_nodup
  rcases hspec.1 with hex | hbig
  · exact hex
  · exfalso
    let Yall := G.triList.flatMap triEdges
    have hYall : G.IsTriTransversal Yall := by
      refine ⟨?_, ?_⟩
      · intro e he
        rw [List.mem_flatMap] at he
        rcases he with ⟨t, ht, het⟩
        exact triEdges_hasEdge G t ((mem_triList_iff G t).mp ht) e het
      · intro t ht
        rw [hitsTri_iff]
        refine ⟨⟨t.a, t.b, t.hab⟩, by simp [triEdges], ?_⟩
        rw [List.mem_flatMap]
        exact ⟨t, (mem_triList_iff G t).mpr ht, by simp [triEdges]⟩
    have hle := tau_le_transversal G Yall hYall
    have hlen : Yall.length = G.triList.length * 3 := by
      unfold Yall
      induction G.triList with
      | nil => simp
      | cons t rest ih =>
        simp [List.flatMap_cons, triEdges, ih]
        omega
    unfold tau at hle
    rw [hbig, hlen] at hle
    omega

-- =========================================================================
-- MASTER REDUCTION ENGINE & CORE THEOREMS
-- =========================================================================

/-- **Master Packing-Transversal Reduction Lemma**:
    If `T` is a nonempty edge-disjoint triangle packing in `G`, and `Y` is an edge list of `G`
    with `Y.length ≤ 2 * T.length` such that every triangle of `G` sharing an edge with any
    member of `T` is hit by `Y`, then:
      1. `(G.delEdges Y).nu + T.length ≤ G.nu`
      2. `G.tau ≤ Y.length + (G.delEdges Y).tau`
      3. `(G.delEdges Y).numEdges < G.numEdges`
      4. `(G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu`. -/
theorem general_packing_transversal_reduction (G : SGraph n)
    (T : List (Tri n)) (Y : List (Edge n))
    (hTne : T.length ≥ 1)
    (hT : G.IsTriPacking T)
    (hYG : ∀ e ∈ Y, G.hasEdge e = true)
    (hYlen : Y.length ≤ 2 * T.length)
    (hBlock : ∀ t : Tri n, G.hasTri t = true →
      (∃ s ∈ T, sharesEdge t s = true) → hitsTri Y t = true) :
    (G.delEdges Y).nu + T.length ≤ G.nu ∧
    G.tau ≤ Y.length + (G.delEdges Y).tau ∧
    (G.delEdges Y).numEdges < G.numEdges ∧
    ((G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu) := by
  let G' := G.delEdges Y
  have hnu : G'.nu + T.length ≤ G.nu := by
    rcases exists_max_packing G' with ⟨P', hP', hP'len⟩
    have hcomb : G.IsTriPacking (P' ++ T) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [List.mem_append] at ht
        rcases ht with ht1 | ht2
        · exact ((delEdges_hasTri_iff G Y t).mp (hP'.1 t ht1)).1
        · exact hT.1 t ht2
      · rw [List.pairwise_append]
        refine ⟨hP'.2, hT.2, ?_⟩
        intro t1 ht1 t2 ht2
        have h1 := (delEdges_hasTri_iff G Y t1).mp (hP'.1 t1 ht1)
        cases hsh : sharesEdge t1 t2
        · rfl
        · have hhit := hBlock t1 h1.1 ⟨t2, ht2, hsh⟩
          rw [h1.2] at hhit; cases hhit
    have hle := packing_le_nu G (P' ++ T) hcomb
    rw [List.length_append, hP'len] at hle
    exact hle
  have htau : G.tau ≤ Y.length + G'.tau := by
    rcases exists_min_transversal G' with ⟨Y', hY', hY'len⟩
    have hcombY : G.IsTriTransversal (Y ++ Y') := by
      refine ⟨?_, ?_⟩
      · intro e he
        rw [List.mem_append] at he
        rcases he with he1 | he2
        · exact hYG e he1
        · exact ((delEdges_hasEdge_iff G Y e).mp (hY'.1 e he2)).1
      · intro t ht
        rw [hitsTri_append]
        cases hh : hitsTri Y t
        · simp only [Bool.false_or]
          have ht' : G'.hasTri t = true := (delEdges_hasTri_iff G Y t).mpr ⟨ht, hh⟩
          exact hY'.2 t ht'
        · simp
    have hle := tau_le_transversal G (Y ++ Y') hcombY
    rw [List.length_append, hY'len] at hle
    exact hle
  have hlt : G'.numEdges < G.numEdges := by
    cases hTlist : T with
    | nil => rw [hTlist] at hTne; cases hTne
    | cons t0 rest =>
      have ht0G : G.hasTri t0 = true := hT.1 t0 (by rw [hTlist]; exact List.mem_cons_self)
      have hhit0 : hitsTri Y t0 = true :=
        hBlock t0 ht0G ⟨t0, by rw [hTlist]; exact List.mem_cons_self, sharesEdge_self t0⟩
      rw [hitsTri_iff] at hhit0
      rcases hhit0 with ⟨e0, he0tri, he0Y⟩
      exact delEdges_numEdges_lt G Y e0 (triEdges_hasEdge G t0 ht0G e0 he0tri) he0Y
  refine ⟨hnu, htau, hlt, ?_⟩
  intro hind
  change G'.tau ≤ 2 * G'.nu at hind
  omega

/-- **Triangle-Free Edge Removal Lemma**:
    If edge `e` of `G` lies in no triangle of `G`, then deleting `e` preserves `nu` and `tau`
    while strictly decreasing `numEdges`. -/
theorem triangle_free_edge_removal (G : SGraph n) (e : Edge n)
    (heG : G.hasEdge e = true)
    (hnoTri : ∀ t : Tri n, G.hasTri t = true → e ∉ triEdges t) :
    (G.delEdges [e]).nu = G.nu ∧
    (G.delEdges [e]).tau = G.tau ∧
    (G.delEdges [e]).numEdges < G.numEdges := by
  let G' := G.delEdges [e]
  have hsameTri : ∀ t : Tri n, G'.hasTri t = G.hasTri t := by
    intro t
    cases ht : G.hasTri t
    · cases ht' : G'.hasTri t
      · rfl
      · have h := ((delEdges_hasTri_iff G [e] t).mp ht').1
        rw [h] at ht; cases ht
    · rw [delEdges_hasTri_iff]
      refine ⟨ht, ?_⟩
      cases hh : hitsTri [e] t
      · rfl
      · rw [hitsTri_iff] at hh
        rcases hh with ⟨e', he't, he'in⟩
        rw [List.mem_singleton] at he'in
        subst he'in
        exact absurd he't (hnoTri t ht)
  have hnu : G'.nu = G.nu := by
    apply Nat.le_antisymm
    · rcases exists_max_packing G' with ⟨P, hP, hlen⟩
      rw [← hlen]
      exact packing_le_nu G P ⟨fun t ht => by rw [← hsameTri]; exact hP.1 t ht, hP.2⟩
    · rcases exists_max_packing G with ⟨P, hP, hlen⟩
      rw [← hlen]
      exact packing_le_nu G' P ⟨fun t ht => by rw [hsameTri]; exact hP.1 t ht, hP.2⟩
  have htau : G'.tau = G.tau := by
    apply Nat.le_antisymm
    · rcases exists_min_transversal G with ⟨Y, hY, hlen⟩
      let Y' := Y.filter (fun x => x != e)
      have hY' : G'.IsTriTransversal Y' := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [List.mem_filter] at hx
          rw [delEdges_hasEdge_iff]
          refine ⟨hY.1 x hx.1, ?_⟩
          intro hmem
          rw [List.mem_singleton] at hmem
          subst hmem
          simp at hx
        · intro t ht'
          have ht : G.hasTri t = true := by rw [← hsameTri]; exact ht'
          have hhit := hY.2 t ht
          rw [hitsTri_iff] at hhit ⊢
          rcases hhit with ⟨x, hxt, hxY⟩
          have hne : x ≠ e := fun heq => hnoTri t ht (heq ▸ hxt)
          refine ⟨x, hxt, ?_⟩
          rw [List.mem_filter]
          exact ⟨hxY, by simp [hne]⟩
      have hle := tau_le_transversal G' Y' hY'
      have hflen : Y'.length ≤ Y.length := List.length_filter_le _ _
      omega
    · rcases exists_min_transversal G' with ⟨Y', hY', hlen⟩
      rw [← hlen]
      exact tau_le_transversal G Y'
        ⟨fun x hx => ((delEdges_hasEdge_iff G [e] x).mp (hY'.1 x hx)).1,
         fun t ht => hY'.2 t (by rw [hsameTri]; exact ht)⟩
  exact ⟨hnu, htau, delEdges_numEdges_lt G [e] e heG List.mem_cons_self⟩

/-- Canonical sorted triangle constructor from three pairwise distinct vertices. -/
def mkTri {n : Nat} (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Tri n :=
  if h1 : x.val < y.val then
    if h2 : y.val < z.val then ⟨x, y, z, h1, h2⟩
    else if h3 : x.val < z.val then
      ⟨x, z, y, h3, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hyz (Fin.ext h.symm))⟩
    else
      ⟨z, x, y, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3) (fun h => hxz (Fin.ext h.symm)), h1⟩
  else
    have hyx : y.val < x.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun h => hxy (Fin.ext h.symm))
    if h2 : x.val < z.val then ⟨y, x, z, hyx, h2⟩
    else if h3 : y.val < z.val then
      ⟨y, z, x, h3, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hxz (Fin.ext h.symm))⟩
    else
      ⟨z, y, x, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3) (fun h => hyz (Fin.ext h.symm)), hyx⟩

theorem mkTri_hasTri (G : SGraph n) (x y z : Fin n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e1 : G.adj x y = true) (e2 : G.adj x z = true) (e3 : G.adj y z = true) :
    G.hasTri (mkTri x y z hxy hxz hyz) = true := by
  unfold mkTri hasTri
  split
  · split
    · simp [e1, e2, e3]
    · split
      · simp [e1, e2, G.symm y z ▸ e3]
      · simp [G.symm x z ▸ e2, G.symm y z ▸ e3, e1]
  · split
    · simp [G.symm x y ▸ e1, e3, e2]
    · split
      · simp [e3, G.symm x y ▸ e1, G.symm x z ▸ e2]
      · simp [G.symm y z ▸ e3, G.symm x z ▸ e2, G.symm x y ▸ e1]

theorem mem_triEdges_mkTri {n : Nat} (x y z : Fin n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : Edge n) :
    e ∈ triEdges (mkTri x y z hxy hxz hyz) ↔
      e = mkEdge x y hxy ∨ e = mkEdge x z hxz ∨ e = mkEdge y z hyz := by
  unfold mkTri triEdges
  have heq : ∀ a b (hab : a ≠ b), (e = mkEdge a b hab) ↔ (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a) :=
    fun a b hab => by rw [eq_comm]; exact mkEdge_mem_iff a b hab e
  rw [heq x y hxy, heq x z hxz, heq y z hyz]
  split <;> rename_i h1
  · split <;> rename_i h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp
      · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩))
        · left; cases e; simp_all
        · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
        · right; left; cases e; simp_all
        · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
        · right; right; cases e; simp_all
        · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
    · split <;> rename_i h3
      · have hzy : z.val < y.val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hyz (Fin.ext h.symm))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩))
          · right; left; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · left; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · right; right; cases e; simp_all
      · have hzx : z.val < x.val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3) (fun h => hxz (Fin.ext h.symm))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩))
          · right; right; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · left; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · right; left; cases e; simp_all
  · have hyx : y.val < x.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun h => hxy (Fin.ext h.symm))
    split <;> rename_i h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp
      · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩))
        · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
        · left; cases e; simp_all
        · right; right; cases e; simp_all
        · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
        · right; left; cases e; simp_all
        · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
    · split <;> rename_i h3
      · have hzx : z.val < x.val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hxz (Fin.ext h.symm))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩))
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · right; left; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · right; right; cases e; simp_all
          · left; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
      · have hzy : z.val < y.val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3) (fun h => hyz (Fin.ext h.symm))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩))
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · right; right; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · right; left; cases e; simp_all
          · exfalso; have := e.hlt; rw [h1', h2'] at this; omega
          · left; cases e; simp_all

/-- **Matching-Subtracted Star Reducibility Lemma (Theorem 1)**:
    Let `v` be a vertex of `G`, `M` a nonempty list of pairwise vertex-disjoint edges
    inside the link `G[N(v)]`, and `C ⊆ N(v)` a vertex list with `C.length ≤ M.length`
    such that every edge `uw` of `G[N(v)]` not in `M` with at least one endpoint in `V(M)`
    meets `C` (`u ∈ C ∨ w ∈ C`).
    Then deleting `Y := M ++ { {v, x} : x ∈ C }` strictly decreases `numEdges` and reduces
    Tuza's inequality `tau G ≤ 2 * nu G` to `(G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu`. -/
theorem star_reducibility_lemma (G : SGraph n) (v : Fin n)
    (M : List (Edge n)) (C : List (Fin n))
    (hMne : M.length ≥ 1)
    (hM_edges : ∀ e ∈ M, G.hasEdge e = true ∧ G.adj v e.u = true ∧ G.adj v e.v = true)
    (hM_disj : M.Pairwise (fun e1 e2 => e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v))
    (hC_nb : ∀ x ∈ C, G.adj v x = true)
    (hClen : C.length ≤ M.length)
    (hCover : ∀ e : Edge n, G.hasEdge e = true → G.adj v e.u = true → G.adj v e.v = true →
      e ∉ M →
      (∃ m ∈ M, e.u = m.u ∨ e.u = m.v ∨ e.v = m.u ∨ e.v = m.v) →
      e.u ∈ C ∨ e.v ∈ C) :
    ∃ Y : List (Edge n),
      (G.delEdges Y).numEdges < G.numEdges ∧
      ((G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu) := by
  let spokeOf : (x : Fin n) → G.adj v x = true → Edge n := fun x hx =>
    mkEdge v x (fun heq => by subst heq; rw [G.loopless] at hx; cases hx)
  let Yspokes : List (Edge n) := C.attach.map (fun ⟨x, hx⟩ => spokeOf x (hC_nb x hx))
  let Y : List (Edge n) := M ++ Yspokes
  let triOf : (e : Edge n) → e ∈ M → Tri n := fun e he =>
    have hme := hM_edges e he
    have hvu : v ≠ e.u := fun h => by subst h; rw [G.loopless] at hme; cases hme.2.1
    have hvv : v ≠ e.v := fun h => by subst h; rw [G.loopless] at hme; cases hme.2.2
    have huv : e.u ≠ e.v := fun h => Nat.ne_of_lt e.hlt (congrArg Fin.val h)
    mkTri v e.u e.v hvu hvv huv
  let T : List (Tri n) := M.attach.map (fun ⟨e, he⟩ => triOf e he)
  have hTlen : T.length = M.length := by simp [T]
  have hYlen : Y.length ≤ 2 * T.length := by
    simp only [Y, Yspokes, List.length_append, List.length_map, List.length_attach, hTlen]
    omega
  have hTpack : G.IsTriPacking T := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨⟨e, he⟩, _, rfl⟩
      have hme := hM_edges e he
      exact mkTri_hasTri G v e.u e.v _ _ _ hme.2.1 hme.2.2 hme.1
    · unfold T
      rw [List.pairwise_map]
      have hpa : M.attach.Pairwise (fun a b =>
          a.1.u ≠ b.1.u ∧ a.1.u ≠ b.1.v ∧ a.1.v ≠ b.1.u ∧ a.1.v ≠ b.1.v) := by
        have h2 : (M.attach.map Subtype.val).Pairwise
            (fun e1 e2 => e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v) := by
          simp [hM_disj]
        exact List.pairwise_map.mp h2
      refine hpa.imp ?_
      intro ⟨e1, he1⟩ ⟨e2, he2⟩ hdisj
      rw [Bool.eq_false_iff]
      intro hsh
      rw [sharesEdge_iff] at hsh
      rcases hsh with ⟨ed, hed1, hed2⟩
      rw [mem_triEdges_mkTri] at hed1 hed2
      have hv_ne1u : v ≠ e1.u := fun h => by
        have hm := (hM_edges e1 he1).2.1; subst h; rw [G.loopless] at hm; cases hm
      have hv_ne1v : v ≠ e1.v := fun h => by
        have hm := (hM_edges e1 he1).2.2; subst h; rw [G.loopless] at hm; cases hm
      have hv_ne2u : v ≠ e2.u := fun h => by
        have hm := (hM_edges e2 he2).2.1; subst h; rw [G.loopless] at hm; cases hm
      have hv_ne2v : v ≠ e2.v := fun h => by
        have hm := (hM_edges e2 he2).2.2; subst h; rw [G.loopless] at hm; cases hm
      have hmk_eq : ∀ (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d),
          mkEdge a b hab = mkEdge c d hcd → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        intro a b c d hab hcd heq
        have h1 := (mkEdge_mem_iff a b hab (mkEdge c d hcd)).mp heq
        have h2 := (mkEdge_mem_iff c d hcd (mkEdge c d hcd)).mp rfl
        rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
        · left; exact ⟨hu1.symm.trans hu2, hv1.symm.trans hv2⟩
        · right; exact ⟨hu1.symm.trans hu2, hv1.symm.trans hv2⟩
        · right; exact ⟨hv1.symm.trans hv2, hu1.symm.trans hu2⟩
        · left; exact ⟨hv1.symm.trans hv2, hu1.symm.trans hu2⟩
      rcases hed1 with h1 | h1 | h1 <;> rcases hed2 with h2 | h2 | h2
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hdisj.1 hb
        · exact hv_ne2u ha
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hdisj.2.1 hb
        · exact hv_ne2v ha
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact hv_ne2u ha
        · exact hv_ne2v ha
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hdisj.2.2.1 hb
        · exact hv_ne2u ha
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hdisj.2.2.2 hb
        · exact hv_ne2v ha
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact hv_ne2u ha
        · exact hv_ne2v ha
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact hv_ne1u ha.symm
        · exact hv_ne1v hb.symm
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact hv_ne1u ha.symm
        · exact hv_ne1v hb.symm
      · rcases hmk_eq _ _ _ _ _ _ (h1.symm.trans h2) with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact hdisj.1 ha
        · exact hdisj.2.1 ha
  have hYG : ∀ e ∈ Y, G.hasEdge e = true := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he1 | he2
    · exact (hM_edges e he1).1
    · rw [List.mem_map] at he2
      rcases he2 with ⟨⟨x, hx⟩, _, rfl⟩
      simp only [spokeOf, hasEdge_mkEdge]
      exact hC_nb x hx
  have hBlock : ∀ t : Tri n, G.hasTri t = true →
      (∃ s ∈ T, sharesEdge t s = true) → hitsTri Y t = true := by
    intro t ht ⟨s, hsT, hsh⟩
    rw [List.mem_map] at hsT
    rcases hsT with ⟨⟨m, hmM⟩, _, rfl⟩
    rw [sharesEdge_iff] at hsh
    rcases hsh with ⟨ed, hedT, hedS⟩
    rw [mem_triEdges_mkTri] at hedS
    have hm_is_mk : mkEdge m.u m.v (fun h => Nat.ne_of_lt m.hlt (congrArg Fin.val h)) = m := by
      rw [mkEdge_mem_iff]; left; exact ⟨rfl, rfl⟩
    have hSpokeCase : ∀ (w : Fin n) (hwm : w = m.u ∨ w = m.v) (hvw : G.adj v w = true)
        (hmk_in : mkEdge v w (fun h => by subst h; rw [G.loopless] at hvw; cases hvw) ∈ triEdges t),
        hitsTri Y t = true := by
      intro w hwm hvw hmk_in
      have hthird : ∃ (z : Fin n) (hzv : v ≠ z) (hzw : w ≠ z),
          G.adj v z = true ∧ G.adj w z = true ∧
          mkEdge v z hzv ∈ triEdges t ∧
          mkEdge w z hzw ∈ triEdges t := by
        unfold hasTri at ht; simp only [Bool.and_eq_true] at ht
        unfold triEdges at hmk_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmk_in
        have hab_ne : t.a ≠ t.b := fun h => Nat.ne_of_lt t.hab (congrArg Fin.val h)
        have hac_ne : t.a ≠ t.c := fun h => Nat.ne_of_lt (Nat.lt_trans t.hab t.hbc) (congrArg Fin.val h)
        have hbc_ne : t.b ≠ t.c := fun h => Nat.ne_of_lt t.hbc (congrArg Fin.val h)
        have h1 : ⟨t.a, t.b, t.hab⟩ = mkEdge t.a t.b hab_ne := by
          symm; rw [mkEdge_mem_iff]; left; exact ⟨rfl, rfl⟩
        have h2 : ⟨t.a, t.c, Nat.lt_trans t.hab t.hbc⟩ = mkEdge t.a t.c hac_ne := by
          symm; rw [mkEdge_mem_iff]; left; exact ⟨rfl, rfl⟩
        have h3 : ⟨t.b, t.c, t.hbc⟩ = mkEdge t.b t.c hbc_ne := by
          symm; rw [mkEdge_mem_iff]; left; exact ⟨rfl, rfl⟩
        rcases hmk_in with heq | heq | heq
        · rw [mkEdge_mem_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨t.c, hac_ne, hbc_ne, ht.1.2, ht.2, ?_, ?_⟩
            · unfold triEdges; rw [← h2]; simp
            · unfold triEdges; rw [← h3]; simp
          · refine ⟨t.c, hbc_ne, hac_ne, ht.2, ht.1.2, ?_, ?_⟩
            · unfold triEdges; rw [← h3]; simp
            · unfold triEdges; rw [← h2]; simp
        · rw [mkEdge_mem_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨t.b, hab_ne, hbc_ne.symm, ht.1.1, G.symm t.b t.c ▸ ht.2, ?_, ?_⟩
            · unfold triEdges; rw [← h1]; simp
            · unfold triEdges; rw [mkEdge_symm, ← h3]; simp
          · refine ⟨t.b, hbc_ne.symm, hab_ne, G.symm t.b t.c ▸ ht.2, ht.1.1, ?_, ?_⟩
            · unfold triEdges; rw [mkEdge_symm, ← h3]; simp
            · unfold triEdges; rw [← h1]; simp
        · rw [mkEdge_mem_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨t.a, hab_ne.symm, hac_ne.symm, G.symm t.a t.b ▸ ht.1.1, G.symm t.a t.c ▸ ht.1.2, ?_, ?_⟩
            · unfold triEdges; rw [mkEdge_symm, ← h1]; simp
            · unfold triEdges; rw [mkEdge_symm, ← h2]; simp
          · refine ⟨t.a, hac_ne.symm, hab_ne.symm, G.symm t.a t.c ▸ ht.1.2, G.symm t.a t.b ▸ ht.1.1, ?_, ?_⟩
            · unfold triEdges; rw [mkEdge_symm, ← h2]; simp
            · unfold triEdges; rw [mkEdge_symm, ← h1]; simp
      rcases hthird with ⟨z, hzv, hzw, hvz, hwz, h_vz_tri, h_wz_tri⟩
      let ewz := mkEdge w z hzw
      by_cases hmemM : ewz ∈ M
      · rw [hitsTri_iff]
        exact ⟨ewz, h_wz_tri, List.mem_append_left _ hmemM⟩
      · have hewzG : G.hasEdge ewz = true := by rw [hasEdge_mkEdge]; exact hwz
        have hewz_endpoints : (ewz.u = w ∧ ewz.v = z) ∨ (ewz.u = z ∧ ewz.v = w) :=
          (mkEdge_mem_iff w z hzw ewz).mp rfl
        have hnb_u : G.adj v ewz.u = true := by
          rcases hewz_endpoints with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
        have hnb_v : G.adj v ewz.v = true := by
          rcases hewz_endpoints with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
        have hinc : ∃ m' ∈ M, ewz.u = m'.u ∨ ewz.u = m'.v ∨ ewz.v = m'.u ∨ ewz.v = m'.v := by
          refine ⟨m, hmM, ?_⟩
          rcases hewz_endpoints with ⟨hu, _⟩ | ⟨_, hv⟩
          · rcases hwm with rfl | rfl
            · left; exact hu
            · right; left; exact hu
          · rcases hwm with rfl | rfl
            · right; right; left; exact hv
            · right; right; right; exact hv
        have hcov := hCover ewz hewzG hnb_u hnb_v hmemM hinc
        have hw_or_z : w ∈ C ∨ z ∈ C := by
          rcases hewz_endpoints with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rcases hcov with hc | hc
            · left; rwa [← hu]
            · right; rwa [← hv]
          · rcases hcov with hc | hc
            · right; rwa [← hu]
            · left; rwa [← hv]
        rw [hitsTri_iff]
        rcases hw_or_z with hwC | hzC
        · refine ⟨spokeOf w hvw, hmk_in, List.mem_append_right _ ?_⟩
          rw [List.mem_map]
          exact ⟨⟨w, hwC⟩, List.mem_attach _ _, rfl⟩
        · refine ⟨spokeOf z hvz, h_vz_tri, List.mem_append_right _ ?_⟩
          rw [List.mem_map]
          exact ⟨⟨z, hzC⟩, List.mem_attach _ _, rfl⟩
    rcases hedS with h1 | h2 | h3
    · rw [h1] at hedT
      exact hSpokeCase m.u (Or.inl rfl) (hM_edges m hmM).2.1 hedT
    · rw [h2] at hedT
      exact hSpokeCase m.v (Or.inr rfl) (hM_edges m hmM).2.2 hedT
    · rw [h3, hm_is_mk] at hedT
      exact (hitsTri_iff Y t).mpr ⟨m, hedT, List.mem_append_left _ hmM⟩
  have hres := general_packing_transversal_reduction G T Y (by omega) hTpack hYG hYlen hBlock
  exact ⟨Y, hres.2.2.1, hres.2.2.2⟩

/-- **Two-Vertex Rim-Covered Cluster Reducibility Lemma (Theorem 2)**:
    Let `v, w` be two vertices of `G`. Suppose `T` is a nonempty triangle packing in `G`,
    and `Y` is a list of edges of `G` with `Y.length ≤ 2 * T.length` such that:
      (a) every rim edge (not incident to `v` or `w`) of every triangle `s ∈ T` belongs to `Y`;
      (b) every triangle `t` of `G` sharing a spoke edge (incident to `v` or `w`) with some
          `s ∈ T` is hit by `Y`.
    Then deleting `Y` strictly decreases `numEdges` and reduces Tuza's inequality on `G`
    to `G.delEdges Y`. -/
theorem two_vertex_cluster_reducibility (G : SGraph n) (v w : Fin n)
    (T : List (Tri n)) (Y : List (Edge n))
    (hTne : T.length ≥ 1)
    (hT : G.IsTriPacking T)
    (hYG : ∀ e ∈ Y, G.hasEdge e = true)
    (hYlen : Y.length ≤ 2 * T.length)
    (hRim : ∀ s ∈ T, ∀ e ∈ triEdges s,
      (e.u ≠ v ∧ e.v ≠ v ∧ e.u ≠ w ∧ e.v ≠ w) → e ∈ Y)
    (hSpoke : ∀ t : Tri n, G.hasTri t = true →
      (∃ s ∈ T, ∃ e ∈ triEdges s, e ∈ triEdges t ∧
        (e.u = v ∨ e.v = v ∨ e.u = w ∨ e.v = w)) →
      hitsTri Y t = true) :
    (G.delEdges Y).numEdges < G.numEdges ∧
    ((G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu) := by
  have hBlock : ∀ t : Tri n, G.hasTri t = true →
      (∃ s ∈ T, sharesEdge t s = true) → hitsTri Y t = true := by
    intro t ht ⟨s, hsT, hsh⟩
    rw [sharesEdge_iff] at hsh
    rcases hsh with ⟨e, het, hes⟩
    by_cases hsp : e.u = v ∨ e.v = v ∨ e.u = w ∨ e.v = w
    · exact hSpoke t ht ⟨s, hsT, e, hes, het, hsp⟩
    · have hrim : e.u ≠ v ∧ e.v ≠ v ∧ e.u ≠ w ∧ e.v ≠ w := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hsp (Or.inl h)
        · intro h; exact hsp (Or.inr (Or.inl h))
        · intro h; exact hsp (Or.inr (Or.inr (Or.inl h)))
        · intro h; exact hsp (Or.inr (Or.inr (Or.inr h)))
      exact (hitsTri_iff Y t).mpr ⟨e, het, hRim s hsT e hes hrim⟩
  have hres := general_packing_transversal_reduction G T Y hTne hT hYG hYlen hBlock
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- A graph `G` is K4-free. -/
def IsK4Free (G : SGraph n) : Prop :=
  ∀ a b c d : Fin n,
    G.adj a b = true → G.adj a c = true → G.adj a d = true →
    G.adj b c = true → G.adj b d = true → G.adj c d = true → False

/-- A graph `G` is triangle-free. -/
def IsTriangleFree (G : SGraph n) : Prop :=
  ∀ a b c : Fin n, G.adj a b = true → G.adj a c = true → G.adj b c = true → False

/-- Degree of a vertex in `G`. -/
def deg (G : SGraph n) (v : Fin n) : Nat :=
  ((allFin n).filter (fun u => G.adj v u)).length

theorem delEdges_IsK4Free (G : SGraph n) (Y : List (Edge n)) (h : G.IsK4Free) :
    (G.delEdges Y).IsK4Free := by
  intro a b c d h1 h2 h3 h4 h5 h6
  exact h a b c d
    (delEdges_adj_imp G Y _ _ h1) (delEdges_adj_imp G Y _ _ h2)
    (delEdges_adj_imp G Y _ _ h3) (delEdges_adj_imp G Y _ _ h4)
    (delEdges_adj_imp G Y _ _ h5) (delEdges_adj_imp G Y _ _ h6)

end SGraph
end TuzaK4Free
