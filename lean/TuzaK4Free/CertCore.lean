/-
  TuzaK4Free/CertCore.lean
  Zero-bitwise kernel-fast certificate checkers (pure List Nat + Bool, ZERO native_decide).
-/
namespace TuzaK4Free.LinkCerts

def hasE (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

def degE (edges : List (Nat × Nat)) (u : Nat) : Nat :=
  edges.foldl (fun acc e => if e.1 == u || e.2 == u then acc + 1 else acc) 0

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Verify `S` is a nonempty independent set in `edges` (on `0..n-1`) with `|N(S)| ≤ |S|`. -/
def checkHallFail (n : Nat) (edges : List (Nat × Nat)) (S : List Nat) : Bool :=
  if S.isEmpty then false
  else if !(S.all (· < n)) || !allDistinct S then false
  else
    let indep := edges.all fun e => !(S.contains e.1 && S.contains e.2)
    if !indep then false
    else
      let nbCnt := (List.range n).foldl (fun acc w =>
        if edges.any (fun e => (e.1 == w && S.contains e.2) || (e.2 == w && S.contains e.1))
        then acc + 1 else acc) 0
      nbCnt ≤ S.length

def matchingDisjoint : List (Nat × Nat) → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun f => e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2) &&
    matchingDisjoint rest

/-- Verify `(M, C)` is a valid star-reducibility witness for `edges` on `0..n-1`. -/
def checkStarRed (n : Nat) (edges : List (Nat × Nat)) (M : List (Nat × Nat)) (C : List Nat) : Bool :=
  if M.isEmpty then false
  else if C.length > M.length then false
  else if !(C.all (· < n)) then false
  else if !(M.all fun e => e.1 < e.2 && e.2 < n && hasE edges e.1 e.2) then false
  else if !matchingDisjoint M then false
  else
    let inM (u v : Nat) : Bool := M.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)
    let inVM (x : Nat) : Bool := M.any fun e => e.1 == x || e.2 == x
    edges.all fun e =>
      if inM e.1 e.2 then true
      else if inVM e.1 || inVM e.2 then C.contains e.1 || C.contains e.2
      else true

def B9BaseEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,7),(0,8),(1,3),(1,4),(2,3),(2,4),(5,7),(5,8),(6,7),(6,8)]

def B9Edges (idx : Nat) : List (Nat × Nat) :=
  match idx with
  | 0 => B9BaseEdges ++ [(3,5),(3,6),(4,5),(4,6)]
  | 1 => B9BaseEdges ++ [(3,5),(3,6),(4,5)]
  | 2 => B9BaseEdges ++ [(3,5),(4,6)]
  | _ => B9BaseEdges ++ [(3,5),(3,6)]

/-- Verify `perm` is a graph isomorphism from `edges1` to `edges2` on `0..n-1`. -/
def checkIso (n : Nat) (edges1 edges2 : List (Nat × Nat)) (perm : List Nat) : Bool :=
  if perm.length != n then false
  else if !(perm.all (· < n)) || !allDistinct perm then false
  else
    edges1.length == edges2.length &&
    edges1.all fun e => hasE edges2 (perm.getD e.1 0) (perm.getD e.2 0)

inductive Cert78 where
  | hall (S : List Nat)
  | star (M : List (Nat × Nat)) (C : List Nat)
deriving Repr

inductive Cert9 where
  | hall (S : List Nat)
  | star (M : List (Nat × Nat)) (C : List Nat)
  | isoB9 (bIdx : Nat) (perm : List Nat)
deriving Repr

def checkCert78 (n : Nat) (edges : List (Nat × Nat)) (c : Cert78) : Bool :=
  match c with
  | .hall S => checkHallFail n edges S
  | .star M C => checkStarRed n edges M C

def checkCert9 (edges : List (Nat × Nat)) (c : Cert9) : Bool :=
  match c with
  | .hall S => checkHallFail 9 edges S
  | .star M C => checkStarRed 9 edges M C
  | .isoB9 bIdx perm => bIdx < 4 && checkIso 9 edges (B9Edges bIdx) perm

/-- Canonical 13 triangle-free nonempty edge lists on Fin 5. -/
def canon5Edges : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(0,2)],
  [(0,1),(0,2),(0,3)],
  [(0,1),(0,2),(0,3),(0,4)],
  [(0,3),(1,2)],
  [(0,1),(0,3),(1,2)],
  [(0,3),(0,4),(1,2)],
  [(0,1),(0,3),(0,4),(1,2)],
  [(0,2),(0,3),(1,2),(1,3)],
  [(0,2),(0,4),(1,2),(1,3)],
  [(0,2),(0,3),(0,4),(1,2),(1,3)],
  [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
  [(0,3),(0,4),(1,2),(1,4),(2,3)]
]

def nonEmptySubsetsOf (xs : List Nat) : List (List Nat) :=
  match xs with
  | [] => [[]]
  | a :: rest =>
    let s := nonEmptySubsetsOf rest
    s ++ s.map (a :: ·)

def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLe as bs else a < b

def isIndepIn (edges : List (Nat × Nat)) (S : List Nat) : Bool :=
  edges.all fun e => !(S.contains e.1 && S.contains e.2)

def d9Edges (kIdx : Nat) (nb0 nb1 nb2 nb3 : List Nat) : List (Nat × Nat) :=
  let kE := canon5Edges.getD kIdx []
  let iE := [(5, nb0), (6, nb1), (7, nb2), (8, nb3)].flatMap fun p =>
    p.2.map fun u => (u, p.1)
  kE ++ iE

def d9ValidNbs (kIdx : Nat) : List (List Nat) :=
  let kE := canon5Edges.getD kIdx []
  (nonEmptySubsetsOf [0,1,2,3,4]).filter fun nb =>
    nb.length ≥ 2 && nb.length ≤ 4 && isIndepIn kE nb

def genD9CfgsFor (kIdx : Nat) : List (List Nat × List Nat × List Nat × List Nat) :=
  let kE := canon5Edges.getD kIdx []
  let nbs := d9ValidNbs kIdx
  nbs.flatMap fun nb0 =>
    (nbs.filter (lexLe nb0)).flatMap fun nb1 =>
      (nbs.filter (lexLe nb1)).flatMap fun nb2 =>
        (nbs.filter (lexLe nb2)).filterMap fun nb3 =>
          if ![0,1,2,3,4].all (fun u => nb0.contains u || nb1.contains u || nb2.contains u || nb3.contains u)
          then none
          else if [0,1,2,3,4].all (fun u =>
            let d := degE kE u + (if nb0.contains u then 1 else 0) + (if nb1.contains u then 1 else 0) +
              (if nb2.contains u then 1 else 0) + (if nb3.contains u then 1 else 0)
            d ≥ 2 && d ≤ 4)
          then some (nb0, nb1, nb2, nb3) else none

def checkAllD9 (kIdx : Nat) : List (List Nat × List Nat × List Nat × List Nat) → List Cert9 → Bool
  | [], [] => true
  | (a, b, c, d) :: rs, ct :: cts =>
      checkCert9 (d9Edges kIdx a b c d) ct && checkAllD9 kIdx rs cts
  | _, _ => false

end TuzaK4Free.LinkCerts
