import TuzaK4Free.CertCore
set_option maxRecDepth 4096
set_option maxRecDepth 4096
namespace TuzaK4Free.LinkCerts

-- d=7 (Delta=3, v0=0, I={1,2,3}, R={4,5,6})
def r3AllEdges : List (List (Nat × Nat)) := [
  [(4,5)], [(4,6)], [(5,6)], [(4,5),(4,6)], [(4,5),(5,6)], [(4,6),(5,6)]
]
def d7Edges (rE : List (Nat × Nat)) (nb1 nb2 nb3 : List Nat) : List (Nat × Nat) :=
  let iE := [(1, nb1), (2, nb2), (3, nb3)].flatMap fun p => p.2.map fun b => (p.1, 4 + b)
  [(0,1),(0,2),(0,3)] ++ rE ++ iE
def d7ValidNbs (rE : List (Nat × Nat)) : List (List Nat) :=
  (nonEmptySubsetsOf [0,1,2]).filter fun nb =>
    nb.length ≥ 1 && nb.length ≤ 2 && isIndepIn rE (nb.map (4 + ·))
def genD7Cfgs : List (List (Nat × Nat) × List Nat × List Nat × List Nat) :=
  r3AllEdges.flatMap fun rE =>
    let nbs := d7ValidNbs rE
    nbs.flatMap fun nb1 =>
      (nbs.filter (lexLe nb1)).flatMap fun nb2 =>
        (nbs.filter (lexLe nb2)).filterMap fun nb3 =>
          let es := d7Edges rE nb1 nb2 nb3
          if [0,1,2,3,4,5,6].all (fun u => let d := degE es u; d ≥ 2 && d ≤ 3)
          then some (rE, nb1, nb2, nb3) else none
def checkAllD7 : List (List (Nat × Nat) × List Nat × List Nat × List Nat) → List Cert78 → Bool
  | [], [] => true
  | (rE, a, b, c) :: rs, ct :: cts => checkCert78 7 (d7Edges rE a b c) ct && checkAllD7 rs cts
  | _, _ => false
def certsD7 : List Cert78 := [
  .star [(0,2),(3,6)] [0,2], .star [(0,1),(4,5),(2,6)] [1,2,3], .star [(0,1),(4,5),(2,6)] [0,3,4],
  .star [(0,1),(3,6)] [0,1], .star [(0,1),(4,5),(3,6)] [0,1,5], .star [(0,1),(4,5),(2,6)] [1,2,3],
  .star [(0,1),(4,5),(2,6)] [1,2,3], .star [(0,1),(4,5),(2,6)] [1,2,3], .star [(0,1),(4,5),(2,6)] [1,2,3],
  .star [(0,3),(2,5)] [0,3], .star [(0,1),(4,6),(2,5)] [1,2,3], .star [(0,1),(4,6),(2,5)] [0,3,4],
  .star [(0,1),(2,5)] [0,1], .star [(0,1),(4,6),(2,5)] [0,1,3], .star [(0,1),(4,6),(2,5)] [0,1,6],
  .star [(0,1),(4,6),(2,5)] [1,2,3], .star [(0,1),(4,6),(2,5)] [1,2,3], .star [(0,1),(4,6),(2,5)] [1,2,3],
  .star [(0,2),(1,4)] [0,2], .star [(0,2),(1,4)] [0,2], .star [(0,1),(5,6),(2,4)] [1,2,3],
  .star [(0,1),(5,6),(2,4)] [1,2,3], .star [(0,1),(5,6),(2,4)] [0,1,6], .star [(0,1),(5,6),(2,4)] [1,2,3],
  .star [(0,1),(5,6),(2,4)] [1,2,3], .star [(0,1),(5,6),(2,4)] [1,2,3], .star [(0,1),(5,6),(2,4)] [1,2,3],
  .hall [1,2,3], .hall [1,2], .hall [1,2,3],
  .star [(0,1),(2,5)] [0,4], .star [(0,1),(4,5),(3,6)] [0,4,5], .star [(0,1),(4,5),(2,6)] [2,3,4],
  .star [(0,1),(4,5),(2,6)] [2,3,4], .hall [1,2,3], .star [(0,2),(1,4)] [0,5],
  .hall [1,2], .hall [1,2,3], .star [(0,1),(4,5),(2,6)] [0,4,5],
  .star [(0,1),(4,5),(3,6)] [0,1,5], .star [(0,1),(2,4),(3,5)] [0,4,6], .star [(0,3),(1,4)] [0,6],
  .hall [1,2,3], .hall [1,2], .star [(0,1),(4,6),(2,5)] [0,4,6],
  .hall [1,2,3], .star [(0,1),(4,6),(2,5)] [0,1,6], .star [(0,1),(2,4),(3,6)] [0,4,5]
]
theorem d7_certs_verified : checkAllD7 genD7Cfgs certsD7 = true := by decide
end TuzaK4Free.LinkCerts
