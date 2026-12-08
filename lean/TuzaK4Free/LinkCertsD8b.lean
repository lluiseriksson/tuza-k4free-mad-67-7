import TuzaK4Free.CertCore
set_option maxRecDepth 4096
namespace TuzaK4Free.LinkCerts

-- d=8 (Delta=3, v0=0, I={1,2,3}, R={4,5,6,7})
def r4ValidEdgeLists : List (List (Nat × Nat)) := [
  [(4,7),(5,6)],
  [(4,5),(4,7),(5,6)],
  [(4,6),(4,7),(5,6)],
  [(4,6),(5,7)],
  [(4,5),(4,6),(5,7)],
  [(4,6),(4,7),(5,7)],
  [(4,6),(5,6),(5,7)],
  [(4,7),(5,6),(5,7)],
  [(4,6),(4,7),(5,6),(5,7)],
  [(4,5),(6,7)],
  [(4,5),(4,6),(6,7)],
  [(4,5),(4,7),(6,7)],
  [(4,5),(5,6),(6,7)],
  [(4,7),(5,6),(6,7)],
  [(4,5),(4,7),(5,6),(6,7)],
  [(4,5),(5,7),(6,7)],
  [(4,6),(5,7),(6,7)],
  [(4,5),(4,6),(5,7),(6,7)]
]
def d8Edges (rE : List (Nat × Nat)) (nb1 nb2 nb3 : List Nat) : List (Nat × Nat) :=
  let iE := [(1, nb1), (2, nb2), (3, nb3)].flatMap fun p => p.2.map fun b => (p.1, 4 + b)
  [(0,1),(0,2),(0,3)] ++ rE ++ iE
def d8ValidNbs (rE : List (Nat × Nat)) : List (List Nat) :=
  (nonEmptySubsetsOf [0,1,2,3]).filter fun nb =>
    nb.length ≥ 1 && nb.length ≤ 2 && isIndepIn rE (nb.map (4 + ·))
def genD8CfgsFor (rE : List (Nat × Nat)) : List (List Nat × List Nat × List Nat) :=
  let nbs := d8ValidNbs rE
  nbs.flatMap fun nb1 =>
    (nbs.filter (lexLe nb1)).flatMap fun nb2 =>
      (nbs.filter (lexLe nb2)).filterMap fun nb3 =>
        let es := d8Edges rE nb1 nb2 nb3
        if [0,1,2,3,4,5,6,7].all (fun u => let d := degE es u; d ≥ 2 && d ≤ 3)
        then some (nb1, nb2, nb3) else none
def checkAllD8 (rE : List (Nat × Nat)) : List (List Nat × List Nat × List Nat) → List Cert78 → Bool
  | [], [] => true
  | (a, b, c) :: rs, ct :: cts => checkCert78 8 (d8Edges rE a b c) ct && checkAllD8 rE rs cts
  | _, _ => false

def certsD8_9 : List Cert78 := [
  .hall [1,3,5,7], .hall [1,3,5,6], .star [(0,1),(4,5),(6,7)] [1,2,3],
  .hall [1,2,5,6], .hall [1,2,5,7], .hall [2,3,4,7],
  .hall [2,3,4,7], .star [(0,1),(4,5),(6,7)] [1,2,3], .hall [1,3,5,6],
  .hall [2,3,4,7], .star [(0,1),(4,5),(6,7)] [1,2,3], .hall [2,3,4,7],
  .hall [1,2,5,6], .hall [2,3,4,6], .hall [2,3,4,6],
  .hall [2,3,4,6], .hall [1,3,5,7], .hall [2,3,4,6],
  .star [(0,1),(4,5),(6,7)] [1,2,3], .star [(0,1),(4,5),(6,7)] [1,2,3], .star [(0,1),(4,5),(6,7)] [1,2,3],
  .star [(0,1),(4,5),(6,7)] [1,2,3], .star [(0,1),(4,5),(6,7)] [1,2,3], .hall [1,2,5,7]
]
theorem d8_certs_verified_9 : checkAllD8 (r4ValidEdgeLists.getD 9 []) (genD8CfgsFor (r4ValidEdgeLists.getD 9 [])) certsD8_9 = true := by decide
def certsD8_10 : List Cert78 := [
  .hall [1,2,3], .hall [1,2,3,4], .hall [1,2],
  .hall [1,2,3], .hall [1,2,3,4], .hall [1,2,3,4],
  .hall [1,2,3,4], .hall [1,2,3,4], .hall [1,2,3,4],
  .hall [1,2,3,4], .hall [1,2,3,6], .hall [1,2,3,6],
  .hall [1,2,3,6], .hall [1,3,5,7], .hall [1,2,3,6],
  .hall [1,3,5,6], .star [(0,1),(4,5),(6,7)] [2,3,4], .hall [1,2,3,6],
  .hall [2,3,4,7], .hall [1,2,3,6], .hall [1,2,3,6],
  .hall [2,3,4,7], .star [(0,1),(2,5),(3,6)] [0,4,7], .hall [1,3,5,6],
  .star [(0,1),(4,5),(2,6),(3,7)] [0,4,5,7]
]
theorem d8_certs_verified_10 : checkAllD8 (r4ValidEdgeLists.getD 10 []) (genD8CfgsFor (r4ValidEdgeLists.getD 10 [])) certsD8_10 = true := by decide
def certsD8_11 : List Cert78 := [
  .hall [1,2,3,4], .hall [1,2,3], .hall [1,2],
  .hall [1,2,3,4], .hall [1,2,3,4], .hall [1,2,3],
  .hall [1,2,3,4], .hall [1,2,3,4], .hall [1,2,3,4],
  .hall [1,2,3,4], .hall [1,2,3,7], .hall [1,2,3,7],
  .hall [1,3,5,7], .hall [1,3,5,6], .hall [1,2,3,7],
  .star [(0,1),(4,5),(6,7)] [2,3,4], .hall [1,2,3,7], .hall [2,3,4,6],
  .hall [1,2,3,7], .hall [1,2,3,7], .hall [2,3,4,6],
  .hall [1,2,3,7], .hall [1,3,5,7], .star [(0,1),(2,5),(3,7)] [0,4,6],
  .star [(0,1),(4,5),(2,6),(3,7)] [0,4,5,6]
]
theorem d8_certs_verified_11 : checkAllD8 (r4ValidEdgeLists.getD 11 []) (genD8CfgsFor (r4ValidEdgeLists.getD 11 [])) certsD8_11 = true := by decide
def certsD8_12 : List Cert78 := [
  .hall [1,2,3], .hall [1,2,3,5], .hall [1,2,3,6],
  .hall [1,2,3,6], .hall [1,3,5,7], .hall [1,2],
  .hall [1,2], .hall [1,2,3], .hall [1,2,3,5],
  .hall [1,2,3,6], .hall [1,2,3,6], .hall [1,2,3,5],
  .hall [1,2,5,7], .hall [1,2,3,5], .hall [1,2,3,6],
  .hall [2,3,4,7], .star [(0,2),(1,4),(3,6)] [0,5,7], .hall [1,2,3,5],
  .hall [1,2,3,6], .hall [1,2,3,5], .hall [2,3,4,6],
  .hall [2,3,4,6], .hall [1,2,3,5], .star [(0,1),(2,7),(3,5)] [0,4,6],
  .star [(0,1),(5,6),(2,4),(3,7)] [0,1,5,7]
]
theorem d8_certs_verified_12 : checkAllD8 (r4ValidEdgeLists.getD 12 []) (genD8CfgsFor (r4ValidEdgeLists.getD 12 [])) certsD8_12 = true := by decide
def certsD8_13 : List Cert78 := [
  .hall [1,2,3,6], .hall [1,2,3,7], .hall [1,2,3],
  .hall [1,2,3,6], .hall [1,3,5,7], .hall [1,2],
  .hall [1,2], .hall [1,2,3,7], .hall [1,2,5,7],
  .hall [1,2,3,6], .hall [1,2,3,7], .hall [1,2,3],
  .hall [1,2,3,6], .hall [2,3,4,6], .hall [1,2,3,7],
  .hall [2,3,4,6], .hall [2,3,4,5], .hall [1,2,3,6],
  .hall [1,2,3,7], .star [(0,2),(1,4),(3,6)] [0,5,7], .star [(0,2),(1,5),(3,7)] [0,4,6],
  .hall [1,2,3,7], .star [(0,1),(4,7),(2,6),(3,5)] [0,4,5,7], .hall [1,2,3,6],
  .hall [1,2,3,7]
]
theorem d8_certs_verified_13 : checkAllD8 (r4ValidEdgeLists.getD 13 []) (genD8CfgsFor (r4ValidEdgeLists.getD 13 [])) certsD8_13 = true := by decide
def certsD8_14 : List Cert78 := [
  .hall [1,2,3,4], .hall [1,2,3,5], .hall [1,2,3,6],
  .hall [1,2,3,7], .hall [1,3,5,7], .hall [2,3,4,6]
]
theorem d8_certs_verified_14 : checkAllD8 (r4ValidEdgeLists.getD 14 []) (genD8CfgsFor (r4ValidEdgeLists.getD 14 [])) certsD8_14 = true := by decide
def certsD8_15 : List Cert78 := [
  .hall [1,2,3,5], .hall [1,2,3], .hall [1,2,3,7],
  .hall [1,3,5,6], .hall [1,2,3,7], .hall [1,2],
  .hall [1,2], .hall [1,2,3,5], .hall [1,2,5,6],
  .hall [1,2,3,5], .hall [1,2,3], .hall [1,2,3,7],
  .hall [1,2,3,7], .hall [1,2,3,5], .hall [2,3,4,7],
  .hall [2,3,4,7], .hall [1,2,3,5], .hall [2,3,4,6],
  .hall [1,2,3,7], .star [(0,2),(1,4),(3,7)] [0,5,6], .hall [1,2,3,5],
  .star [(0,2),(1,6),(3,5)] [0,4,7], .star [(0,1),(4,5),(2,7),(3,6)] [0,4,5,6], .hall [1,2,3,5],
  .hall [1,2,3,7]
]
theorem d8_certs_verified_15 : checkAllD8 (r4ValidEdgeLists.getD 15 []) (genD8CfgsFor (r4ValidEdgeLists.getD 15 [])) certsD8_15 = true := by decide
def certsD8_16 : List Cert78 := [
  .hall [1,2,3,6], .hall [1,2,3,7], .hall [1,2,3],
  .hall [1,2,3,7], .hall [1,3,5,6], .hall [1,2],
  .hall [1,2], .hall [1,2,3,6], .hall [1,2,5,6],
  .hall [1,2,3,6], .hall [1,2,3,7], .hall [1,2,3],
  .hall [1,2,3,7], .hall [2,3,4,7], .hall [1,2,3,6],
  .hall [2,3,4,7], .hall [2,3,4,5], .hall [1,2,3,6],
  .hall [1,2,3,7], .star [(0,2),(1,4),(3,7)] [0,5,6], .star [(0,2),(1,5),(3,6)] [0,4,7],
  .hall [1,2,3,6], .star [(0,1),(4,6),(2,7),(3,5)] [0,4,5,6], .hall [1,2,3,6],
  .hall [1,2,3,7]
]
theorem d8_certs_verified_16 : checkAllD8 (r4ValidEdgeLists.getD 16 []) (genD8CfgsFor (r4ValidEdgeLists.getD 16 [])) certsD8_16 = true := by decide
def certsD8_17 : List Cert78 := [
  .hall [1,2,3,4], .hall [1,2,3,5], .hall [1,2,3,6],
  .hall [1,2,3,7], .hall [1,3,5,6], .hall [2,3,4,7]
]
theorem d8_certs_verified_17 : checkAllD8 (r4ValidEdgeLists.getD 17 []) (genD8CfgsFor (r4ValidEdgeLists.getD 17 [])) certsD8_17 = true := by decide
end TuzaK4Free.LinkCerts
