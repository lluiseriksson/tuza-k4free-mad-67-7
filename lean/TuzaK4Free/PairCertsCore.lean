import TuzaK4Free.CertCore
set_option maxRecDepth 4096
namespace TuzaK4Free.PairCerts
open TuzaK4Free.LinkCerts

def b9Deg (i u : Nat) : Nat := degE (B9Edges i) u
def b9Nbs (i u : Nat) : List Nat := (List.range 9).filter (fun x => hasE (B9Edges i) u x)

/-- Fast duplicate-free cluster builder (skips edges incident to pw in ev and pv in ew,
    since spoke edges already connect 0/1 to all neighbors of v/w!). -/
def buildClusterFast (i j pw pv : Nat) (perm : List Nat) : Nat × List (Nat × Nat) :=
  let ev := B9Edges i
  let ew := B9Edges j
  let nbV := b9Nbs i pw
  let nbW := b9Nbs j pv
  let s := nbV.length
  let restV := (List.range 9).filter (fun x => x != pw && !nbV.contains x)
  let restW := (List.range 9).filter (fun x => x != pv && !nbW.contains x)
  let mapV (u : Nat) : Nat :=
    if u == pw then 1
    else match nbV.idxOf? u with
      | some k => 2 + k
      | none => match restV.idxOf? u with
        | some k => 2 + s + k
        | none => 0
  let mapW (u : Nat) : Nat :=
    if u == pv then 0
    else match nbW.idxOf? u with
      | some k => 2 + perm.getD k 0
      | none => match restW.idxOf? u with
        | some k => 2 + s + restV.length + k
        | none => 0
  let normE (a b : Nat) : Nat × Nat := if a < b then (a, b) else (b, a)
  let spokesV := ((List.range 9).filter (· != pw)).map (fun u => (0, mapV u))
  let spokesW := ((List.range 9).filter (· != pv)).map (fun u => (1, mapW u))
  let rimV := (ev.filter (fun e => e.1 != pw && e.2 != pw)).map (fun e => normE (mapV e.1) (mapV e.2))
  let rimW := (ew.filter (fun e => e.1 != pv && e.2 != pv)).map (fun e => normE (mapW e.1) (mapW e.2))
  (2 + s + restV.length + restW.length, (0, 1) :: (spokesV ++ spokesW ++ rimV ++ rimW))

def triEdgesN (t : Nat × Nat × Nat) : List (Nat × Nat) :=
  [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

def isSpokeE (e : Nat × Nat) : Bool := e.1 == 0 || e.2 == 0 || e.1 == 1 || e.2 == 1

def verifyPairWitness (nH : Nat) (edges : List (Nat × Nat))
    (T : List (Nat × Nat × Nat)) (Y : List (Nat × Nat)) : Bool :=
  if T.isEmpty || Y.length > 2 * T.length then false
  else if !(Y.all fun e => e.1 < e.2 && e.2 < nH && hasE edges e.1 e.2) then false
  else
    let tValid := T.all fun t =>
      t.1 < t.2.1 && t.2.1 < t.2.2 && t.2.2 < nH &&
      hasE edges t.1 t.2.1 && hasE edges t.1 t.2.2 && hasE edges t.2.1 t.2.2
    if !tValid then false
    else
      let allTE := T.flatMap triEdgesN
      let rec noDupE : List (Nat × Nat) → Bool
        | [] => true
        | e :: r => !(r.contains e) && noDupE r
      if !noDupE allTE then false
      else
        let rimOk := allTE.all fun e => isSpokeE e || Y.contains e
        if !rimOk then false
        else
          let usedSpokes := allTE.filter isSpokeE
          let checkSpokeTris (hub : Nat) : Bool :=
            edges.all fun e =>
              let b := e.1; let c := e.2
              if hub < b && hasE edges hub b && hasE edges hub c then
                let te := [(hub, b), (hub, c), (b, c)]
                if te.any (fun x => usedSpokes.contains x) then te.any (fun x => Y.contains x) else true
              else true
          checkSpokeTris 0 && checkSpokeTris 1

structure OrbitWit where
  i : Nat
  j : Nat
  pw : Nat
  pv : Nat
  perm : List Nat
  T : List (Nat × Nat × Nat)
  Y : List (Nat × Nat)
deriving Repr

def checkOrbitWit (w : OrbitWit) : Bool :=
  let (nH, edges) := buildClusterFast w.i w.j w.pw w.pv w.perm
  verifyPairWitness nH edges w.T w.Y

end TuzaK4Free.PairCerts
