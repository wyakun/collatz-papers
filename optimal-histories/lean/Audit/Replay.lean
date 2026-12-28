import Histories

/-! Finite data for comparison with the independent inverse computation.
This program is outside the proof library and supplies no proof terms. -/

open Collatz.Histories

def showLayer (k : Nat) : IO Unit := do
  let n := k+1
  let old := column k
  let new := column n
  let p := readColumn k old
  let q := readColumn n new
  let m := readLeast k p q
  let r := readMaximum k p q
  let flag := cycleFlag k p q
  IO.println s!"L {n} {m} {r.num} {r.den} {flag} {riseAt k} {dropAt k}"
  let mut tags := [(0,0)]
  for j in [0:3^n] do
    let y := 2*j+1
    let active := q y < 8*p y
    let x := if active then readStart k q y else 0
    let t := if active then blockTag k p q y else (0,0)
    if !tags.contains t then tags := t :: tags
    let run := countedRow n y
    IO.println s!"C {n} {y} {run.out} {run.ops} {run.high}"
    IO.println s!"R {n} {y} {p y} {q y} {x} {t.1} {t.2} {certificate n q y}"
  for t in tags do
    let w := fromColumns k old new t
    IO.println s!"B {n} {t.1} {t.2} {w.1} {w.2}"

def main : IO Unit := do
  for k in [0:4] do showLayer k
