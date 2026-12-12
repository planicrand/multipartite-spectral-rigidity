import Conjecture20.Certificates

/-! All-n >= 30 certificates. Polynomial coefficients are stored in ascending
order in the parameter t = n-30. Every uniform sign is certified coefficientwise. -/
namespace Conjecture20.Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 0

abbrev ZP := List Int

def zpAdd (a b : ZP) : ZP :=
  (List.range (max a.length b.length)).map fun i => a.getD i 0 + b.getD i 0

def zpScale (k : Int) (a : ZP) : ZP := a.map (k*·)

def zpMul (a b : ZP) : ZP :=
  (List.range (a.length+b.length-1)).map fun i =>
    sumI ((List.range (i+1)).map fun j => a.getD j 0 * b.getD (i-j) 0)

def zpPow (a : ZP) : Nat → ZP
  | 0 => [1]
  | k+1 => zpMul a (zpPow a k)

def zpSum (xs : List ZP) : ZP := xs.foldl zpAdd [0]

def uniformSign (a : ZP) : Option Int :=
  if a.all (· == 0) then some 0
  else if a.all (fun v => decide (v ≥ 0)) && decide (a[0]! > 0) then some 1
  else if a.all (fun v => decide (v ≤ 0)) && decide (a[0]! < 0) then some (-1)
  else none

-- q / d is the (parameter-dependent) rational root threshold.
def countUniform (p : List ZP) (q : ZP) (d : Int) : Option Nat :=
  let m := p.length-1
  let ss := (List.range (m+1)).map fun i =>
    uniformSign (zpSum ((List.range (m+1-i)).map fun r =>
      let j := i+r
      zpScale (Int.ofNat (Nat.choose j i) * d^(m-j))
        (zpMul p[m-j]! (zpPow q r))))
  if ss.any Option.isNone then none else some (changes (ss.map (·.getD 0)))

def nPoly : ZP := [30,1]

def pawParam (da db dc : Int) : List ZP :=
  let a := zpAdd nPoly [da]
  let b := zpAdd nPoly [db]
  let c := zpAdd nPoly [dc]
  let abc := zpMul (zpMul a b) c
  [[1],[0],zpScale (-1) (zpSum [zpMul a b,zpMul a c,zpMul b c,a]),zpScale (-2) abc,abc]

def targetParam (j : Nat) : ZP :=
  if j < 2 then zpScale (-1) nPoly else if j == 2 then [0] else zpScale 2 nPoly

def witness (p : List ZP) (j : Nat) (num den : Int) : Bool :=
  let q := zpScale den (targetParam j)
  let l := countUniform p (zpAdd q [-num]) den
  let u := countUniform p (zpAdd q [num]) den
  (match l with | some k => decide (k ≤ 3-j) | none => false) ||
  (match u with | some k => decide (k ≥ 4-j) | none => false)

def offsets : List (Int × Int × Int) :=
  (List.range 14).flatMap fun i => (List.range 14).filterMap fun j =>
    let a := Int.ofNat i-9
    let b := Int.ofNat j-9
    let c := -1-a-b
    if b ≤ c ∧ c ≤ 4 ∧ -9 ≤ c ∧ (a,b,c) ≠ (-1,0,0) then some (a,b,c) else none

def excluded (v : Int × Int × Int) : Bool :=
  let p := pawParam v.1 v.2.1 v.2.2
  (List.range 4).any fun j => witness p j 2 3

def residual (v : Int × Int × Int) : Bool :=
  let p := pawParam v.1 v.2.1 v.2.2
  witness p 0 1 2 && witness p 1 1 2 && witness p 2 2 5 && witness p 3 1 2

def uniformAll : Bool := offsets.all fun v => excluded v || residual v

theorem offsets_count : offsets.length = 55 := by native_decide

theorem excluded_count : (offsets.filter excluded).length = 52 := by native_decide

theorem uniform_all : uniformAll = true := by native_decide

theorem residual_offsets : offsets.filter (fun v => !excluded v) =
    [(-2,0,1),(-1,-1,1),(0,-1,0)] := by native_decide

end Conjecture20.Cert
