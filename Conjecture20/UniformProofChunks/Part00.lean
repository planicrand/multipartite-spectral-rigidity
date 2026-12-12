import Conjecture20.Uniform

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

set_option maxRecDepth 4096

theorem uniformSgnPos {x : Int} (h : 0 < x) : sgn x = 1 := by
  simp [sgn, h]

theorem uniformSgnNeg {x : Int} (h : x < 0) : sgn x = -1 := by
  simp [sgn, h, not_lt_of_ge (le_of_lt h)]

def uniformSignScan (xs : List Int) : Nat :=
  (xs.foldl (fun (st : Int × Nat) s =>
    if s == 0 then st else (s, st.2 + if st.1 * s < 0 then 1 else 0)) (0,0)).2

theorem uniformChangesToScan (xs : List Int) :
    changes xs = uniformSignScan (xs.map sgn) := by
  simp only [changes, uniformSignScan, List.foldl_map]

theorem uniformSgnOne : sgn (1 : Int) = 1 := by decide

/-- Closed form of the five translated coefficients, in ascending order. -/
theorem count_paw_one (a b c k d : Int) :
    countGT (paw a b c 1) k d = changes
      [k^4 - (a*b+a*c+b*c+a)*k^2*d^2 - 2*a*b*c*k*d^3 + a*b*c*d^4,
       4*k^3 - 2*(a*b+a*c+b*c+a)*k*d^2 - 2*a*b*c*d^3,
       6*k^2 - (a*b+a*c+b*c+a)*d^2, 4*k, 1] := by
  unfold countGT
  apply congrArg changes
  simp [paw, shiftAsc, linCoeffs] <;> (repeat' constructor <;> ring)

/-- A signed root-count witness for the descending coordinate j. -/
def uTarget (N : Int) (j : Nat) : Int := if j = 0 then 2*N else if j = 1 then 0 else -N

def RootWitness (N a b c : Int) (j : Nat) (m d : Int) : Prop :=
  countGT (paw (N+a) (N+b) (N+c) 1) (d*uTarget N j-m) d ≤ j ∨
  j+1 ≤ countGT (paw (N+a) (N+b) (N+c) 1) (d*uTarget N j+m) d

def RootExclusion (N a b c : Int) : Prop :=
  (RootWitness N a b c 0 2 3 ∨ RootWitness N a b c 1 2 3 ∨
    RootWitness N a b c 2 2 3 ∨ RootWitness N a b c 3 2 3) ∨
  (RootWitness N a b c 0 1 2 ∧ RootWitness N a b c 1 2 5 ∧
    RootWitness N a b c 2 1 2 ∧ RootWitness N a b c 3 1 2)

theorem w0_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-9) 4 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-9))*(N + 4)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-9))*(N + 4)*(N + 4))*3^4 < 0 := by
    have hp : 0 < (4262636 + (3780 * ((N - 30) ^ 2)) + (255696 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-9))*(N + 4)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-9))*(N + 4)*(N + 4))*3^4) = (4262636 + (3780 * ((N - 30) ^ 2)) + (255696 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-9))*(N + 4)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-9))*(N + 4)*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*(2 + ((-3) * N))*3^2 - 2*(N + (-9))*(N + 4)*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*(2 + ((-3) * N))*3^2 - 2*(N + (-9))*(N + 4)*(N + 4)*3^3 = (89528 + (108 * ((N - 30) ^ 2)) + (5886 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*(2 + ((-3) * N))*3^2 - 2*(N + (-9))*(N + 4)*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*3^2 = (23019 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-9))*(N + 4)+(N + (-9))*(N + 4)+(N + 4)*(N + 4)+(N + (-9)))*3^2) = 1 := uniformSgnPos h2
  have h3 : 4*(2 + ((-3) * N)) < 0 := by
    have hp : 0 < (352 + (12 * (N - 30))) := by positivity
    have he : -(4*(2 + ((-3) * N))) = (352 + (12 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*(2 + ((-3) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  right
  have hk : (3 * uTarget N 2 + 2) = (2 + ((-3) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem ex0 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-9) 4 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w0_0 N hN))))

theorem w1_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-8) 3 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-8))*(N + 3)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-8))*(N + 3)*(N + 4))*3^4 < 0 := by
    have hp : 0 < (3196820 + (2889 * ((N - 30) ^ 2)) + (193380 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-8))*(N + 3)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-8))*(N + 3)*(N + 4))*3^4) = (3196820 + (2889 * ((N - 30) ^ 2)) + (193380 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-8))*(N + 3)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-8))*(N + 3)*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*(2 + ((-3) * N))*3^2 - 2*(N + (-8))*(N + 3)*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*(2 + ((-3) * N))*3^2 - 2*(N + (-8))*(N + 3)*(N + 4)*3^3 = (88088 + (108 * ((N - 30) ^ 2)) + (5940 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*(2 + ((-3) * N))*3^2 - 2*(N + (-8))*(N + 3)*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*3^2 = (22902 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-8))*(N + 3)+(N + (-8))*(N + 4)+(N + 3)*(N + 4)+(N + (-8)))*3^2) = 1 := uniformSgnPos h2
  have h3 : 4*(2 + ((-3) * N)) < 0 := by
    have hp : 0 < (352 + (12 * (N - 30))) := by positivity
    have he : -(4*(2 + ((-3) * N))) = (352 + (12 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*(2 + ((-3) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  right
  have hk : (3 * uTarget N 2 + 2) = (2 + ((-3) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem ex1 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-8) 3 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w1_0 N hN))))

theorem w2_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-7) 2 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-7))*(N + 2)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-7))*(N + 2)*(N + 4))*3^4 < 0 := by
    have hp : 0 < (2320256 + (2160 * ((N - 30) ^ 2)) + (142242 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-7))*(N + 2)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-7))*(N + 2)*(N + 4))*3^4) = (2320256 + (2160 * ((N - 30) ^ 2)) + (142242 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-7))*(N + 2)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-7))*(N + 2)*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*(2 + ((-3) * N))*3^2 - 2*(N + (-7))*(N + 2)*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*(2 + ((-3) * N))*3^2 - 2*(N + (-7))*(N + 2)*(N + 4)*3^3 = (87152 + (108 * ((N - 30) ^ 2)) + (5994 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*(2 + ((-3) * N))*3^2 - 2*(N + (-7))*(N + 2)*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*3^2 = (22803 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-7))*(N + 2)+(N + (-7))*(N + 4)+(N + 2)*(N + 4)+(N + (-7)))*3^2) = 1 := uniformSgnPos h2
  have h3 : 4*(2 + ((-3) * N)) < 0 := by
    have hp : 0 < (352 + (12 * (N - 30))) := by positivity
    have he : -(4*(2 + ((-3) * N))) = (352 + (12 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*(2 + ((-3) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  right
  have hk : (3 * uTarget N 2 + 2) = (2 + ((-3) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem ex2 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-7) 2 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w2_0 N hN))))

theorem w3_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-7) 3 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-7))*(N + 3)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-7))*(N + 3)*(N + 3))*3^4 < 0 := by
    have hp : 0 < (2278793 + (2079 * ((N - 30) ^ 2)) + (138435 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-7))*(N + 3)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-7))*(N + 3)*(N + 3))*3^4) = (2278793 + (2079 * ((N - 30) ^ 2)) + (138435 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-7))*(N + 3)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-7))*(N + 3)*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*(2 + ((-3) * N))*3^2 - 2*(N + (-7))*(N + 3)*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*(2 + ((-3) * N))*3^2 - 2*(N + (-7))*(N + 3)*(N + 3)*3^3 = (87494 + (108 * ((N - 30) ^ 2)) + (5994 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*(2 + ((-3) * N))*3^2 - 2*(N + (-7))*(N + 3)*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*3^2 = (22794 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-7))*(N + 3)+(N + (-7))*(N + 3)+(N + 3)*(N + 3)+(N + (-7)))*3^2) = 1 := uniformSgnPos h2
  have h3 : 4*(2 + ((-3) * N)) < 0 := by
    have hp : 0 < (352 + (12 * (N - 30))) := by positivity
    have he : -(4*(2 + ((-3) * N))) = (352 + (12 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*(2 + ((-3) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  right
  have hk : (3 * uTarget N 2 + 2) = (2 + ((-3) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem ex3 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-7) 3 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w3_0 N hN))))

theorem w4_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-6) 1 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-6))*(N + 1)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-6))*(N + 1)*(N + 4))*3^4 < 0 := by
    have hp : 0 < (1632944 + (1593 * ((N - 30) ^ 2)) + (102282 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-6))*(N + 1)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-6))*(N + 1)*(N + 4))*3^4) = (1632944 + (1593 * ((N - 30) ^ 2)) + (102282 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-6))*(N + 1)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-6))*(N + 1)*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*(2 + ((-3) * N))*3^2 - 2*(N + (-6))*(N + 1)*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*(2 + ((-3) * N))*3^2 - 2*(N + (-6))*(N + 1)*(N + 4)*3^3 = (86720 + (108 * ((N - 30) ^ 2)) + (6048 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*(2 + ((-3) * N))*3^2 - 2*(N + (-6))*(N + 1)*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*3^2 = (22722 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-6))*(N + 1)+(N + (-6))*(N + 4)+(N + 1)*(N + 4)+(N + (-6)))*3^2) = 1 := uniformSgnPos h2
  have h3 : 4*(2 + ((-3) * N)) < 0 := by
    have hp : 0 < (352 + (12 * (N - 30))) := by positivity
    have he : -(4*(2 + ((-3) * N))) = (352 + (12 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*(2 + ((-3) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  right
  have hk : (3 * uTarget N 2 + 2) = (2 + ((-3) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem ex4 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-6) 1 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w4_0 N hN))))


end Conjecture20.Cert
