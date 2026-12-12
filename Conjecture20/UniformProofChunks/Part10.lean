import Conjecture20.UniformProofChunks.Part09

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w50_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-7) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-7))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-7))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (3086912 + (3051 * ((N - 30) ^ 2)) + (194514 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-7))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-7))*(N + 2))*3^4) = (3086912 + (3051 * ((N - 30) ^ 2)) + (194514 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-7))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-7))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-7))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-7))*(N + 2)*3^3 = (104576 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-7))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*3^2 = (22704 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-7))+(N + 4)*(N + 2)+(N + (-7))*(N + 2)+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex50 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-7) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w50_0 N hN))))

theorem w51_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-6) 1 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-6))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-6))*(N + 1))*3^4 < 0 := by
    have hp : 0 < (2329904 + (2403 * ((N - 30) ^ 2)) + (149802 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-6))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-6))*(N + 1))*3^4) = (2329904 + (2403 * ((N - 30) ^ 2)) + (149802 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-6))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-6))*(N + 1))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-6))*(N + 1)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-6))*(N + 1)*3^3 = (102560 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-6))*(N + 1)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*3^2 = (22632 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-6))+(N + 4)*(N + 1)+(N + (-6))*(N + 1)+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex51 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-6) 1 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w51_0 N hN))))

theorem w52_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-5) 0 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-5))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-5))*(N + 0))*3^4 < 0 := by
    have hp : 0 < (1762148 + (1917 * ((N - 30) ^ 2)) + (116268 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-5))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-5))*(N + 0))*3^4) = (1762148 + (1917 * ((N - 30) ^ 2)) + (116268 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-5))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-5))*(N + 0))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-5))*(N + 0)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-5))*(N + 0)*3^3 = (101048 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-5))*(N + 0)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*3^2 = (22578 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-5))+(N + 4)*(N + 0)+(N + (-5))*(N + 0)+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex52 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-5) 0 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w52_0 N hN))))

theorem w53_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-4) (-1) 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-4))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-4))*(N + (-1)))*3^4 < 0 := by
    have hp : 0 < (1383644 + (1593 * ((N - 30) ^ 2)) + (93912 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-4))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-4))*(N + (-1)))*3^4) = (1383644 + (1593 * ((N - 30) ^ 2)) + (93912 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-4))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-4))*(N + (-1)))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-4))*(N + (-1))*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-4))*(N + (-1))*3^3 = (100040 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-4))*(N + (-1))*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*3^2 = (22542 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-4))+(N + 4)*(N + (-1))+(N + (-4))*(N + (-1))+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex53 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-4) (-1) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w53_0 N hN))))

theorem w54_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-3) (-2) 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-3))*(N + (-2))*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-3))*(N + (-2)))*3^4 < 0 := by
    have hp : 0 < (1194392 + (1431 * ((N - 30) ^ 2)) + (82734 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-3))*(N + (-2))*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-3))*(N + (-2)))*3^4) = (1194392 + (1431 * ((N - 30) ^ 2)) + (82734 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-3))*(N + (-2))*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-3))*(N + (-2)))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-3))*(N + (-2))*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-3))*(N + (-2))*3^3 = (99536 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-3))*(N + (-2))*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*3^2 = (22524 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-3))+(N + 4)*(N + (-2))+(N + (-3))*(N + (-2))+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex54 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-3) (-2) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w54_0 N hN))))


end Conjecture20.Cert
