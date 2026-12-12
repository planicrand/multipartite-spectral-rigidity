import Conjecture20.UniformProofChunks.Part08

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w45_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-4) 0 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-4))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-4))*(N + 0))*3^4 < 0 := by
    have hp : 0 < (1090100 + (1188 * ((N - 30) ^ 2)) + (71988 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-4))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-4))*(N + 0))*3^4) = (1090100 + (1188 * ((N - 30) ^ 2)) + (71988 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-4))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-4))*(N + 0))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-4))*(N + 0)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-4))*(N + 0)*3^3 = (99176 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-4))*(N + 0)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*3^2 = (22515 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-4))+(N + 3)*(N + 0)+(N + (-4))*(N + 0)+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex45 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-4) 0 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w45_0 N hN))))

theorem w46_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-3) (-1) 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-3))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-3))*(N + (-1)))*3^4 < 0 := by
    have hp : 0 < (820721 + (945 * ((N - 30) ^ 2)) + (55707 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-3))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-3))*(N + (-1)))*3^4) = (820721 + (945 * ((N - 30) ^ 2)) + (55707 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-3))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-3))*(N + (-1)))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-3))*(N + (-1))*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-3))*(N + (-1))*3^3 = (98582 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-3))*(N + (-1))*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*3^2 = (22488 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-3))+(N + 3)*(N + (-1))+(N + (-3))*(N + (-1))+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex46 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-3) (-1) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w46_0 N hN))))

theorem w47_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-2) (-2) 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-2))*(N + (-2))*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-2))*(N + (-2)))*3^4 < 0 := by
    have hp : 0 < (730928 + (864 * ((N - 30) ^ 2)) + (50280 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-2))*(N + (-2))*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-2))*(N + (-2)))*3^4) = (730928 + (864 * ((N - 30) ^ 2)) + (50280 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-2))*(N + (-2))*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-2))*(N + (-2)))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-2))*(N + (-2))*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-2))*(N + (-2))*3^3 = (98384 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-2))*(N + (-2))*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*3^2 = (22479 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-2))+(N + 3)*(N + (-2))+(N + (-2))*(N + (-2))+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex47 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-2) (-2) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w47_0 N hN))))

theorem w48_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-9) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-9))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-9))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (5168684 + (4833 * ((N - 30) ^ 2)) + (317472 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-9))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-9))*(N + 4))*3^4) = (5168684 + (4833 * ((N - 30) ^ 2)) + (317472 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-9))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-9))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-9))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-9))*(N + 4)*3^3 = (110120 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-9))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*3^2 = (22902 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-9))+(N + 4)*(N + 4)+(N + (-9))*(N + 4)+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex48 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-9) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w48_0 N hN))))

theorem w49_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 4 (-8) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-8))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-8))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (4033172 + (3861 * ((N - 30) ^ 2)) + (250404 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-8))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-8))*(N + 3))*3^4) = (4033172 + (3861 * ((N - 30) ^ 2)) + (250404 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*(2 + ((-3) * N))^2*3^2 - 2*(N + 4)*(N + (-8))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 4)*(N + (-8))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-8))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-8))*(N + 3)*3^3 = (107096 + (108 * ((N - 30) ^ 2)) + (6588 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*(2 + ((-3) * N))*3^2 - 2*(N + 4)*(N + (-8))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*3^2 = (22794 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 4)*(N + (-8))+(N + 4)*(N + 3)+(N + (-8))*(N + 3)+(N + 4))*3^2) = 1 := uniformSgnPos h2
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

theorem ex49 (N : Int) (hN : 30 ≤ N) : RootExclusion N 4 (-8) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w49_0 N hN))))


end Conjecture20.Cert
