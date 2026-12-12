import Conjecture20.UniformProofChunks.Part04

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w25_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-4) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-4))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-4))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (881012 + (945 * ((N - 30) ^ 2)) + (57732 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-4))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-4))*(N + 3))*3^4) = (881012 + (945 * ((N - 30) ^ 2)) + (57732 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-4))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-4))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-4))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-4))*(N + 3)*3^3 = (94424 + (108 * ((N - 30) ^ 2)) + (6372 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-4))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*3^2 = (22542 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-4))+(N + 0)*(N + 3)+(N + (-4))*(N + 3)+(N + 0))*3^2) = 1 := uniformSgnPos h2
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

theorem ex25 (N : Int) (hN : 30 ≤ N) : RootExclusion N 0 (-4) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w25_0 N hN))))

theorem w26_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-3) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-3))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-3))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (429248 + (459 * ((N - 30) ^ 2)) + (28086 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-3))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-3))*(N + 2))*3^4) = (429248 + (459 * ((N - 30) ^ 2)) + (28086 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-3))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-3))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-3))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-3))*(N + 2)*3^3 = (94208 + (108 * ((N - 30) ^ 2)) + (6372 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-3))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*3^2 = (22488 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-3))+(N + 0)*(N + 2)+(N + (-3))*(N + 2)+(N + 0))*3^2) = 1 := uniformSgnPos h2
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

theorem ex26 (N : Int) (hN : 30 ≤ N) : RootExclusion N 0 (-3) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w26_0 N hN))))

theorem w27_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-2) 1 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-2))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-2))*(N + 1))*3^4 < 0 := by
    have hp : 0 < (128072 + (135 * ((N - 30) ^ 2)) + (8322 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-2))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-2))*(N + 1))*3^4) = (128072 + (135 * ((N - 30) ^ 2)) + (8322 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-2))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-2))*(N + 1))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-2))*(N + 1)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-2))*(N + 1)*3^3 = (94064 + (108 * ((N - 30) ^ 2)) + (6372 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-2))*(N + 1)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*3^2 = (22452 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-2))+(N + 0)*(N + 1)+(N + (-2))*(N + 1)+(N + 0))*3^2) = 1 := uniformSgnPos h2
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

theorem ex27 (N : Int) (hN : 30 ≤ N) : RootExclusion N 0 (-2) 1 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w27_0 N hN))))

theorem w28_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-1) 0 0 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : 0 < ((-1) + (4 * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + (4 * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*((-1) + (4 * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4 := by
    rw [show ((-1) + (4 * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + (4 * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*((-1) + (4 * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4 = (17641 + (20 * ((N - 30) ^ 2)) + (1188 * (N - 30))) by ring]
    positivity
  have s0 : sgn (((-1) + (4 * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + (4 * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*((-1) + (4 * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4) = 1 := uniformSgnPos h0
  have h1 : 0 < 4*((-1) + (4 * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + (4 * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3 := by
    rw [show 4*((-1) + (4 * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + (4 * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3 = (3781196 + (144 * ((N - 30) ^ 3)) + (12840 * ((N - 30) ^ 2)) + (381640 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*((-1) + (4 * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + (4 * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*((-1) + (4 * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2 := by
    rw [show 6*((-1) + (4 * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2 = (74286 + (84 * ((N - 30) ^ 2)) + (4996 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*((-1) + (4 * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2) = 1 := uniformSgnPos h2
  have h3 : 0 < 4*((-1) + (4 * N)) := by
    rw [show 4*((-1) + (4 * N)) = (476 + (16 * (N - 30))) by ring]
    positivity
  have s3 : sgn (4*((-1) + (4 * N))) = 1 := uniformSgnPos h3
  unfold RootWitness
  left
  have hk : (2 * uTarget N 0 - 1) = ((-1) + (4 * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem w28_1 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-1) 0 1 2 5 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : 0 < 2^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2*5^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2*5^3 + ((N + 0)*(N + (-1))*(N + 0))*5^4 := by
    rw [show 2^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2*5^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2*5^3 + ((N + 0)*(N + (-1))*(N + 0))*5^4 = (2995516 + (125 * ((N - 30) ^ 3)) + (10825 * ((N - 30) ^ 2)) + (312100 * (N - 30))) by ring]
    positivity
  have s0 : sgn (2^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2*5^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2*5^3 + ((N + 0)*(N + (-1))*(N + 0))*5^4) = 1 := uniformSgnPos h0
  have h1 : 4*2^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2*5^2 - 2*(N + 0)*(N + (-1))*(N + 0)*5^3 < 0 := by
    have hp : 0 < (6791968 + (250 * ((N - 30) ^ 3)) + (22550 * ((N - 30) ^ 2)) + (677900 * (N - 30))) := by positivity
    have he : -(4*2^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2*5^2 - 2*(N + 0)*(N + (-1))*(N + 0)*5^3) = (6791968 + (250 * ((N - 30) ^ 3)) + (22550 * ((N - 30) ^ 2)) + (677900 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s1 : sgn (4*2^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2*5^2 - 2*(N + 0)*(N + (-1))*(N + 0)*5^3) = (-1) := uniformSgnNeg h1
  have h2 : 6*2^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*5^2 < 0 := by
    have hp : 0 < (66726 + (75 * ((N - 30) ^ 2)) + (4475 * (N - 30))) := by positivity
    have he : -(6*2^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*5^2) = (66726 + (75 * ((N - 30) ^ 2)) + (4475 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s2 : sgn (6*2^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*5^2) = (-1) := uniformSgnNeg h2
  have h3 : 0 < 4*2 := by
    rw [show 4*2 = 8 by ring]
    positivity
  have s3 : sgn (4*2) = 1 := by decide
  unfold RootWitness
  right
  have hk : (5 * uTarget N 1 + 2) = 2 := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem w28_2 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-1) 0 2 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (1 + ((-2) * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*(1 + ((-2) * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*(1 + ((-2) * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4 < 0 := by
    have hp : 0 < (3719 + (4 * ((N - 30) ^ 2)) + (244 * (N - 30))) := by positivity
    have he : -((1 + ((-2) * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*(1 + ((-2) * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*(1 + ((-2) * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4) = (3719 + (4 * ((N - 30) ^ 2)) + (244 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((1 + ((-2) * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*(1 + ((-2) * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*(1 + ((-2) * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(1 + ((-2) * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*(1 + ((-2) * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3 := by
    rw [show 4*(1 + ((-2) * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*(1 + ((-2) * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3 = (21124 + (24 * ((N - 30) ^ 2)) + (1424 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(1 + ((-2) * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*(1 + ((-2) * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(1 + ((-2) * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2 := by
    rw [show 6*(1 + ((-2) * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2 = (10206 + (12 * ((N - 30) ^ 2)) + (700 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(1 + ((-2) * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2) = 1 := uniformSgnPos h2
  have h3 : 4*(1 + ((-2) * N)) < 0 := by
    have hp : 0 < (236 + (8 * (N - 30))) := by positivity
    have he : -(4*(1 + ((-2) * N))) = (236 + (8 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*(1 + ((-2) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  right
  have hk : (2 * uTarget N 2 + 1) = (1 + ((-2) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem w28_3 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-1) 0 3 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : ((-1) + ((-2) * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + ((-2) * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*((-1) + ((-2) * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4 < 0 := by
    have hp : 0 < (3239 + (4 * ((N - 30) ^ 2)) + (228 * (N - 30))) := by positivity
    have he : -(((-1) + ((-2) * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + ((-2) * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*((-1) + ((-2) * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4) = (3239 + (4 * ((N - 30) ^ 2)) + (228 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn (((-1) + ((-2) * N))^4 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + ((-2) * N))^2*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*((-1) + ((-2) * N))*2^3 + ((N + 0)*(N + (-1))*(N + 0))*2^4) = (-1) := uniformSgnNeg h0
  have h1 : 4*((-1) + ((-2) * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + ((-2) * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3 < 0 := by
    have hp : 0 < (22564 + (24 * ((N - 30) ^ 2)) + (1472 * (N - 30))) := by positivity
    have he : -(4*((-1) + ((-2) * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + ((-2) * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3) = (22564 + (24 * ((N - 30) ^ 2)) + (1472 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s1 : sgn (4*((-1) + ((-2) * N))^3 - 2*((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*((-1) + ((-2) * N))*2^2 - 2*(N + 0)*(N + (-1))*(N + 0)*2^3) = (-1) := uniformSgnNeg h1
  have h2 : 0 < 6*((-1) + ((-2) * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2 := by
    rw [show 6*((-1) + ((-2) * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2 = (11646 + (12 * ((N - 30) ^ 2)) + (748 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*((-1) + ((-2) * N))^2 - ((N + 0)*(N + (-1))+(N + 0)*(N + 0)+(N + (-1))*(N + 0)+(N + 0))*2^2) = 1 := uniformSgnPos h2
  have h3 : 4*((-1) + ((-2) * N)) < 0 := by
    have hp : 0 < (244 + (8 * (N - 30))) := by positivity
    have he : -(4*((-1) + ((-2) * N))) = (244 + (8 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s3 : sgn (4*((-1) + ((-2) * N))) = (-1) := uniformSgnNeg h3
  unfold RootWitness
  left
  have hk : (2 * uTarget N 3 - 1) = ((-1) + ((-2) * N)) := by norm_num [uTarget] <;> ring
  rw [hk, count_paw_one]
  rw [uniformChangesToScan]
  simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, uniformSgnOne] <;> decide

theorem ex28 (N : Int) (hN : 30 ≤ N) : RootExclusion N 0 (-1) 0 := by
  exact Or.inr ⟨w28_0 N hN, w28_1 N hN, w28_2 N hN, w28_3 N hN⟩

theorem w29_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 1 (-6) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-6))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-6))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (2120816 + (2160 * ((N - 30) ^ 2)) + (135546 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-6))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-6))*(N + 4))*3^4) = (2120816 + (2160 * ((N - 30) ^ 2)) + (135546 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-6))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-6))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-6))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-6))*(N + 4)*3^3 = (97808 + (108 * ((N - 30) ^ 2)) + (6426 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-6))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*3^2 = (22659 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-6))+(N + 1)*(N + 4)+(N + (-6))*(N + 4)+(N + 1))*3^2) = 1 := uniformSgnPos h2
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

theorem ex29 (N : Int) (hN : 30 ≤ N) : RootExclusion N 1 (-6) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w29_0 N hN))))


end Conjecture20.Cert
