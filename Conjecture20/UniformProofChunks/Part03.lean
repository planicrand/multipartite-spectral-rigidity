import Conjecture20.UniformProofChunks.Part02

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w15_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-3) 1 1 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + 1)*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + 1)*(N + 1))*3^4 < 0 := by
    have hp : 0 < (159365 + (135 * ((N - 30) ^ 2)) + (9375 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + 1)*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + 1)*(N + 1))*3^4) = (159365 + (135 * ((N - 30) ^ 2)) + (9375 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + 1)*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + 1)*(N + 1))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + 1)*(N + 1)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + 1)*(N + 1)*3^3 = (89582 + (108 * ((N - 30) ^ 2)) + (6210 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + 1)*(N + 1)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*3^2 = (22506 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + 1)+(N + (-3))*(N + 1)+(N + 1)*(N + 1)+(N + (-3)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex15 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-3) 1 1 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w15_0 N hN))))

theorem w16_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) (-3) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-3))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-3))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (776216 + (945 * ((N - 30) ^ 2)) + (54222 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-3))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-3))*(N + 4))*3^4) = (776216 + (945 * ((N - 30) ^ 2)) + (54222 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-3))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-3))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-3))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-3))*(N + 4)*3^3 = (90032 + (108 * ((N - 30) ^ 2)) + (6264 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-3))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*3^2 = (22578 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-3))+(N + (-2))*(N + 4)+(N + (-3))*(N + 4)+(N + (-2)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex16 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-2) (-3) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w16_0 N hN))))

theorem w17_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) (-2) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-2))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-2))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (382448 + (459 * ((N - 30) ^ 2)) + (26520 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-2))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-2))*(N + 3))*3^4) = (382448 + (459 * ((N - 30) ^ 2)) + (26520 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-2))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-2))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-2))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-2))*(N + 3)*3^3 = (90464 + (108 * ((N - 30) ^ 2)) + (6264 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-2))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*3^2 = (22524 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-2))+(N + (-2))*(N + 3)+(N + (-2))*(N + 3)+(N + (-2)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex17 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-2) (-2) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w17_0 N hN))))

theorem w18_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) (-1) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-1))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-1))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (119936 + (135 * ((N - 30) ^ 2)) + (8052 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-1))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-1))*(N + 2))*3^4) = (119936 + (135 * ((N - 30) ^ 2)) + (8052 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-2))*(N + (-1))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-2))*(N + (-1))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-1))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-1))*(N + 2)*3^3 = (90752 + (108 * ((N - 30) ^ 2)) + (6264 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*(2 + ((-3) * N))*3^2 - 2*(N + (-2))*(N + (-1))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*3^2 = (22488 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-2))*(N + (-1))+(N + (-2))*(N + 2)+(N + (-1))*(N + 2)+(N + (-2)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex18 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-2) (-1) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w18_0 N hN))))

theorem w19_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) 0 1 0 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : 0 < ((-1) + (4 * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + (4 * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*((-1) + (4 * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4 := by
    rw [show ((-1) + (4 * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + (4 * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*((-1) + (4 * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4 = (357497 + (404 * ((N - 30) ^ 2)) + (24036 * (N - 30))) by ring]
    positivity
  have s0 : sgn (((-1) + (4 * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + (4 * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*((-1) + (4 * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4) = 1 := uniformSgnPos h0
  have h1 : 0 < 4*((-1) + (4 * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + (4 * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3 := by
    rw [show 4*((-1) + (4 * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + (4 * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3 = (3785964 + (144 * ((N - 30) ^ 3)) + (12840 * ((N - 30) ^ 2)) + (381800 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*((-1) + (4 * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + (4 * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*((-1) + (4 * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2 := by
    rw [show 6*((-1) + (4 * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2 = (74302 + (84 * ((N - 30) ^ 2)) + (4996 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*((-1) + (4 * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2) = 1 := uniformSgnPos h2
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

theorem w19_1 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) 0 1 1 2 5 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : 0 < 2^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2*5^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2*5^3 + ((N + (-2))*(N + 0)*(N + 1))*5^4 := by
    rw [show 2^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2*5^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2*5^3 + ((N + (-2))*(N + 0)*(N + 1))*5^4 = (2988416 + (125 * ((N - 30) ^ 3)) + (10825 * ((N - 30) ^ 2)) + (311850 * (N - 30))) by ring]
    positivity
  have s0 : sgn (2^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2*5^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2*5^3 + ((N + (-2))*(N + 0)*(N + 1))*5^4) = 1 := uniformSgnPos h0
  have h1 : 4*2^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2*5^2 - 2*(N + (-2))*(N + 0)*(N + 1)*5^3 < 0 := by
    have hp : 0 < (6776568 + (250 * ((N - 30) ^ 3)) + (22550 * ((N - 30) ^ 2)) + (677400 * (N - 30))) := by positivity
    have he : -(4*2^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2*5^2 - 2*(N + (-2))*(N + 0)*(N + 1)*5^3) = (6776568 + (250 * ((N - 30) ^ 3)) + (22550 * ((N - 30) ^ 2)) + (677400 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s1 : sgn (4*2^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2*5^2 - 2*(N + (-2))*(N + 0)*(N + 1)*5^3) = (-1) := uniformSgnNeg h1
  have h2 : 6*2^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*5^2 < 0 := by
    have hp : 0 < (66626 + (75 * ((N - 30) ^ 2)) + (4475 * (N - 30))) := by positivity
    have he : -(6*2^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*5^2) = (66626 + (75 * ((N - 30) ^ 2)) + (4475 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s2 : sgn (6*2^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*5^2) = (-1) := uniformSgnNeg h2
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

theorem w19_2 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) 0 1 2 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (1 + ((-2) * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*(1 + ((-2) * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*(1 + ((-2) * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4 < 0 := by
    have hp : 0 < (5623 + (4 * ((N - 30) ^ 2)) + (308 * (N - 30))) := by positivity
    have he : -((1 + ((-2) * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*(1 + ((-2) * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*(1 + ((-2) * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4) = (5623 + (4 * ((N - 30) ^ 2)) + (308 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((1 + ((-2) * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*(1 + ((-2) * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*(1 + ((-2) * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(1 + ((-2) * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*(1 + ((-2) * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3 := by
    rw [show 4*(1 + ((-2) * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*(1 + ((-2) * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3 = (20196 + (24 * ((N - 30) ^ 2)) + (1392 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(1 + ((-2) * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*(1 + ((-2) * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(1 + ((-2) * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2 := by
    rw [show 6*(1 + ((-2) * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2 = (10222 + (12 * ((N - 30) ^ 2)) + (700 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(1 + ((-2) * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2) = 1 := uniformSgnPos h2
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

theorem w19_3 (N : Int) (hN : 30 ≤ N) : RootWitness N (-2) 0 1 3 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : ((-1) + ((-2) * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + ((-2) * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*((-1) + ((-2) * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4 < 0 := by
    have hp : 0 < (3223 + (4 * ((N - 30) ^ 2)) + (228 * (N - 30))) := by positivity
    have he : -(((-1) + ((-2) * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + ((-2) * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*((-1) + ((-2) * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4) = (3223 + (4 * ((N - 30) ^ 2)) + (228 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn (((-1) + ((-2) * N))^4 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + ((-2) * N))^2*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*((-1) + ((-2) * N))*2^3 + ((N + (-2))*(N + 0)*(N + 1))*2^4) = (-1) := uniformSgnNeg h0
  have h1 : 4*((-1) + ((-2) * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + ((-2) * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3 < 0 := by
    have hp : 0 < (23556 + (24 * ((N - 30) ^ 2)) + (1504 * (N - 30))) := by positivity
    have he : -(4*((-1) + ((-2) * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + ((-2) * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3) = (23556 + (24 * ((N - 30) ^ 2)) + (1504 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s1 : sgn (4*((-1) + ((-2) * N))^3 - 2*((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*((-1) + ((-2) * N))*2^2 - 2*(N + (-2))*(N + 0)*(N + 1)*2^3) = (-1) := uniformSgnNeg h1
  have h2 : 0 < 6*((-1) + ((-2) * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2 := by
    rw [show 6*((-1) + ((-2) * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2 = (11662 + (12 * ((N - 30) ^ 2)) + (748 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*((-1) + ((-2) * N))^2 - ((N + (-2))*(N + 0)+(N + (-2))*(N + 1)+(N + 0)*(N + 1)+(N + (-2)))*2^2) = 1 := uniformSgnPos h2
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

theorem ex19 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-2) 0 1 := by
  exact Or.inr ⟨w19_0 N hN, w19_1 N hN, w19_2 N hN, w19_3 N hN⟩


end Conjecture20.Cert
