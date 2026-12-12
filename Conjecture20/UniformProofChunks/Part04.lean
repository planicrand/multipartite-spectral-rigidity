import Conjecture20.UniformProofChunks.Part03

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w20_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-4) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-4))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-4))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (1035164 + (1188 * ((N - 30) ^ 2)) + (70152 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-4))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-4))*(N + 4))*3^4) = (1035164 + (1188 * ((N - 30) ^ 2)) + (70152 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-4))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-4))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-4))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-4))*(N + 4)*3^3 = (92120 + (108 * ((N - 30) ^ 2)) + (6318 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-4))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*3^2 = (22587 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-4))+(N + (-1))*(N + 4)+(N + (-4))*(N + 4)+(N + (-1)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex20 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-1) (-4) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w20_0 N hN))))

theorem w21_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-3) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-3))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-3))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (541937 + (621 * ((N - 30) ^ 2)) + (36699 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-3))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-3))*(N + 3))*3^4) = (541937 + (621 * ((N - 30) ^ 2)) + (36699 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-3))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-3))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-3))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-3))*(N + 3)*3^3 = (92246 + (108 * ((N - 30) ^ 2)) + (6318 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-3))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*3^2 = (22524 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-3))+(N + (-1))*(N + 3)+(N + (-3))*(N + 3)+(N + (-1)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex21 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-1) (-3) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w21_0 N hN))))

theorem w22_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-2) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-2))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-2))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (189632 + (216 * ((N - 30) ^ 2)) + (12804 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-2))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-2))*(N + 2))*3^4) = (189632 + (216 * ((N - 30) ^ 2)) + (12804 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-1))*(N + (-2))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-1))*(N + (-2))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-2))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-2))*(N + 2)*3^3 = (92336 + (108 * ((N - 30) ^ 2)) + (6318 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*(2 + ((-3) * N))*3^2 - 2*(N + (-1))*(N + (-2))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*3^2 = (22479 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-1))*(N + (-2))+(N + (-1))*(N + 2)+(N + (-2))*(N + 2)+(N + (-1)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex22 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-1) (-2) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w22_0 N hN))))

theorem w23_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-1) 1 0 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : 0 < ((-1) + (4 * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + (4 * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*((-1) + (4 * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4 := by
    rw [show ((-1) + (4 * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + (4 * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*((-1) + (4 * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4 = (185681 + (212 * ((N - 30) ^ 2)) + (12548 * (N - 30))) by ring]
    positivity
  have s0 : sgn (((-1) + (4 * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + (4 * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*((-1) + (4 * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4) = 1 := uniformSgnPos h0
  have h1 : 0 < 4*((-1) + (4 * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + (4 * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3 := by
    rw [show 4*((-1) + (4 * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + (4 * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3 = (3783564 + (144 * ((N - 30) ^ 3)) + (12840 * ((N - 30) ^ 2)) + (381720 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*((-1) + (4 * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + (4 * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*((-1) + (4 * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2 := by
    rw [show 6*((-1) + (4 * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2 = (74294 + (84 * ((N - 30) ^ 2)) + (4996 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*((-1) + (4 * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2) = 1 := uniformSgnPos h2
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

theorem w23_1 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-1) 1 1 2 5 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : 0 < 2^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2*5^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2*5^3 + ((N + (-1))*(N + (-1))*(N + 1))*5^4 := by
    rw [show 2^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2*5^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2*5^3 + ((N + (-1))*(N + (-1))*(N + 1))*5^4 = (2992091 + (125 * ((N - 30) ^ 3)) + (10825 * ((N - 30) ^ 2)) + (311975 * (N - 30))) by ring]
    positivity
  have s0 : sgn (2^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2*5^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2*5^3 + ((N + (-1))*(N + (-1))*(N + 1))*5^4) = 1 := uniformSgnPos h0
  have h1 : 4*2^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2*5^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*5^3 < 0 := by
    have hp : 0 < (6784518 + (250 * ((N - 30) ^ 3)) + (22550 * ((N - 30) ^ 2)) + (677650 * (N - 30))) := by positivity
    have he : -(4*2^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2*5^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*5^3) = (6784518 + (250 * ((N - 30) ^ 3)) + (22550 * ((N - 30) ^ 2)) + (677650 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s1 : sgn (4*2^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2*5^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*5^3) = (-1) := uniformSgnNeg h1
  have h2 : 6*2^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*5^2 < 0 := by
    have hp : 0 < (66676 + (75 * ((N - 30) ^ 2)) + (4475 * (N - 30))) := by positivity
    have he : -(6*2^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*5^2) = (66676 + (75 * ((N - 30) ^ 2)) + (4475 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s2 : sgn (6*2^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*5^2) = (-1) := uniformSgnNeg h2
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

theorem w23_2 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-1) 1 2 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (1 + ((-2) * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*(1 + ((-2) * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*(1 + ((-2) * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4 < 0 := by
    have hp : 0 < (3711 + (4 * ((N - 30) ^ 2)) + (244 * (N - 30))) := by positivity
    have he : -((1 + ((-2) * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*(1 + ((-2) * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*(1 + ((-2) * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4) = (3711 + (4 * ((N - 30) ^ 2)) + (244 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((1 + ((-2) * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*(1 + ((-2) * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*(1 + ((-2) * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(1 + ((-2) * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*(1 + ((-2) * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3 := by
    rw [show 4*(1 + ((-2) * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*(1 + ((-2) * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3 = (20644 + (24 * ((N - 30) ^ 2)) + (1408 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(1 + ((-2) * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*(1 + ((-2) * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(1 + ((-2) * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2 := by
    rw [show 6*(1 + ((-2) * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2 = (10214 + (12 * ((N - 30) ^ 2)) + (700 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(1 + ((-2) * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2) = 1 := uniformSgnPos h2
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

theorem w23_3 (N : Int) (hN : 30 ≤ N) : RootWitness N (-1) (-1) 1 3 1 2 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : ((-1) + ((-2) * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + ((-2) * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*((-1) + ((-2) * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4 < 0 := by
    have hp : 0 < (2239 + (4 * ((N - 30) ^ 2)) + (196 * (N - 30))) := by positivity
    have he : -(((-1) + ((-2) * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + ((-2) * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*((-1) + ((-2) * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4) = (2239 + (4 * ((N - 30) ^ 2)) + (196 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn (((-1) + ((-2) * N))^4 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + ((-2) * N))^2*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*((-1) + ((-2) * N))*2^3 + ((N + (-1))*(N + (-1))*(N + 1))*2^4) = (-1) := uniformSgnNeg h0
  have h1 : 4*((-1) + ((-2) * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + ((-2) * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3 < 0 := by
    have hp : 0 < (23076 + (24 * ((N - 30) ^ 2)) + (1488 * (N - 30))) := by positivity
    have he : -(4*((-1) + ((-2) * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + ((-2) * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3) = (23076 + (24 * ((N - 30) ^ 2)) + (1488 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s1 : sgn (4*((-1) + ((-2) * N))^3 - 2*((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*((-1) + ((-2) * N))*2^2 - 2*(N + (-1))*(N + (-1))*(N + 1)*2^3) = (-1) := uniformSgnNeg h1
  have h2 : 0 < 6*((-1) + ((-2) * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2 := by
    rw [show 6*((-1) + ((-2) * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2 = (11654 + (12 * ((N - 30) ^ 2)) + (748 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*((-1) + ((-2) * N))^2 - ((N + (-1))*(N + (-1))+(N + (-1))*(N + 1)+(N + (-1))*(N + 1)+(N + (-1)))*2^2) = 1 := uniformSgnPos h2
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

theorem ex23 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-1) (-1) 1 := by
  exact Or.inr ⟨w23_0 N hN, w23_1 N hN, w23_2 N hN, w23_3 N hN⟩

theorem w24_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 0 (-5) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-5))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-5))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (1483364 + (1593 * ((N - 30) ^ 2)) + (97260 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-5))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-5))*(N + 4))*3^4) = (1483364 + (1593 * ((N - 30) ^ 2)) + (97260 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*(2 + ((-3) * N))^2*3^2 - 2*(N + 0)*(N + (-5))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 0)*(N + (-5))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-5))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-5))*(N + 4)*3^3 = (94712 + (108 * ((N - 30) ^ 2)) + (6372 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*(2 + ((-3) * N))*3^2 - 2*(N + 0)*(N + (-5))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*3^2 = (22614 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 0)*(N + (-5))+(N + 0)*(N + 4)+(N + (-5))*(N + 4)+(N + 0))*3^2) = 1 := uniformSgnPos h2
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

theorem ex24 (N : Int) (hN : 30 ≤ N) : RootExclusion N 0 (-5) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w24_0 N hN))))


end Conjecture20.Cert
