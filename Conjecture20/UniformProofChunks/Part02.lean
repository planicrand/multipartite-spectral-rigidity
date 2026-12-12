import Conjecture20.UniformProofChunks.Part01

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w10_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-4) 0 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + 0)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + 0)*(N + 3))*3^4 < 0 := by
    have hp : 0 < (602228 + (621 * ((N - 30) ^ 2)) + (38724 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + 0)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + 0)*(N + 3))*3^4) = (602228 + (621 * ((N - 30) ^ 2)) + (38724 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + 0)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + 0)*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + 0)*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + 0)*(N + 3)*3^3 = (88088 + (108 * ((N - 30) ^ 2)) + (6156 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + 0)*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*3^2 = (22578 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + 0)+(N + (-4))*(N + 3)+(N + 0)*(N + 3)+(N + (-4)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex10 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-4) 0 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w10_0 N hN))))

theorem w11_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-4) 1 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + 1)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + 1)*(N + 2))*3^4 < 0 := by
    have hp : 0 < (490304 + (459 * ((N - 30) ^ 2)) + (30138 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + 1)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + 1)*(N + 2))*3^4) = (490304 + (459 * ((N - 30) ^ 2)) + (30138 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + 1)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + 1)*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + 1)*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + 1)*(N + 2)*3^3 = (88448 + (108 * ((N - 30) ^ 2)) + (6156 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + 1)*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*3^2 = (22560 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + 1)+(N + (-4))*(N + 2)+(N + 1)*(N + 2)+(N + (-4)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex11 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-4) 1 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w11_0 N hN))))

theorem w12_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-3) (-2) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + (-2))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + (-2))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (706520 + (864 * ((N - 30) ^ 2)) + (49470 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + (-2))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + (-2))*(N + 4))*3^4) = (706520 + (864 * ((N - 30) ^ 2)) + (49470 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + (-2))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + (-2))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + (-2))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + (-2))*(N + 4)*3^3 = (88448 + (108 * ((N - 30) ^ 2)) + (6210 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + (-2))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*3^2 = (22587 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + (-2))+(N + (-3))*(N + 4)+(N + (-2))*(N + 4)+(N + (-3)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex12 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-3) (-2) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w12_0 N hN))))

theorem w13_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-3) (-1) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + (-1))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + (-1))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (402545 + (459 * ((N - 30) ^ 2)) + (27195 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + (-1))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + (-1))*(N + 3))*3^4) = (402545 + (459 * ((N - 30) ^ 2)) + (27195 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + (-1))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + (-1))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + (-1))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + (-1))*(N + 3)*3^3 = (89078 + (108 * ((N - 30) ^ 2)) + (6210 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + (-1))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*3^2 = (22542 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + (-1))+(N + (-3))*(N + 3)+(N + (-1))*(N + 3)+(N + (-3)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex13 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-3) (-1) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w13_0 N hN))))

theorem w14_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-3) 0 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + 0)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + 0)*(N + 2))*3^4 < 0 := by
    have hp : 0 < (220160 + (216 * ((N - 30) ^ 2)) + (13830 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + 0)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + 0)*(N + 2))*3^4) = (220160 + (216 * ((N - 30) ^ 2)) + (13830 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-3))*(N + 0)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-3))*(N + 0)*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + 0)*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + 0)*(N + 2)*3^3 = (89456 + (108 * ((N - 30) ^ 2)) + (6210 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*(2 + ((-3) * N))*3^2 - 2*(N + (-3))*(N + 0)*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*3^2 = (22515 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-3))*(N + 0)+(N + (-3))*(N + 2)+(N + 0)*(N + 2)+(N + (-3)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex14 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-3) 0 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w14_0 N hN))))


end Conjecture20.Cert
