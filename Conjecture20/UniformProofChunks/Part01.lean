import Conjecture20.UniformProofChunks.Part00

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w5_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-6) 2 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-6))*(N + 2)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-6))*(N + 2)*(N + 3))*3^4 < 0 := by
    have hp : 0 < (1540352 + (1431 * ((N - 30) ^ 2)) + (94344 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-6))*(N + 2)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-6))*(N + 2)*(N + 3))*3^4) = (1540352 + (1431 * ((N - 30) ^ 2)) + (94344 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-6))*(N + 2)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-6))*(N + 2)*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*(2 + ((-3) * N))*3^2 - 2*(N + (-6))*(N + 2)*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*(2 + ((-3) * N))*3^2 - 2*(N + (-6))*(N + 2)*(N + 3)*3^3 = (87296 + (108 * ((N - 30) ^ 2)) + (6048 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*(2 + ((-3) * N))*3^2 - 2*(N + (-6))*(N + 2)*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*3^2 = (22704 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-6))*(N + 2)+(N + (-6))*(N + 3)+(N + 2)*(N + 3)+(N + (-6)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex5 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-6) 2 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w5_0 N hN))))

theorem w6_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-5) 0 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 0)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 0)*(N + 4))*3^4 < 0 := by
    have hp : 0 < (1134884 + (1188 * ((N - 30) ^ 2)) + (73500 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 0)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 0)*(N + 4))*3^4) = (1134884 + (1188 * ((N - 30) ^ 2)) + (73500 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 0)*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 0)*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 0)*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 0)*(N + 4)*3^3 = (86792 + (108 * ((N - 30) ^ 2)) + (6102 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 0)*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*3^2 = (22659 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 0)+(N + (-5))*(N + 4)+(N + 0)*(N + 4)+(N + (-5)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex6 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-5) 0 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w6_0 N hN))))

theorem w7_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-5) 1 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 1)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 1)*(N + 3))*3^4 < 0 := by
    have hp : 0 < (981497 + (945 * ((N - 30) ^ 2)) + (61107 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 1)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 1)*(N + 3))*3^4) = (981497 + (945 * ((N - 30) ^ 2)) + (61107 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 1)*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 1)*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 1)*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 1)*(N + 3)*3^3 = (87494 + (108 * ((N - 30) ^ 2)) + (6102 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 1)*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*3^2 = (22632 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 1)+(N + (-5))*(N + 3)+(N + 1)*(N + 3)+(N + (-5)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex7 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-5) 1 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w7_0 N hN))))

theorem w8_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-5) 2 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 2)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 2)*(N + 2))*3^4 < 0 := by
    have hp : 0 < (930368 + (864 * ((N - 30) ^ 2)) + (56976 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 2)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 2)*(N + 2))*3^4) = (930368 + (864 * ((N - 30) ^ 2)) + (56976 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-5))*(N + 2)*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + (-5))*(N + 2)*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 2)*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 2)*(N + 2)*3^3 = (87728 + (108 * ((N - 30) ^ 2)) + (6102 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*(2 + ((-3) * N))*3^2 - 2*(N + (-5))*(N + 2)*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*3^2 = (22623 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-5))*(N + 2)+(N + (-5))*(N + 2)+(N + 2)*(N + 2)+(N + (-5)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex8 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-5) 2 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w8_0 N hN))))

theorem w9_0 (N : Int) (hN : 30 ≤ N) : RootWitness N (-4) (-1) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + (-1))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + (-1))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (826076 + (945 * ((N - 30) ^ 2)) + (55896 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + (-1))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + (-1))*(N + 4))*3^4) = (826076 + (945 * ((N - 30) ^ 2)) + (55896 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*(2 + ((-3) * N))^2*3^2 - 2*(N + (-4))*(N + (-1))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + (-4))*(N + (-1))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + (-1))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + (-1))*(N + 4)*3^3 = (87368 + (108 * ((N - 30) ^ 2)) + (6156 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*(2 + ((-3) * N))*3^2 - 2*(N + (-4))*(N + (-1))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*3^2 = (22614 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + (-4))*(N + (-1))+(N + (-4))*(N + 4)+(N + (-1))*(N + 4)+(N + (-4)))*3^2) = 1 := uniformSgnPos h2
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

theorem ex9 (N : Int) (hN : 30 ≤ N) : RootExclusion N (-4) (-1) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w9_0 N hN))))


end Conjecture20.Cert
