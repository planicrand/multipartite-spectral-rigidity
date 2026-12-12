import Conjecture20.UniformProofChunks.Part07

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w40_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 2 (-2) (-1) 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-2))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-2))*(N + (-1)))*3^4 < 0 := by
    have hp : 0 < (398720 + (459 * ((N - 30) ^ 2)) + (27060 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-2))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-2))*(N + (-1)))*3^4) = (398720 + (459 * ((N - 30) ^ 2)) + (27060 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-2))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-2))*(N + (-1)))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-2))*(N + (-1))*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-2))*(N + (-1))*3^3 = (97088 + (108 * ((N - 30) ^ 2)) + (6480 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-2))*(N + (-1))*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*3^2 = (22452 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-2))+(N + 2)*(N + (-1))+(N + (-2))*(N + (-1))+(N + 2))*3^2) = 1 := uniformSgnPos h2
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

theorem ex40 (N : Int) (hN : 30 ≤ N) : RootExclusion N 2 (-2) (-1) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w40_0 N hN))))

theorem w41_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-8) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-8))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-8))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (3963476 + (3780 * ((N - 30) ^ 2)) + (245652 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-8))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-8))*(N + 4))*3^4) = (3963476 + (3780 * ((N - 30) ^ 2)) + (245652 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-8))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-8))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-8))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-8))*(N + 4)*3^3 = (105512 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-8))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*3^2 = (22803 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-8))+(N + 3)*(N + 4)+(N + (-8))*(N + 4)+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex41 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-8) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w41_0 N hN))))

theorem w42_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-7) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-7))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-7))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (2975753 + (2889 * ((N - 30) ^ 2)) + (185955 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-7))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-7))*(N + 3))*3^4) = (2975753 + (2889 * ((N - 30) ^ 2)) + (185955 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-7))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-7))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-7))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-7))*(N + 3)*3^3 = (103334 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-7))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*3^2 = (22704 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-7))+(N + 3)*(N + 3)+(N + (-7))*(N + 3)+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex42 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-7) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w42_0 N hN))))

theorem w43_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-6) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-6))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-6))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (2167616 + (2160 * ((N - 30) ^ 2)) + (137112 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-6))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-6))*(N + 2))*3^4) = (2167616 + (2160 * ((N - 30) ^ 2)) + (137112 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-6))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-6))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-6))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-6))*(N + 2)*3^3 = (101552 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-6))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*3^2 = (22623 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-6))+(N + 3)*(N + 2)+(N + (-6))*(N + 2)+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex43 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-6) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w43_0 N hN))))

theorem w44_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 3 (-5) 1 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-5))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-5))*(N + 1))*3^4 < 0 := by
    have hp : 0 < (1539065 + (1593 * ((N - 30) ^ 2)) + (99123 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-5))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-5))*(N + 1))*3^4) = (1539065 + (1593 * ((N - 30) ^ 2)) + (99123 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*(2 + ((-3) * N))^2*3^2 - 2*(N + 3)*(N + (-5))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 3)*(N + (-5))*(N + 1))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-5))*(N + 1)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-5))*(N + 1)*3^3 = (100166 + (108 * ((N - 30) ^ 2)) + (6534 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*(2 + ((-3) * N))*3^2 - 2*(N + 3)*(N + (-5))*(N + 1)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*3^2 = (22560 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 3)*(N + (-5))+(N + 3)*(N + 1)+(N + (-5))*(N + 1)+(N + 3))*3^2) = 1 := uniformSgnPos h2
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

theorem ex44 (N : Int) (hN : 30 ≤ N) : RootExclusion N 3 (-5) 1 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w44_0 N hN))))


end Conjecture20.Cert
