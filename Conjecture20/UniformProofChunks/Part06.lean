import Conjecture20.UniformProofChunks.Part05

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w30_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 1 (-5) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-5))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-5))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (1399673 + (1431 * ((N - 30) ^ 2)) + (89619 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-5))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-5))*(N + 3))*3^4) = (1399673 + (1431 * ((N - 30) ^ 2)) + (89619 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-5))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-5))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-5))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-5))*(N + 3)*3^3 = (96998 + (108 * ((N - 30) ^ 2)) + (6426 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-5))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*3^2 = (22578 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-5))+(N + 1)*(N + 3)+(N + (-5))*(N + 3)+(N + 1))*3^2) = 1 := uniformSgnPos h2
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

theorem ex30 (N : Int) (hN : 30 ≤ N) : RootExclusion N 1 (-5) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w30_0 N hN))))

theorem w31_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 1 (-4) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-4))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-4))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (838784 + (864 * ((N - 30) ^ 2)) + (53898 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-4))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-4))*(N + 2))*3^4) = (838784 + (864 * ((N - 30) ^ 2)) + (53898 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-4))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-4))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-4))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-4))*(N + 2)*3^3 = (96368 + (108 * ((N - 30) ^ 2)) + (6426 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-4))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*3^2 = (22515 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-4))+(N + 1)*(N + 2)+(N + (-4))*(N + 2)+(N + 1))*3^2) = 1 := uniformSgnPos h2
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

theorem ex31 (N : Int) (hN : 30 ≤ N) : RootExclusion N 1 (-4) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w31_0 N hN))))

theorem w32_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 1 (-3) 1 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-3))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-3))*(N + 1))*3^4 < 0 := by
    have hp : 0 < (438149 + (459 * ((N - 30) ^ 2)) + (28383 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-3))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-3))*(N + 1))*3^4) = (438149 + (459 * ((N - 30) ^ 2)) + (28383 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-3))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-3))*(N + 1))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-3))*(N + 1)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-3))*(N + 1)*3^3 = (95918 + (108 * ((N - 30) ^ 2)) + (6426 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-3))*(N + 1)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*3^2 = (22470 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-3))+(N + 1)*(N + 1)+(N + (-3))*(N + 1)+(N + 1))*3^2) = 1 := uniformSgnPos h2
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

theorem ex32 (N : Int) (hN : 30 ≤ N) : RootExclusion N 1 (-3) 1 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w32_0 N hN))))

theorem w33_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 1 (-2) 0 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-2))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-2))*(N + 0))*3^4 < 0 := by
    have hp : 0 < (197768 + (216 * ((N - 30) ^ 2)) + (13074 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-2))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-2))*(N + 0))*3^4) = (197768 + (216 * ((N - 30) ^ 2)) + (13074 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-2))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-2))*(N + 0))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-2))*(N + 0)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-2))*(N + 0)*3^3 = (95648 + (108 * ((N - 30) ^ 2)) + (6426 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-2))*(N + 0)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*3^2 = (22443 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-2))+(N + 1)*(N + 0)+(N + (-2))*(N + 0)+(N + 1))*3^2) = 1 := uniformSgnPos h2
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

theorem ex33 (N : Int) (hN : 30 ≤ N) : RootExclusion N 1 (-2) 0 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w33_0 N hN))))

theorem w34_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 1 (-1) (-1) 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-1))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-1))*(N + (-1)))*3^4 < 0 := by
    have hp : 0 < (117641 + (135 * ((N - 30) ^ 2)) + (7971 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-1))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-1))*(N + (-1)))*3^4) = (117641 + (135 * ((N - 30) ^ 2)) + (7971 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*(2 + ((-3) * N))^2*3^2 - 2*(N + 1)*(N + (-1))*(N + (-1))*(2 + ((-3) * N))*3^3 + ((N + 1)*(N + (-1))*(N + (-1)))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-1))*(N + (-1))*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-1))*(N + (-1))*3^3 = (95558 + (108 * ((N - 30) ^ 2)) + (6426 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*(2 + ((-3) * N))*3^2 - 2*(N + 1)*(N + (-1))*(N + (-1))*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*3^2 = (22434 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 1)*(N + (-1))+(N + 1)*(N + (-1))+(N + (-1))*(N + (-1))+(N + 1))*3^2) = 1 := uniformSgnPos h2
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

theorem ex34 (N : Int) (hN : 30 ≤ N) : RootExclusion N 1 (-1) (-1) := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w34_0 N hN))))


end Conjecture20.Cert
