import Conjecture20.UniformProofChunks.Part06

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem w35_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 2 (-7) 4 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-7))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-7))*(N + 4))*3^4 < 0 := by
    have hp : 0 < (2947520 + (2889 * ((N - 30) ^ 2)) + (185010 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-7))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-7))*(N + 4))*3^4) = (2947520 + (2889 * ((N - 30) ^ 2)) + (185010 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-7))*(N + 4)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-7))*(N + 4))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-7))*(N + 4)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-7))*(N + 4)*3^3 = (101408 + (108 * ((N - 30) ^ 2)) + (6480 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-7))*(N + 4)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*3^2 = (22722 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-7))+(N + 2)*(N + 4)+(N + (-7))*(N + 4)+(N + 2))*3^2) = 1 := uniformSgnPos h2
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

theorem ex35 (N : Int) (hN : 30 ≤ N) : RootExclusion N 2 (-7) 4 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w35_0 N hN))))

theorem w36_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 2 (-6) 3 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-6))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-6))*(N + 3))*3^4 < 0 := by
    have hp : 0 < (2097920 + (2079 * ((N - 30) ^ 2)) + (132360 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-6))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-6))*(N + 3))*3^4) = (2097920 + (2079 * ((N - 30) ^ 2)) + (132360 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-6))*(N + 3)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-6))*(N + 3))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-6))*(N + 3)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-6))*(N + 3)*3^3 = (99968 + (108 * ((N - 30) ^ 2)) + (6480 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-6))*(N + 3)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*3^2 = (22632 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-6))+(N + 2)*(N + 3)+(N + (-6))*(N + 3)+(N + 2))*3^2) = 1 := uniformSgnPos h2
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

theorem ex36 (N : Int) (hN : 30 ≤ N) : RootExclusion N 2 (-6) 3 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w36_0 N hN))))

theorem w37_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 2 (-5) 2 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-5))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-5))*(N + 2))*3^4 < 0 := by
    have hp : 0 < (1418240 + (1431 * ((N - 30) ^ 2)) + (90240 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-5))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-5))*(N + 2))*3^4) = (1418240 + (1431 * ((N - 30) ^ 2)) + (90240 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-5))*(N + 2)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-5))*(N + 2))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-5))*(N + 2)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-5))*(N + 2)*3^3 = (98816 + (108 * ((N - 30) ^ 2)) + (6480 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-5))*(N + 2)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*3^2 = (22560 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-5))+(N + 2)*(N + 2)+(N + (-5))*(N + 2)+(N + 2))*3^2) = 1 := uniformSgnPos h2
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

theorem ex37 (N : Int) (hN : 30 ≤ N) : RootExclusion N 2 (-5) 2 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w37_0 N hN))))

theorem w38_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 2 (-4) 1 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-4))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-4))*(N + 1))*3^4 < 0 := by
    have hp : 0 < (908480 + (945 * ((N - 30) ^ 2)) + (58650 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-4))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-4))*(N + 1))*3^4) = (908480 + (945 * ((N - 30) ^ 2)) + (58650 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-4))*(N + 1)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-4))*(N + 1))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-4))*(N + 1)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-4))*(N + 1)*3^3 = (97952 + (108 * ((N - 30) ^ 2)) + (6480 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-4))*(N + 1)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*3^2 = (22506 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-4))+(N + 2)*(N + 1)+(N + (-4))*(N + 1)+(N + 2))*3^2) = 1 := uniformSgnPos h2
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

theorem ex38 (N : Int) (hN : 30 ≤ N) : RootExclusion N 2 (-4) 1 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w38_0 N hN))))

theorem w39_0 (N : Int) (hN : 30 ≤ N) : RootWitness N 2 (-3) 0 2 2 3 := by
  have ht : 0 ≤ N - 30 := by omega
  have h0 : (2 + ((-3) * N))^4 - ((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-3))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-3))*(N + 0))*3^4 < 0 := by
    have hp : 0 < (568640 + (621 * ((N - 30) ^ 2)) + (37590 * (N - 30))) := by positivity
    have he : -((2 + ((-3) * N))^4 - ((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-3))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-3))*(N + 0))*3^4) = (568640 + (621 * ((N - 30) ^ 2)) + (37590 * (N - 30))) := by ring
    rw [← he] at hp
    exact neg_pos.mp hp
  have s0 : sgn ((2 + ((-3) * N))^4 - ((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*(2 + ((-3) * N))^2*3^2 - 2*(N + 2)*(N + (-3))*(N + 0)*(2 + ((-3) * N))*3^3 + ((N + 2)*(N + (-3))*(N + 0))*3^4) = (-1) := uniformSgnNeg h0
  have h1 : 0 < 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-3))*(N + 0)*3^3 := by
    rw [show 4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-3))*(N + 0)*3^3 = (97376 + (108 * ((N - 30) ^ 2)) + (6480 * (N - 30))) by ring]
    positivity
  have s1 : sgn (4*(2 + ((-3) * N))^3 - 2*((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*(2 + ((-3) * N))*3^2 - 2*(N + 2)*(N + (-3))*(N + 0)*3^3) = 1 := uniformSgnPos h1
  have h2 : 0 < 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*3^2 := by
    rw [show 6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*3^2 = (22470 + (27 * ((N - 30) ^ 2)) + (1557 * (N - 30))) by ring]
    positivity
  have s2 : sgn (6*(2 + ((-3) * N))^2 - ((N + 2)*(N + (-3))+(N + 2)*(N + 0)+(N + (-3))*(N + 0)+(N + 2))*3^2) = 1 := uniformSgnPos h2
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

theorem ex39 (N : Int) (hN : 30 ≤ N) : RootExclusion N 2 (-3) 0 := by
  exact Or.inl (Or.inr (Or.inr (Or.inl (w39_0 N hN))))


end Conjecture20.Cert
