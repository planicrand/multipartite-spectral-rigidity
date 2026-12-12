import Conjecture20.UniformProofChunks.Part10

namespace Conjecture20.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem offsets_explicit : offsets = [((-9), 4, 4), ((-8), 3, 4), ((-7), 2, 4), ((-7), 3, 3), ((-6), 1, 4), ((-6), 2, 3), ((-5), 0, 4), ((-5), 1, 3), ((-5), 2, 2), ((-4), (-1), 4), ((-4), 0, 3), ((-4), 1, 2), ((-3), (-2), 4), ((-3), (-1), 3), ((-3), 0, 2), ((-3), 1, 1), ((-2), (-3), 4), ((-2), (-2), 3), ((-2), (-1), 2), ((-2), 0, 1), ((-1), (-4), 4), ((-1), (-3), 3), ((-1), (-2), 2), ((-1), (-1), 1), (0, (-5), 4), (0, (-4), 3), (0, (-3), 2), (0, (-2), 1), (0, (-1), 0), (1, (-6), 4), (1, (-5), 3), (1, (-4), 2), (1, (-3), 1), (1, (-2), 0), (1, (-1), (-1)), (2, (-7), 4), (2, (-6), 3), (2, (-5), 2), (2, (-4), 1), (2, (-3), 0), (2, (-2), (-1)), (3, (-8), 4), (3, (-7), 3), (3, (-6), 2), (3, (-5), 1), (3, (-4), 0), (3, (-3), (-1)), (3, (-2), (-2)), (4, (-9), 4), (4, (-8), 3), (4, (-7), 2), (4, (-6), 1), (4, (-5), 0), (4, (-4), (-1)), (4, (-3), (-2))] := by native_decide

theorem offsets_mem (a b c : Int) (ha : -9 ≤ a ∧ a ≤ 4)
    (hb : -9 ≤ b ∧ b ≤ 4) (hc : -9 ≤ c ∧ c ≤ 4)
    (hs : a+b+c = -1) (hbc : b ≤ c) (hne : (a,b,c) ≠ (-1,0,0)) :
    (a,b,c) ∈ offsets := by
  let i := (a+9).toNat
  let j := (b+9).toNat
  have hi : (i : Int) = a+9 := by dsimp [i]; omega
  have hj : (j : Int) = b+9 := by dsimp [j]; omega
  have hi' : i < 14 := by omega
  have hj' : j < 14 := by omega
  unfold offsets
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi', ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j, List.mem_range.mpr hj', ?_⟩
  have ha' : (i : Int)-9 = a := by omega
  have hb' : (j : Int)-9 = b := by omega
  have hc' : -1-a-b = c := by omega
  simp [ha',hb',hc',hbc,hc.1,hc.2,hne]
  intro ha0 hb0 hc0
  exact hne (by simp [ha0, hb0, hc0])

theorem rootExclusion_of_mem (N a b c : Int) (hN : 30 ≤ N)
    (hm : (a,b,c) ∈ offsets) : RootExclusion N a b c := by
  rw [offsets_explicit] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm

  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54
  · rcases h0 with ⟨rfl,rfl,rfl⟩
    exact ex0 N hN
  · rcases h1 with ⟨rfl,rfl,rfl⟩
    exact ex1 N hN
  · rcases h2 with ⟨rfl,rfl,rfl⟩
    exact ex2 N hN
  · rcases h3 with ⟨rfl,rfl,rfl⟩
    exact ex3 N hN
  · rcases h4 with ⟨rfl,rfl,rfl⟩
    exact ex4 N hN
  · rcases h5 with ⟨rfl,rfl,rfl⟩
    exact ex5 N hN
  · rcases h6 with ⟨rfl,rfl,rfl⟩
    exact ex6 N hN
  · rcases h7 with ⟨rfl,rfl,rfl⟩
    exact ex7 N hN
  · rcases h8 with ⟨rfl,rfl,rfl⟩
    exact ex8 N hN
  · rcases h9 with ⟨rfl,rfl,rfl⟩
    exact ex9 N hN
  · rcases h10 with ⟨rfl,rfl,rfl⟩
    exact ex10 N hN
  · rcases h11 with ⟨rfl,rfl,rfl⟩
    exact ex11 N hN
  · rcases h12 with ⟨rfl,rfl,rfl⟩
    exact ex12 N hN
  · rcases h13 with ⟨rfl,rfl,rfl⟩
    exact ex13 N hN
  · rcases h14 with ⟨rfl,rfl,rfl⟩
    exact ex14 N hN
  · rcases h15 with ⟨rfl,rfl,rfl⟩
    exact ex15 N hN
  · rcases h16 with ⟨rfl,rfl,rfl⟩
    exact ex16 N hN
  · rcases h17 with ⟨rfl,rfl,rfl⟩
    exact ex17 N hN
  · rcases h18 with ⟨rfl,rfl,rfl⟩
    exact ex18 N hN
  · rcases h19 with ⟨rfl,rfl,rfl⟩
    exact ex19 N hN
  · rcases h20 with ⟨rfl,rfl,rfl⟩
    exact ex20 N hN
  · rcases h21 with ⟨rfl,rfl,rfl⟩
    exact ex21 N hN
  · rcases h22 with ⟨rfl,rfl,rfl⟩
    exact ex22 N hN
  · rcases h23 with ⟨rfl,rfl,rfl⟩
    exact ex23 N hN
  · rcases h24 with ⟨rfl,rfl,rfl⟩
    exact ex24 N hN
  · rcases h25 with ⟨rfl,rfl,rfl⟩
    exact ex25 N hN
  · rcases h26 with ⟨rfl,rfl,rfl⟩
    exact ex26 N hN
  · rcases h27 with ⟨rfl,rfl,rfl⟩
    exact ex27 N hN
  · rcases h28 with ⟨rfl,rfl,rfl⟩
    exact ex28 N hN
  · rcases h29 with ⟨rfl,rfl,rfl⟩
    exact ex29 N hN
  · rcases h30 with ⟨rfl,rfl,rfl⟩
    exact ex30 N hN
  · rcases h31 with ⟨rfl,rfl,rfl⟩
    exact ex31 N hN
  · rcases h32 with ⟨rfl,rfl,rfl⟩
    exact ex32 N hN
  · rcases h33 with ⟨rfl,rfl,rfl⟩
    exact ex33 N hN
  · rcases h34 with ⟨rfl,rfl,rfl⟩
    exact ex34 N hN
  · rcases h35 with ⟨rfl,rfl,rfl⟩
    exact ex35 N hN
  · rcases h36 with ⟨rfl,rfl,rfl⟩
    exact ex36 N hN
  · rcases h37 with ⟨rfl,rfl,rfl⟩
    exact ex37 N hN
  · rcases h38 with ⟨rfl,rfl,rfl⟩
    exact ex38 N hN
  · rcases h39 with ⟨rfl,rfl,rfl⟩
    exact ex39 N hN
  · rcases h40 with ⟨rfl,rfl,rfl⟩
    exact ex40 N hN
  · rcases h41 with ⟨rfl,rfl,rfl⟩
    exact ex41 N hN
  · rcases h42 with ⟨rfl,rfl,rfl⟩
    exact ex42 N hN
  · rcases h43 with ⟨rfl,rfl,rfl⟩
    exact ex43 N hN
  · rcases h44 with ⟨rfl,rfl,rfl⟩
    exact ex44 N hN
  · rcases h45 with ⟨rfl,rfl,rfl⟩
    exact ex45 N hN
  · rcases h46 with ⟨rfl,rfl,rfl⟩
    exact ex46 N hN
  · rcases h47 with ⟨rfl,rfl,rfl⟩
    exact ex47 N hN
  · rcases h48 with ⟨rfl,rfl,rfl⟩
    exact ex48 N hN
  · rcases h49 with ⟨rfl,rfl,rfl⟩
    exact ex49 N hN
  · rcases h50 with ⟨rfl,rfl,rfl⟩
    exact ex50 N hN
  · rcases h51 with ⟨rfl,rfl,rfl⟩
    exact ex51 N hN
  · rcases h52 with ⟨rfl,rfl,rfl⟩
    exact ex52 N hN
  · rcases h53 with ⟨rfl,rfl,rfl⟩
    exact ex53 N hN
  · rcases h54 with ⟨rfl,rfl,rfl⟩
    exact ex54 N hN


end Conjecture20.Cert
