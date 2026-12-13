import UnifiedSpectralRigidityLean.V05.JointCenteredIncidence
import MultipartiteRigidityLean.CorePair
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix
noncomputable section

private def vertexUnit {I : Type} [DecidableEq I] (x : I) : I→ℝ := fun v => if v=x then 1 else 0

private theorem core_vertex_dot {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I→Option (Fin r)) (x : I) (hx : lab x=none) (v : I→ℝ) (hv : SupportedOnCore lab v) :
    v⬝ᵥvertexUnit x=0 := by
  simp [dotProduct,vertexUnit,mul_ite,hv x hx]

private theorem vertexUnit_norm {I : Type} [Fintype I] [DecidableEq I] (x : I) :
    (vertexUnit x)⬝ᵥ(vertexUnit x)=1 := by
  simp [dotProduct,vertexUnit,ite_mul,mul_ite]

private theorem core_vertex_form {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (hG : IsSimple G) (lab : I→Option (Fin r)) (x : I)
    (v : I→ℝ) (hv : SupportedOnCore lab v) :
    v⬝ᵥ(matrix G*ᵥvertexUnit x)=v⬝ᵥ(coreAdjVector G lab x) := by
  have hpoint (i : I) : (matrix G*ᵥvertexUnit x) i=matrix G x i := by
    simp [Matrix.mulVec,dotProduct,vertexUnit,mul_ite,matrix,hG.1 i x]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [hpoint]
  by_cases hi : lab i=none <;> simp [coreAdjVector,hi,hv i]

private theorem vertexUnit_form {I : Type} [Fintype I] [DecidableEq I]
    (G : Adj I) (hG : IsSimple G) (x : I) :
    (vertexUnit x)⬝ᵥ(matrix G*ᵥvertexUnit x)=0 := by
  have hu : (matrix G*ᵥvertexUnit x) x=0 := by
    simp [Matrix.mulVec,dotProduct,vertexUnit,mul_ite]
    simp [matrix,hG.2]
  simpa [dotProduct,vertexUnit,ite_mul] using hu

private theorem graph_bilinear_symm {I : Type} [Fintype I] [DecidableEq I]
    (G : Adj I) (hG : IsSimple G) (u v : I→ℝ) :
    u⬝ᵥ(matrix G*ᵥv)=v⬝ᵥ(matrix G*ᵥu) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [show matrix G j i=matrix G i j by simp [matrix,hG.1 i j]]
  ring

private theorem compression_entry {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I I ℝ) (V : Matrix I J ℝ) (i j : J) :
    (Vᵀ*M*V) i j=(fun v => V v i)⬝ᵥ(M*ᵥ(fun v => V v j)) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem shift_form {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (D : ℝ) (u v : I→ℝ) :
    u⬝ᵥ((A-D • 1)*ᵥv)=u⬝ᵥ(A*ᵥv)-D*(u⬝ᵥv) := by
  have he : (A-D • 1)*ᵥv=fun i => (A*ᵥv) i-D*v i := by
    funext i
    simp [Matrix.mulVec,dotProduct,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_mul,
      Matrix.one_apply,Finset.sum_sub_distrib,← Finset.mul_sum,ite_mul,mul_ite]
  rw [he]
  unfold dotProduct
  simp_rw [mul_sub,Finset.sum_sub_distrib,show ∀ i, u i*(D*v i)=D*(u i*v i) by intro i; ring,← Finset.mul_sum]

/-- The actual graph-level minority estimate, assuming a sufficiently dense
complete multipartite core. No bound on the number of parts occurs. -/
theorem joint_minority_graph {N r : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) {D : ℝ} (hD : 0<D)
    (hE : exceptionalEnergy r xs≤D^2)
    (lab : Fin N→Option (Fin r)) (x : Fin N) (hx0 : lab x=none)
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (ha : ∀ i, 0<partMass lab i) (hs : 0<coreMass lab)
    (hdense : ∀ i, partMass lab i+D≤coreMass lab/2) :
    ∑ i, min (adjPartMass G lab x i) (partMass lab i-adjPartMass G lab x i)≤2*D*(D+2) := by
  classical
  let a := partMass lab
  let u := adjPartMass G lab x
  let s := coreMass lab
  let w := ∑ i, u i
  let c := ∑ i, u i*(a i-u i)/a i
  let f := onParts lab (fun _ => 1)
  let g := centeredAdj G lab x
  let e := vertexUnit x
  let p := s^2-(∑ i, (a i)^2)-D*s
  have hf : SupportedOnCore lab f := onParts_supported lab _
  have hg : SupportedOnCore lab g := centeredAdj_supported G lab x
  have hsumF : ∑ v, f v=s := by rw [← core_sum_parts lab f hf]; simp [f,onParts_sum,s,coreMass]
  have hpartF (i : Fin r) : partSum lab f i=a i := by simp [f,onParts_sum,a]
  have hfn : f⬝ᵥf=s := by simp [f,onParts_norm,s,coreMass]
  have hgn : g⬝ᵥg=c := centeredAdj_variance G lab x ha
  have hfg : g⬝ᵥf=0 := by rw [onParts_dot]; simp [f,g,centeredAdj_partSum_zero G lab x ha]
  have hfe : f⬝ᵥe=0 := core_vertex_dot lab x hx0 f hf
  have hge : g⬝ᵥe=0 := core_vertex_dot lab x hx0 g hg
  have hen : e⬝ᵥe=1 := vertexUnit_norm x
  have hff : f⬝ᵥ(matrix G*ᵥf)=s^2-∑ i, (a i)^2 := by
    rw [core_bilinear G lab hcore _ _ hf hf,hsumF]
    simp [hpartF,pow_two]
  have hfgA : f⬝ᵥ(matrix G*ᵥg)=0 := centeredAdj_core_form G lab x hcore ha f hf
  have hggA : g⬝ᵥ(matrix G*ᵥg)=0 := centeredAdj_core_form G lab x hcore ha g hg
  have hfeA : f⬝ᵥ(matrix G*ᵥe)=w := by
    rw [core_vertex_form G hG lab x f hf,dotProduct_comm,onParts_dot]
    simp [f,w,u,adjPartMass]
  have hgeA : g⬝ᵥ(matrix G*ᵥe)=c := by
    rw [core_vertex_form G hG lab x g hg,centeredAdj_coupling G lab x ha,hgn]
  have heeA : e⬝ᵥ(matrix G*ᵥe)=0 := vertexUnit_form G hG x
  have hc : 0≤c := by rw [← hgn]; unfold dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsumA : ∑ i, (a i)^2≤(s/2-D)*s := by
    calc
      _ ≤ ∑ i, (s/2-D)*a i := by
        apply Finset.sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_right (show a i≤s/2-D by linarith only [hdense i]) (ha i).le
        simpa [pow_two] using hh
      _ = _ := by rw [← Finset.mul_sum]; rfl
  have hp2 : s^2≤2*p := by dsimp [p]; nlinarith only [hsumA]
  have hp : 0<p := by linarith only [hp2,sq_pos_of_pos hs]
  have hw : 0≤w ∧ w≤s := by
    exact ⟨Finset.sum_nonneg fun i _ => (adjPartMass_bounds G lab x i).1,
      Finset.sum_le_sum fun i _ => (adjPartMass_bounds G lab x i).2⟩
  have hw2 : w^2≤2*p := (pow_le_pow_left₀ hw.1 hw.2 2).trans hp2
  let V : Matrix (Fin N) (Fin 3) ℝ := fun v j => ![f v,g v,e v] j
  have hcomp : Vᵀ*(matrix G-D • 1)*V=(!![p,0,w;0,-D*c,c;w,c,-D] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [compression_entry,shift_form]
    have hgf := (dotProduct_comm f g).trans hfg
    have hef := (dotProduct_comm e f).trans hfe
    have heg := (dotProduct_comm e g).trans hge
    have hgfA := (graph_bilinear_symm G hG g f).trans hfgA
    have hefA := (graph_bilinear_symm G hG e f).trans hfeA
    have hegA := (graph_bilinear_symm G hG e g).trans hgeA
    fin_cases i <;> fin_cases j <;>
      simp [V,p,hfn,hgn,hfg,hfe,hge,hen,hff,hfgA,hggA,hfeA,hgeA,heeA,hgf,hef,heg,hgfA,hefA,hegA]
  have hvar := centered_incidence_budget G hG hx hD hE hp hc hw2 V hcomp
  have hminor := total_minority_le a u ha (fun i => adjPartMass_bounds G lab x i)
  change (∑ i, min (u i) (a i-u i))≤2*D*(D+2)
  change (∑ i, min (u i) (a i-u i))≤2*c at hminor
  nlinarith only [hminor,hvar]

/-- Weighted variance of a binary column after subtracting its global mean.
The weights are actual part sizes; no upper bound on their number is used. -/
theorem binary_weighted_variance {I : Type} [Fintype I] (a b : I→ℝ)
    (hb : ∀ i, (b i)^2=b i) (s w : ℝ) (hs : 0<s)
    (hsum : ∑ i, a i=s) (hw : ∑ i, a i*b i=w) :
    (∑ i, a i*(b i-w/s))=0 ∧
      (∑ i, a i*(b i-w/s)^2)=w*(s-w)/s ∧
      (∑ i, a i*(b i-w/s)*b i)=w*(s-w)/s := by
  have h1 (i : I) : a i*(b i-w/s)=a i*b i-(w/s)*a i := by ring
  have h2 (i : I) : a i*(b i-w/s)^2=a i*b i-2*(w/s)*(a i*b i)+(w/s)^2*a i := by
    calc
      _ = a i*(b i)^2-2*(w/s)*(a i*b i)+(w/s)^2*a i := by ring
      _ = _ := by rw [hb i]
  have h3 (i : I) : a i*(b i-w/s)*b i=a i*b i-(w/s)*(a i*b i) := by
    calc
      _ = a i*(b i)^2-(w/s)*(a i*b i) := by ring
      _ = _ := by rw [hb i]
  constructor
  · simp_rw [h1,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,hw]
    field_simp [hs.ne']
  constructor
  · simp_rw [h2,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,hw]
    field_simp [hs.ne'] <;> ring
  · simp_rw [h3,Finset.sum_sub_distrib,← Finset.mul_sum,hw]
    field_simp [hs.ne'] <;> ring

/-- The final two-dimensional PSD test on an actual uniformly adjacent
exceptional vertex. It gives the bound on the minority of *parts*, not
merely on the minority of vertices within individual parts. -/
theorem joint_uniform_column_graph {N r n C : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) {D : ℝ} (hD : 0≤D)
    (hn : 2*C≤n) (hn' : 0<n) (hDn : D≤n)
    (hmin : ∀ y∈xs, -(n:ℝ)-D≤y)
    (lab : Fin N→Option (Fin r)) (x : Fin N) (hx0 : lab x=none)
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (hsize : ∀ i, |partMass lab i-(n:ℝ)|≤C) (hs : 0<coreMass lab)
    (b : Fin r→Bool) (hb : ∀ v i, lab v=some i → G x v=b i) :
    let k := (Finset.univ.filter (fun i => b i=true)).card
    ((min k (r-k):ℕ):ℝ)≤8*((C:ℝ)+D) := by
  classical
  dsimp only
  let a := partMass lab
  let β (i : Fin r) : ℝ := if b i then 1 else 0
  let s := coreMass lab
  let w := ∑ i, a i*β i
  let c := w*(s-w)/s
  let z (i : Fin r) := β i-w/s
  let g := onParts lab z
  let e := vertexUnit x
  let k := (Finset.univ.filter (fun i => b i=true)).card
  have hβ (i : Fin r) : (β i)^2=β i := by cases h : b i <;> norm_num [β,h]
  have hsz (i : Fin r) := abs_le.mp (hsize i)
  have ha (i : Fin r) : 0≤a i := by
    unfold a partMass; exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  obtain ⟨hz,hnorm,hcouple⟩ := binary_weighted_variance a β hβ s w hs rfl rfl
  have hgn : g⬝ᵥg=c := by rw [onParts_norm]; exact hnorm
  have hq : g⬝ᵥ(matrix G*ᵥg)= -(∑ i, (a i)^2*(z i)^2) := onParts_zero_sum_quadratic G lab hcore z hz
  have hge : g⬝ᵥe=0 := core_vertex_dot lab x hx0 g (onParts_supported lab z)
  have hen : e⬝ᵥe=1 := vertexUnit_norm x
  have hee : e⬝ᵥ(matrix G*ᵥe)=0 := vertexUnit_form G hG x
  have hbit : coreAdjVector G lab x=onParts lab β := by
    funext v
    cases h : lab v with
    | none => simp [coreAdjVector,onParts,h]
    | some i => simp [coreAdjVector,onParts,h,matrix,hb v i h,β]
  have hgeA : g⬝ᵥ(matrix G*ᵥe)=c := by
    rw [core_vertex_form G hG lab x g (onParts_supported lab z),hbit,onParts_dot]
    dsimp [g]; simp_rw [onParts_sum]
    exact hcouple
  let q : ℝ := (n:ℝ)+D
  let p : ℝ := g⬝ᵥ(matrix G*ᵥg)+q*c
  have hqp : 0<q := by dsimp [q]; positivity
  have hPSD : ∀ t u : ℝ, 0≤p*t^2+2*c*t*u+q*u^2 := by
    intro t u
    let v : Fin N→ℝ := fun i => t*g i+u*e i
    have hnorm' : v⬝ᵥv=t^2*c+u^2 := by
      have hp (i : Fin N) : v i*v i=t^2*(g i*g i)+2*t*u*(g i*e i)+u^2*(e i*e i) := by dsimp [v]; ring
      unfold dotProduct
      simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum]
      change t^2*(g⬝ᵥg)+2*t*u*(g⬝ᵥe)+u^2*(e⬝ᵥe)=_
      rw [hgn,hge,hen]
      ring
    have hq' : v⬝ᵥ(matrix G*ᵥv)=t^2*(g⬝ᵥ(matrix G*ᵥg))+2*t*u*c := by
      have hp (i : Fin N) : (matrix G*ᵥv) i=t*(matrix G*ᵥg) i+u*(matrix G*ᵥe) i := by
        simp only [Matrix.mulVec,dotProduct,v,mul_add,Finset.sum_add_distrib]
        simp_rw [show ∀ j, matrix G i j*(t*g j)=t*(matrix G i j*g j) by intro j; ring,
          show ∀ j, matrix G i j*(u*e j)=u*(matrix G i j*e j) by intro j; ring,← Finset.mul_sum]
      have he (i : Fin N) : v i*((matrix G*ᵥv) i)=
          t^2*(g i*(matrix G*ᵥg) i)+t*u*(g i*(matrix G*ᵥe) i)+
          t*u*(e i*(matrix G*ᵥg) i)+u^2*(e i*(matrix G*ᵥe) i) := by rw [hp]; dsimp [v]; ring
      have hsym := graph_bilinear_symm G hG e g
      unfold dotProduct
      simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
      change t^2*(g⬝ᵥ(matrix G*ᵥg))+t*u*(g⬝ᵥ(matrix G*ᵥe))+t*u*(e⬝ᵥ(matrix G*ᵥg))+u^2*(e⬝ᵥ(matrix G*ᵥe))=_
      rw [hsym,hgeA,hee]; unfold dotProduct
      ring
    have hl := spectrum_quadratic_lower G hG hx hmin v
    rw [hnorm',hq'] at hl
    dsimp [p,q]
    nlinarith only [hl]
  have hdet := two_by_two_psd_budget hqp hPSD
  have hp : p≤((C:ℝ)+D)*c := by
    have hh : ((n:ℝ)-C)*c≤∑ i, (a i)^2*(z i)^2 := by
      change (∑ i, a i*(z i)^2)=c at hnorm
      rw [← hnorm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have h := mul_nonneg (show 0≤a i-((n:ℝ)-C) by linarith only [(hsz i).1])
        (mul_nonneg (ha i) (sq_nonneg (z i)))
      nlinarith only [h]
    dsimp [p,q]
    rw [hq]
    linarith only [hh]
  have hc : 0≤c := by rw [← hgn]; unfold dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hbound : c≤((C:ℝ)+D)*((n:ℝ)+D) := by
    by_cases h : c=0
    · rw [h]; positivity
    · have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm h)
      have hh := hdet.trans (mul_le_mul_of_nonneg_right hp hqp.le)
      apply le_of_mul_le_mul_right _ hc'
      dsimp [q] at hh
      nlinarith only [hh]
  have hw : 0≤w ∧ w≤s := by
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by cases h : b i <;> norm_num [β,h])
    · change (∑ i, a i*β i) ≤ ∑ i, a i
      apply Finset.sum_le_sum
      intro i _
      cases h : b i <;> simp [β,h,ha i]
  have hk : k≤r := by simpa [k] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin r))) (p := fun i => b i=true)
  have hjoin : (k:ℝ)*((n:ℝ)-C)≤w := by
    have he : w=∑ i∈Finset.univ.filter (fun i => b i=true), a i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _; cases h : b i <;> simp [β,h]
    rw [he]
    calc
      _ = ∑ _i∈Finset.univ.filter (fun i => b i=true), ((n:ℝ)-C) := by simp [k,nsmul_eq_mul,mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith only [(hsz i).1]
  have hmiss : ((r-k:ℕ):ℝ)*((n:ℝ)-C)≤s-w := by
    let S := Finset.univ.filter (fun i : Fin r => b i=true)
    have hcard : (Sᶜ).card=r-k := by rw [Finset.card_compl,Fintype.card_fin]
    have he : s-w=∑ i∈Sᶜ, a i := by
      change (∑ i, a i)-(∑ i, a i*β i)=_
      rw [← Finset.sum_sub_distrib]
      rw [show Sᶜ=Finset.univ.filter (fun i => b i=false) by ext i; cases h : b i <;> simp [S,h],Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _; cases h : b i <;> simp [β,h]
    rw [he,← hcard]
    calc
      _ = ∑ _i∈Sᶜ, ((n:ℝ)-C) := by simp [nsmul_eq_mul,mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith only [(hsz i).1]
  exact uniform_column_minorities hn hn' hD hDn hk hs hw hjoin hmiss hbound

end
end UnifiedSpectralRigidityLean.V05
