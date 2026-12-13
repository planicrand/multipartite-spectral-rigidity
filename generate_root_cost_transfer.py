"""Emit proofs transferring exact real polynomial brackets to the six costs.
The generating script is reproducible; no proof axiom is added."""
from pathlib import Path
import runpy
v=runpy.run_path(str(Path(__file__).with_name('generate_joint_comparison.py')))
data=v['data']; num=v['num']; names=v['names']; label=v['label']
L=['import UnifiedSpectralRigidityLean.V05.JointComparisonTransfer','','namespace UnifiedSpectralRigidityLean.V05','open MultipartiteRigidityLean','noncomputable section','', '''private theorem root_in_bracket (f : ℝ → ℝ) (hf : Continuous f) (p e : ℝ)
    (he : 0 ≤ e) (hlo : f (p-e) < 0) (hhi : 0 < f (p+e)) :
    ∃ y : ℝ, f y = 0 ∧ |y-p| ≤ e := by
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc (show p-e ≤ p+e by linarith)
    (f := f) hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f (p-e)) (f (p+e)) from ⟨hlo.le,hhi.le⟩)
  exact ⟨y,hz,abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

private theorem root_sq_error (x y e M : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hxy : |x-y| ≤ e) (hy : |y| ≤ M) : |x^2-y^2| ≤ e*(2*M+e) := by
  have hsum : |x+y| ≤ 2*M+e := by
    calc
      _ = |(x-y)+2*y| := by congr 1; ring
      _ ≤ |x-y|+|2*y| := abs_add_le _ _
      _ = |x-y|+2*|y| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := by linarith
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  exact mul_le_mul hxy hsum (abs_nonneg _) he
''']
audits=[]
for B,(name,k,ct,f,P,e,orient) in data.items():
 L += [f'theorem branch_exists_{B} {{s t : ℝ}} (hs : 0 < s) (ht : 0 < t)', '    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :',f'    ∃ y : ℝ, branchF_{B} s t y = 0 ∧ |y-branchP_{B} s t| ≤ branchE_{B} s t := by', f'  have hlo := branch_sign_{B}_low hs ht hS hT',f'  have hhi := branch_sign_{B}_high hs ht hS hT',f'  have he : 0 ≤ branchE_{B} s t := by unfold branchE_{B}; positivity', f'  have hc : Continuous (fun y : ℝ => ({orient}:ℝ)*branchF_{B} s t y) := by', f'    unfold branchF_{B}; fun_prop', f'  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => ({orient}:ℝ)*branchF_{B} s t y) hc', f'    (branchP_{B} s t) (branchE_{B} s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])', '  refine ⟨y,?_,hyb⟩', '  linarith only [hy]','']
 L += [f'theorem branch_sq_error_{B} {{s t y : ℝ}} (hs : 0 < s) (ht : 0 < t)', '    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)', f'    (hy : |y-branchP_{B} s t| ≤ branchE_{B} s t) :', f'    |(({num(ct)})+y)^2-(branchD_{B} s t)^2| ≤ branchE_{B} s t*(2*branchM_{B} s t+branchE_{B} s t) := by',f'  have h1 := branch_bound_{B}_lo hs ht hS hT', f'  have h2 := branch_bound_{B}_hi hs ht hS hT',f'  have hM : |branchD_{B} s t| ≤ branchM_{B} s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩',f'  have he : 0 ≤ branchE_{B} s t := by unfold branchE_{B}; positivity',f'  have heq : ({num(ct)})+y-branchD_{B} s t = y-branchP_{B} s t := by',f'    unfold branchD_{B} branchP_{B}; ring',f'  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM',f'  rw [heq]; exact hy','']
 audits += [f'branch_exists_{B}',f'branch_sq_error_{B}']
# Cost bounds assembled from root brackets for each candidate separately.
for name,C in names.items():
 bbs=[b for b,(nm,*_) in data.items() if nm==name or (name=='E-' and nm in ['A','B'])]
 vs=' '.join('y'+str(i) for i in range(len(bbs)))
 terms=[f'(({num(data[b][2])})+y{i})^2' for i,b in enumerate(bbs)]
 if name=='E+':terms.append('1')
 cost=' + '.join(terms)
 L += [f'def rootCost{C} ({vs} : ℝ) : ℝ := {cost}',f'theorem rootCost_bound_{C} {{s t {vs} : ℝ}} (hs : 0 < s) (ht : 0 < t)', '    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)']
 for i,b in enumerate(bbs): L += [f'    (h{i} : |y{i}-branchP_{b} s t| ≤ branchE_{b} s t)']
 L += [f'    : |rootCost{C} {vs}-approxCost{C} s t| ≤ approxError{C} s t := by']
 for i,b in enumerate(bbs): L += [f'  have he{i} := abs_le.mp (branch_sq_error_{b} hs ht hS hT h{i})']
 aprox=' + '.join(f'(branchD_{b} s t)^2' for b in bbs)+(' + 1' if name=='E+' else '')
 err=' + '.join(f'branchE_{b} s t*(2*branchM_{b} s t+branchE_{b} s t)' for b in bbs)
 L += [f'  have hP : approxCost{C} s t = {aprox} := by',f'    unfold approxCost{C} '+' '.join(f'branchD_{b}' for b in bbs),'    ring',f'  have hE : approxError{C} s t = {err} := by',f'    unfold approxError{C} '+' '.join(f'branchE_{b} branchM_{b}' for b in bbs),'    ring',f'  rw [hP,hE,rootCost{C}]','  apply abs_le.mpr', '  constructor', '  · linarith only ['+', '.join(f'he{i}.1' for i in range(len(bbs)))+']','  · linarith only ['+', '.join(f'he{i}.2' for i in range(len(bbs)))+']','']
 audits.append(f'rootCost_bound_{C}')
L += ['end','end UnifiedSpectralRigidityLean.V05','']
root=Path(__file__).resolve().parent
(root/'UnifiedSpectralRigidityLean/V05/JointRootCosts.lean').write_text('\n'.join(L))
(root/'checkpoint6_root_names.txt').write_text('\n'.join(audits)+'\n')
print('Emitted',len(audits),'additional root and cost transfer declarations')
