import UnifiedSpectralRigidityLean.V05.JointClassification
import UnifiedSpectralRigidityLean.V05.JointGraphCosts
import UnifiedSpectralRigidityLean.V05.JointLimitProof
import UnifiedSpectralRigidityLean.V05.JointStabilityProof

/-! Final graph-level proof scripts. Source closure only: the overlay must still
be elaborated and kernel checked against its pinned base. -/
namespace UnifiedSpectralRigidityLean.V05

theorem joint_stability : JointStabilityStatement := joint_stability_proof

theorem joint_sq_limit : JointSqLimitStatement :=
  joint_sq_limit_proof

theorem joint_l1_limit : JointL1LimitStatement :=
  joint_l1_limit_proof

theorem small_joint_classification : SmallJointCostClassification :=
  small_joint_classification_proof

theorem six_family_reduction : SixFamilyReductionStatement :=
  six_family_from_joint joint_stability joint_sq_limit small_joint_classification

theorem joint_comparison : JointComparisonStatement :=
  joint_comparison_proof

theorem candidate_facts : CandidateFactsStatement := candidate_facts_proof

theorem first_two_limits : FirstTwoLimitsStatement := first_two_limits_proof

theorem second_nearest : SecondNearestStatement := second_nearest_proof

theorem joint_phase : JointPhaseStatement :=
  jointPhase_from_reduction six_family_reduction joint_comparison candidate_facts

/-- This is the graph-level exclusion of H in the deletion region; the arithmetic
from this predicate to the least threshold is proved in Statements.lean. -/
theorem winning_region : ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀,
    HWins r n ↔ r+4 ≤ 2*n :=
  winning_region_from_phase joint_phase joint_comparison candidate_facts

theorem exact_threshold : ExactThresholdStatement :=
  exact_threshold_from_winning_region winning_region

end UnifiedSpectralRigidityLean.V05
