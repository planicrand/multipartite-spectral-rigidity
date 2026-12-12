import MultipartiteRigidityLean
import UnifiedSpectralRigidityLean.TripartiteBridge
import UnifiedSpectralRigidityLean.Tails

namespace UnifiedSpectralRigidityLean

/-- Common externally visible statements, with a single graph and distance model. -/
theorem eventual_exact_cospectrality : MultipartiteRigidityLean.EventualNearestStatement :=
  MultipartiteRigidityLean.eventual_nearest

theorem uniform_structural_stability : MultipartiteRigidityLean.UniformStabilityStatement :=
  MultipartiteRigidityLean.uniform_stability

end UnifiedSpectralRigidityLean
