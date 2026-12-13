import UnifiedSpectralRigidityLean.V05.JointEnergy
import UnifiedSpectralRigidityLean.V05.SecondNearest
import UnifiedSpectralRigidityLean.V05.Scalar
import UnifiedSpectralRigidityLean

/-! Faithful graph-level targets from v0.5. Definitions in this file are not
proofs. Open obligations are isolated in Unfinished.lean. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Filter
open scoped BigOperators Matrix Topology

/-- Dimension-independent template bounds (the sum, not max, of deviations). -/
def BoundedJoint {r : ℕ} (C : ℕ) (T : Template r) : Prop :=
  T.exc ≤ C ∧ (∑ i, (T.offset i).natAbs) ≤ C ∧
    ∀ x, min (weight T x) (r-weight T x) ≤ C

def JointStabilityStatement : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀,
    ∀ G : Adj (Fin (r*n)), IsSimple G →
    ∀ xs ys, IsSpectrum G xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ D^2 →
    ∃ T : Template r, BoundedJoint C T ∧ (∀ i, 0 < partSize T n i) ∧ Iso G (graph T n)

/-- No restrictions on the relative growth of the two parameters. Bounded
integer data may vary: the error tends to zero relative to its own cost.
This is the sequential, finite-pattern version of the joint squared limit. -/
def JointSqLimitStatement : Prop :=
  ∀ (C : ℕ) (r n : ℕ → ℕ), Tendsto r atTop atTop → Tendsto n atTop atTop →
    ∀ (T : ∀ k, Template (r k)) (xs ys : ℕ → List ℝ),
      (∀ᶠ k in atTop, BoundedJoint C (T k) ∧ (∀ i, 0 < partSize (T k) (n k) i) ∧
        IsSpectrum (graph (T k) (n k)) (xs k) ∧ IsSpectrum (balanced (r k) (n k)) (ys k)) →
      Tendsto (fun k => sqL2 (xs k) (ys k) - (jointCost (T k) : ℝ)) atTop (𝓝 0)

/-- Real ordered eigenvalue list for a symmetric integer block. -/
def IsIntBlockSpectrum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (xs : List ℝ) : Prop :=
  xs.length = m ∧ xs.Pairwise (· ≥ ·) ∧
    rootProduct xs = Matrix.charpoly (fun i j => (A i j : ℝ) : Matrix (Fin m) (Fin m) ℝ)

/-- Manhattan version of the same joint limit. -/
def JointL1LimitStatement : Prop :=
  ∀ (C : ℕ) (r n : ℕ → ℕ), Tendsto r atTop atTop → Tendsto n atTop atTop →
    ∀ (T : ∀ k, Template (r k)) (xs ys us vs : ℕ → List ℝ),
      (∀ᶠ k in atTop, BoundedJoint C (T k) ∧ (∀ i, 0 < partSize (T k) (n k) i) ∧
        IsSpectrum (graph (T k) (n k)) (xs k) ∧ IsSpectrum (balanced (r k) (n k)) (ys k) ∧
        IsIntBlockSpectrum (jointT (T k)) (us k) ∧ IsIntBlockSpectrum (jointS (T k)) (vs k)) →
      Tendsto (fun k => l1 (xs k) (ys k) - ((sparseCount (T k) : ℝ) +
        ((us k).map abs).sum + ((vs k).map abs).sum)) atTop (𝓝 0)

/-- The algebraic classification before taking a graph-level limit. -/
def SmallJointCostClassification : Prop :=
  ∀ (r : ℕ) (T : Template r), 3 ≤ r → jointCost T ≤ 2 →
    ∀ n, (∀ i, 0 < partSize T n i) → SixFamilies r n (graph T n)

/-- Theorem 9.2: inclusion of the target and the six actual graph families. -/
def SixFamilyReductionStatement : Prop :=
  ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀,
    ∀ G : Adj (Fin (r*n)), IsSimple G → ∀ xs ys,
      IsSpectrum G xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ 2 → SixFamilies r n G

/-- Graph-level optimum with the same IsSpectrum/Iso model as v0.3.
The existence of a candidate spectrum is required rather than implicit. -/
def UniqueSqNearest (r n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (F : Adj V) : Prop :=
  IsSimple F ∧ ¬ Iso F (balanced r n) ∧ ∃ zs : List ℝ, IsSpectrum F zs ∧
    ∀ (G : Adj (Fin (r*n))), IsSimple G → ¬ Iso G (balanced r n) →
      ∀ xs ys, IsSpectrum G xs → IsSpectrum (balanced r n) ys →
        sqL2 zs ys ≤ sqL2 xs ys ∧ (sqL2 zs ys = sqL2 xs ys ↔ Iso G F)

/-- The main transition statement, with natural-number inequalities avoiding
truncated subtraction. The competitors are all simple graphs of order rn. -/
def JointPhaseStatement : Prop :=
  ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀,
    (r+4 ≤ 2*n → ∀ i : Fin r, UniqueSqNearest r n (graph (spare r i) n)) ∧
    (2*n ≤ r+3 → ∀ p q : Fin r × Fin n, p.1 ≠ q.1 → UniqueSqNearest r n (edgeMinus r n p q))

/-- Candidate comparison, independent of the six-family reduction.
The final conjunction records the signed comparison across the boundary. -/
def JointComparisonStatement : Prop :=
  ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀, ∀ ys,
    IsSpectrum (balanced r n) ys → ∀ i : Fin r, ∀ hs,
      IsSpectrum (graph (spare r i) n) hs →
      (∀ j k : Fin r, j ≠ k → ∀ zs,
        IsSpectrum (graph (imbalanced r j k) n) zs → sqL2 hs ys < sqL2 zs ys) ∧
      (∀ j : Fin r, ∀ zs, IsSpectrum (graph (isolated r j) n) zs → sqL2 hs ys < sqL2 zs ys) ∧
      (∀ j : Fin r, ∀ zs, IsSpectrum (graph (universal r j) n) zs → sqL2 hs ys < sqL2 zs ys) ∧
      (∀ p q : Fin r × Fin n, p.1 ≠ q.1 → ∀ es, IsSpectrum (edgeMinus r n p q) es →
        (∀ a b : Fin r × Fin n, a.1 = b.1 → a ≠ b → ∀ zs,
          IsSpectrum (edgePlus r n a b) zs → sqL2 es ys < sqL2 zs ys) ∧
        (r+4 ≤ 2*n → sqL2 hs ys < sqL2 es ys) ∧
        (2*n ≤ r+3 → sqL2 es ys < sqL2 hs ys))

/-- Predicate used to define the least eventual threshold. -/
def HWins (r n : ℕ) : Prop :=
  ∃ i : Fin r, UniqueSqNearest r n (graph (spare r i) n)

def ExactThresholdStatement : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀,
    IsLeast {N : ℕ | 2 ≤ N ∧ ∀ n ≥ N, HWins r n} ((r+3)/2+1)

/-- Fixed-r second-nearest uniqueness and limiting value. -/
def SecondNearestStatement : Prop :=
  ∀ r ≥ 3, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i j : Fin r, i ≠ j →
    ∀ (G : Adj (Fin (r*n))), IsSimple G → ¬ Iso G (balanced r n) → ¬ IsH r n G →
      ∀ xs ys zs, IsSpectrum G xs → IsSpectrum (balanced r n) ys →
        IsSpectrum (graph (imbalanced r i j) n) zs →
          sqL2 zs ys ≤ sqL2 xs ys ∧ (sqL2 zs ys = sqL2 xs ys ↔ Iso G (graph (imbalanced r i j) n))

/-- Theorem 5.5, strengthened to the second value. The conclusion uses
actual graph isomorphism, not merely equality of limiting spectra. -/
def FirstTwoLimitsStatement : Prop :=
  ∀ r ≥ 3, ∀ T : Template r, limitSqL2 T ≤ secondValue (r:ℝ) →
    ∀ᶠ n in atTop, Iso (graph T n) (balanced r n) ∨ IsH r n (graph T n) ∨ IsI r n (graph T n)

/-- Once the graph-level transition has been established, the threshold
formula follows solely from the equivalence of the winning predicate. -/
theorem exact_threshold_from_winning_region
    (h : ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀, HWins r n ↔ r+4 ≤ 2*n) : ExactThresholdStatement := by
  obtain ⟨r₀,n₀,h⟩ := h
  refine ⟨max r₀ (2*n₀+4), ?_⟩
  intro r hr
  apply exactThreshold_of_region HWins r₀ n₀ r
  · exact (le_max_left _ _).trans hr
  · have hh := (le_max_right r₀ (2*n₀+4)).trans hr
    omega
  · have hh := (le_max_right r₀ (2*n₀+4)).trans hr
    omega
  · exact h

end UnifiedSpectralRigidityLean.V05
