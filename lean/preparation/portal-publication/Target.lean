import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Star.Unitary

open Matrix MeasureTheory Set TopologicalSpace
open scoped BigOperators Matrix ComplexOrder MatrixOrder CStarAlgebra Kronecker

abbrev KerenidisButterfly.Mode (K : ℕ) := Fin K → Fin 2
abbrev KerenidisButterfly.Rest {K : ℕ} (l : Fin K) := {i : Fin K // i ≠ l} → Fin 2
abbrev KerenidisButterfly.AngleIndex (K : ℕ) := (Σ l : Fin K, KerenidisButterfly.Rest l) ⊕ (Fin K × KerenidisButterfly.Mode K)
abbrev KerenidisButterfly.Parameters (K : ℕ) := KerenidisButterfly.AngleIndex K → ℝ

noncomputable def KerenidisButterfly.rbs {K : ℕ} (p : KerenidisButterfly.Parameters K) (l : Fin K) : Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ :=
  (blockDiagonal fun q : KerenidisButterfly.Rest l =>
    (Matrix.planeConformalMatrix (Real.cos (p (.inl ⟨l,q⟩)) : ℂ)
      (-(Real.sin (p (.inl ⟨l,q⟩)) : ℂ)) (by
        have h := congrArg Complex.ofReal (Real.cos_sq_add_sin_sq (p (.inl ⟨l,q⟩)))
        simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at h
        rw [neg_sq, h]
        exact one_ne_zero)).val).submatrix
    (Equiv.piSplitAt l (fun _ => Fin 2)) (Equiv.piSplitAt l (fun _ => Fin 2))

noncomputable def KerenidisButterfly.phase {K : ℕ} (p : KerenidisButterfly.Parameters K) (l : Fin K) : Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ :=
  diagonal fun j => (Circle.exp ((∑ i : KerenidisButterfly.Mode K, p (.inr (l,i))) / 2 - p (.inr (l,j))) : ℂ)

noncomputable def KerenidisButterfly.layer {K : ℕ} (p : KerenidisButterfly.Parameters K) (l : Fin K) : Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ :=
  KerenidisButterfly.rbs p l * KerenidisButterfly.phase p l

noncomputable def KerenidisButterfly.circuit (K : ℕ) (p : KerenidisButterfly.Parameters K) : Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ :=
  ((List.finRange K).reverse.map (KerenidisButterfly.layer p)).prod

noncomputable def KerenidisButterfly.parameterMeasure (K : ℕ) : Measure (KerenidisButterfly.Parameters K) :=
  Measure.pi fun _ => ProbabilityTheory.cond volume (Ico 0 (2 * Real.pi))

abbrev KerenidisButterfly.Wedge (K : ℕ) := {p : KerenidisButterfly.Mode K × KerenidisButterfly.Mode K //
  finFunctionFinEquiv p.1 < finFunctionFinEquiv p.2}

noncomputable def KerenidisButterfly.exteriorSquare {K : ℕ} (W : Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) :
    Matrix (KerenidisButterfly.Wedge K) (KerenidisButterfly.Wedge K) ℂ := fun i j =>
  W i.1.1 j.1.1 * W i.1.2 j.1.2 - W i.1.1 j.1.2 * W i.1.2 j.1.1

abbrev KerenidisButterfly.TwoCopy (K : ℕ) := KerenidisButterfly.Wedge K × KerenidisButterfly.Wedge K

noncomputable def KerenidisButterfly.secondAction {K : ℕ} (W : Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) :
    Matrix (KerenidisButterfly.TwoCopy K) (KerenidisButterfly.TwoCopy K) ℂ := KerenidisButterfly.exteriorSquare W ⊗ₖ KerenidisButterfly.exteriorSquare W

noncomputable def KerenidisButterfly.twirl {K : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X → Matrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) (Y : Matrix (KerenidisButterfly.TwoCopy K) (KerenidisButterfly.TwoCopy K) ℂ) :
    Matrix (KerenidisButterfly.TwoCopy K) (KerenidisButterfly.TwoCopy K) ℂ :=
  fun i j => ∫ p, (KerenidisButterfly.secondAction (W p) * Y * (KerenidisButterfly.secondAction (W p))ᴴ) i j ∂μ

noncomputable def KerenidisButterfly.butterflyMoment (K : ℕ) := KerenidisButterfly.twirl (KerenidisButterfly.parameterMeasure K) (KerenidisButterfly.circuit K)

abbrev KerenidisButterfly.Unitary (K : ℕ) := unitary (CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ)

private noncomputable instance KerenidisButterfly.unitaryMeasurable (K : ℕ) : MeasurableSpace (KerenidisButterfly.Unitary K) := borel (KerenidisButterfly.Unitary K)

noncomputable def KerenidisButterfly.haarProbability (K : ℕ) : Measure (KerenidisButterfly.Unitary K) := by
  letI : BorelSpace (KerenidisButterfly.Unitary K) := ⟨rfl⟩
  letI : CompactSpace (KerenidisButterfly.Unitary K) := by
    let : FiniteDimensional ℂ (CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) :=
      Module.Finite.equiv (CStarMatrix.ofMatrixL (m := KerenidisButterfly.Mode K) (n := KerenidisButterfly.Mode K) (A := ℂ)).toLinearEquiv
    let : ProperSpace (CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) := FiniteDimensional.proper ℂ _
    apply isCompact_iff_compactSpace.mp
    have hclosed : IsClosed (unitary (CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) : Set (CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ)) :=
      isClosed_unitary (R := CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ)
    apply (isCompact_closedBall (0 : CStarMatrix (KerenidisButterfly.Mode K) (KerenidisButterfly.Mode K) ℂ) 1).of_isClosed_subset hclosed
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq (CStarRing.norm_coe_unitary ⟨U,hU⟩)
  exact Measure.haarMeasure ⊤

noncomputable def KerenidisButterfly.haarMoment (K : ℕ) := KerenidisButterfly.twirl (KerenidisButterfly.haarProbability K)
  (fun U => CStarMatrix.ofMatrix.symm U.1)

noncomputable def KerenidisButterfly.CPLe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop :=
  ∃ H : CompletelyPositiveMap (CStarMatrix ι ι ℂ) (CStarMatrix ι ι ℂ),
    ∀ Y, CStarMatrix.ofMatrix.symm (H (CStarMatrix.ofMatrix Y)) = G Y - F Y

def wishpool_target_prop : Prop := ∃ (c : ℝ) (N₀ : ℕ), ∀ K : ℕ, N₀ ≤ 2^K →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ c / (2^K : ℕ) ∧
    KerenidisButterfly.CPLe (fun Y => (1-ε) • KerenidisButterfly.haarMoment K Y) (KerenidisButterfly.butterflyMoment K) ∧
    KerenidisButterfly.CPLe (KerenidisButterfly.butterflyMoment K) (fun Y => (1+ε) • KerenidisButterfly.haarMoment K Y)
