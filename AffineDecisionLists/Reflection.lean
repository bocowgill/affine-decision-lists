module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

/-! Reflection averaging in a real inner product space. -/
namespace AffineDecisionLists

open scoped RealInnerProductSpace
open BigOperators

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def averageOrbit (U : H ≃ₗᵢ[ℝ] H) (T : ℕ) (e : H) : H :=
  (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, U^[k] e

lemma norm_iterate (U : H ≃ₗᵢ[ℝ] H) (k : ℕ) (e : H) :
    ‖U^[k] e‖ = ‖e‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', U.norm_map, ih]

lemma averageOrbit_norm_le (U : H ≃ₗᵢ[ℝ] H) {T : ℕ} (hT : 0 < T) (e : H) :
    ‖averageOrbit U T e‖ ≤ ‖e‖ := by
  rw [averageOrbit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖U^[k] e‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ‖e‖ := by simp [norm_iterate, Nat.ne_of_gt hT]

lemma inner_iterate_of_fixed (U : H ≃ₗᵢ[ℝ] H) {v : H} (hv : U v = v)
    (k : ℕ) (e : H) : ⟪v, U^[k] e⟫ = ⟪v, e⟫ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ = ⟪U v, U (U^[k] e)⟫ := by rw [hv]
        _ = ⟪v, U^[k] e⟫ := U.inner_map_map _ _
        _ = _ := ih

lemma averageOrbit_inner_of_fixed (U : H ≃ₗᵢ[ℝ] H)
    {v : H} (hv : U v = v) {T : ℕ} (hT : 0 < T) (e : H) :
    ⟪v, averageOrbit U T e⟫ = ⟪v, e⟫ := by
  simp [averageOrbit, inner_smul_right, inner_sum, inner_iterate_of_fixed U hv,
    Nat.ne_of_gt hT]

lemma iterate_sub (U : H ≃ₗᵢ[ℝ] H) (k : ℕ) (v w : H) :
    U^[k] (v - w) = U^[k] v - U^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sub]

lemma sum_iterate_difference (U : H ≃ₗᵢ[ℝ] H) (T : ℕ) (v : H) :
    ∑ k ∈ Finset.range T, U^[k] (v - U v) = v - U^[T] v := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, ih, iterate_sub, ← Function.iterate_succ_apply]
      abel

/-- If the reference vector is a multiple of a displacement under the
isometry, averaging its orbit has small norm. -/
theorem averageOrbit_displacement (U : H ≃ₗᵢ[ℝ] H) {T : ℕ}
    (v : H) (a : ℝ) :
    averageOrbit U T (a • (v - U v)) =
      ((T : ℝ)⁻¹ * a) • (v - U^[T] v) := by
  have map_smul_iter (k : ℕ) (w : H) : U^[k] (a • w) = a • U^[k] w := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_smul]
  simp only [averageOrbit, map_smul_iter, ← Finset.smul_sum, sum_iterate_difference,
    smul_smul]

theorem averageOrbit_displacement_norm (U : H ≃ₗᵢ[ℝ] H) {T : ℕ}
    (v : H) {a : ℝ} (ha : 0 ≤ a) :
    ‖averageOrbit U T (a • (v - U v))‖ ≤ (2 * a / (T : ℝ)) * ‖v‖ := by
  rw [averageOrbit_displacement, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((T : ℝ)⁻¹ * a) * (‖v‖ + ‖U^[T] v‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = _ := by rw [norm_iterate]; ring

section Projections

variable (P Q : Submodule ℝ H) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- Apply the fixed-space reflection first, followed by the input reflection. -/
def reflectionStep : H ≃ₗᵢ[ℝ] H := P.reflection.trans Q.reflection

lemma reflectionStep_fixed {v : H} (hP : v ∈ P) (hQ : v ∈ Q) :
    reflectionStep P Q v = v := by
  simp [reflectionStep, P.reflection_mem_subspace_eq_self hP,
    Q.reflection_mem_subspace_eq_self hQ]

lemma reflectionStep_displacement {v : H} (hv : v ∈ Pᗮ) :
    v - reflectionStep P Q v = (2 : ℝ) • Q.starProjection v := by
  change v - Q.reflection (P.reflection v) = _
  rw [P.reflection_mem_subspace_orthogonalComplement_eq_neg hv, map_neg,
    Q.reflection_apply]
  module

/-- Positive witnesses give a lower bound on squared norm of the averaged
orbit. The inequality avoids division by the witness norm. -/
theorem positive_witness_bound {v e : H} {T : ℕ} (hT : 0 < T)
    (hP : v ∈ P) (hQ : v ∈ Q) :
    ⟪v, e⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖averageOrbit (reflectionStep P Q) T e‖ ^ 2 := by
  rw [← averageOrbit_inner_of_fixed _ (reflectionStep_fixed P Q hP hQ) hT]
  have hc := abs_real_inner_le_norm v (averageOrbit (reflectionStep P Q) T e)
  rw [← sq_abs ⟪v, averageOrbit (reflectionStep P Q) T e⟫, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hc _

/-- Negative witnesses give an upper bound on the norm of the averaged
orbit. This uses telescoping rather than an eigenvalue/phase estimate. -/
theorem negative_witness_bound {v e : H} {T : ℕ} {a : ℝ} (ha : 0 < a)
    (hP : v ∈ Pᗮ) (hQ : Q.starProjection v = a⁻¹ • e) :
    ‖averageOrbit (reflectionStep P Q) T e‖ ≤ a / (T : ℝ) * ‖v‖ := by
  have he : e = (a / 2) • (v - reflectionStep P Q v) := by
    rw [reflectionStep_displacement P Q hP, hQ, smul_smul, smul_smul]
    have : a / 2 * 2 * a⁻¹ = 1 := by field_simp
    rw [this, one_smul]
  rw [he]
  convert averageOrbit_displacement_norm (reflectionStep P Q) (T := T) v
    (a := a / 2) (by positivity) using 1; ring

end Projections
end
end AffineDecisionLists
