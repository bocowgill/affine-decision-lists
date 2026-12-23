module

public import AffineDecisionLists.Reflection
public import AffineDecisionLists.Fourier
public import AffineDecisionLists.Witness

@[expose] public section

namespace AffineDecisionLists

open BigOperators
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [Fintype E]

abbrev Hilbert (E : Type*) [Fintype E] := EuclideanSpace ℝ (Option E)

def flowVec (a : ℝ) (w : E → ℝ) : Hilbert E := WithLp.toLp 2 (Option.elim' a w)

@[simp] lemma flowVec_none (a : ℝ) (w : E → ℝ) : flowVec a w none = a := rfl
@[simp] lemma flowVec_some (a : ℝ) (w : E → ℝ) (j : E) : flowVec a w (some j) = w j := rfl

lemma flowVec_norm_sq (a : ℝ) (w : E → ℝ) :
    ‖flowVec a w‖^2 = a^2 + energy w := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_option, energy]
  rfl

lemma flowVec_inner (a c : ℝ) (w v : E → ℝ) :
    ⟪flowVec a w, flowVec c v⟫ = a*c + ∑ j, w j * v j := by
  simp [PiLp.inner_apply, Fintype.sum_option, mul_comm]

def scaling (a : ℝ) : Flow E →ₗ[ℝ] Hilbert E where
  toFun z := flowVec (a*z.1) z.2
  map_add' x y := by
    ext i
    cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    cases i <;> simp [mul_left_comm]

def scaledSpace (S : Space E) (a : ℝ) : Submodule ℝ (Hilbert E) :=
  S.map (scaling a)

def availableSpace (b : E → Bool) : Submodule ℝ (Hilbert E) where
  carrier := {v | ∀ j, b j = false → v (some j) = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j hj; simp [hx j hj, hy j hj]
  smul_mem' := by intro c x hx j hj; simp [hx j hj]

def refVec : Hilbert E := flowVec 1 0

lemma refVec_norm : ‖(refVec : Hilbert E)‖ = 1 := by
  have h := flowVec_norm_sq (E := E) 1 0
  simp only [energy_zero, add_zero, one_pow] at h
  have hn := norm_nonneg (refVec : Hilbert E)
  change ‖(refVec : Hilbert E)‖ ^ 2 = 1 at h
  nlinarith

def mask (b : E → Bool) (v : Hilbert E) : Hilbert E :=
  flowVec (v none) (fun j => if b j = true then v (some j) else 0)

lemma mask_proj (b : E → Bool) (v : Hilbert E) :
    (availableSpace b).starProjection v = mask b v := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro j hj
    simp [mask, hj]
  · intro y hy
    change ∀ j, b j = false → y (some j) = 0 at hy
    simp [PiLp.inner_apply, Fintype.sum_option, mask]
    apply Finset.sum_eq_zero
    intro j _
    cases he : b j <;> simp [he, hy]

lemma positive_scaled {S : Space E} {b : E → Bool} {W : ℝ}
    (h : Pos S b W) (a : ℝ) :
    ∃ v : Hilbert E, v ∈ scaledSpace S a ∧ v ∈ availableSpace b ∧
      ⟪v, refVec⟫ = a ∧ ‖v‖^2 ≤ a^2 + W := by
  obtain ⟨w, hw, hb, hW⟩ := h
  refine ⟨flowVec a w, ?_, ?_, ?_, ?_⟩
  · refine ⟨(1,w), hw, ?_⟩
    change flowVec (a * 1) w = _
    rw [mul_one]
  · exact hb
  · simp [refVec, flowVec_inner]
  · rw [flowVec_norm_sq]
    exact add_le_add_right hW _

lemma negative_scaled {S : Space E} {b : E → Bool} {W : ℝ}
    (h : Neg S b W) {a : ℝ} (ha : 0 < a) :
    ∃ v : Hilbert E, v ∈ (scaledSpace S a)ᗮ ∧
      (availableSpace b).starProjection v = a⁻¹ • refVec ∧ ‖v‖^2 ≤ (a⁻¹)^2 + W := by
  obtain ⟨w, hw, hb, hW⟩ := h
  refine ⟨flowVec a⁻¹ w, ?_, ?_, ?_⟩
  · apply (Submodule.mem_orthogonal' _ _).mpr
    rintro y ⟨z, hz, rfl⟩
    change ⟪flowVec a⁻¹ w, flowVec (a * z.1) z.2⟫ = 0
    rw [flowVec_inner]
    have hh := hw z hz
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha), one_mul]
    exact hh
  · rw [mask_proj]
    ext j
    cases j with
    | none => simp [mask, refVec]
    | some i =>
      simp [mask, refVec]
      exact hb i
  · rw [flowVec_norm_sq]
    exact add_le_add_right hW _

/-- The fixed-space reflection followed by the input-coordinate reflection. -/
def step (S : Space E) (a : ℝ) (b : E → Bool) : Hilbert E ≃ₗᵢ[ℝ] Hilbert E :=
  reflectionStep (scaledSpace S a) (availableSpace b)

def approx (S : Space E) (a : ℝ) (T : ℕ) (b : E → Bool) : ℝ :=
  ‖averageOrbit (step S a b) T refVec‖^2

lemma approx_nonneg (S : Space E) (a : ℝ) (T : ℕ) (b : E → Bool) :
    0 ≤ approx S a T b := sq_nonneg _

lemma approx_le_one (S : Space E) (a : ℝ) {T : ℕ} (hT : 0 < T) (b : E → Bool) :
    approx S a T b ≤ 1 := by
  have h := averageOrbit_norm_le (step S a b) hT refVec
  rw [refVec_norm] at h
  exact (sq_le_one_iff_abs_le_one _).2 (by simpa [abs_of_nonneg (norm_nonneg _)] using h)

lemma approx_positive_error {S : Space E} {b : E → Bool} {W : ℝ}
    (h : Pos S b W) {a : ℝ} (ha : 0 < a) {T : ℕ} (hT : 0 < T) :
    1 - approx S a T b ≤ W / a^2 := by
  obtain ⟨v,hvS,hvB,hi,hv⟩ := positive_scaled h a
  have hb := positive_witness_bound (scaledSpace S a) (availableSpace b) (e := refVec) hT hvS hvB
  rw [hi] at hb
  have hf := approx_nonneg S a T b
  have hf' := approx_le_one S a hT b
  change a^2 ≤ ‖v‖^2 * approx S a T b at hb
  have hW : 0 ≤ W := by
    obtain ⟨w,_,_,hw⟩ := h
    exact (energy_nonneg w).trans hw
  have hc := hb.trans (mul_le_mul_of_nonneg_right hv hf)
  have hd := mul_le_mul_of_nonneg_left hf' hW
  apply (le_div_iff₀ (sq_pos_of_ne_zero (ne_of_gt ha))).2
  nlinarith

lemma approx_negative_error {S : Space E} {b : E → Bool} {W : ℝ}
    (h : Neg S b W) {a : ℝ} (ha : 0 < a) {T : ℕ} (hT : 0 < T) :
    approx S a T b ≤ (1 + a^2 * W) / (T : ℝ)^2 := by
  obtain ⟨v,hvS,hvB,hv⟩ := negative_scaled h ha
  have hb := negative_witness_bound (scaledSpace S a) (availableSpace b)
    (T := T) ha hvS hvB
  have hc := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, div_pow] at hc
  change approx S a T b ≤ _ at hc
  have hd := hc.trans (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a^2 / (T : ℝ)^2))
  refine hd.trans_eq ?_
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hT
  field_simp

/-- Finite-dimensional linear maps act by constant coefficients in the
coordinate basis. -/
lemma linear_coord {I : Type*} [Fintype I] [DecidableEq I]
    (M : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (v : EuclideanSpace ℝ I) (i : I) :
    M v i = ∑ j : I, (M (EuclideanSpace.single j 1)) i * v j := by
  classical
  have hv : v = ∑ j : I, (v j) • EuclideanSpace.single j 1 := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [map_smul, mul_comm]

def sign (b : Bool) : ℝ := if b then 1 else -1

lemma step_coord (S : Space E) (a : ℝ) (b : E → Bool) (v : Hilbert E) (j : Option E) :
    step S a b v j =
      (j.elim' 1 (fun i => sign (b i))) * ((scaledSpace S a).reflection v) j := by
  change ((availableSpace b).reflection ((scaledSpace S a).reflection v)) j = _
  rw [Submodule.reflection_apply, mask_proj]
  cases j with
  | none => simp [mask]; ring
  | some j =>
    cases h : b j <;> simp [mask, sign, h]; ring

variable {ι : Type*} {n : ℕ} [DecidableEq E]

lemma fixed_linear_preserves_degree (A : ι → Bits n) (d : ℕ)
    (M : Hilbert E →ₗ[ℝ] Hilbert E) (v : Bits n → Hilbert E)
    (hv : ∀ j, (fun x => v x j) ∈ degreeSpace A d) (j : Option E) :
    (fun x => M (v x) j) ∈ degreeSpace A d := by
  classical
  have h : (fun x => M (v x) j) = ∑ i : Option E,
      (M (EuclideanSpace.single i 1) j) • (fun x => v x i) := by
    funext x
    simp [linear_coord M (v x) j, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i))

lemma orbit_degree (A : ι → Bits n) (S : Space E) (a : ℝ)
    (b : Bits n → E → Bool) (hb : ∀ i, (fun x => sign (b x i)) ∈ degreeSpace A 1)
    (k : ℕ) (j : Option E) :
    (fun x => (step S a (b x))^[k] refVec j) ∈ degreeSpace A k := by
  induction k generalizing j with
  | zero =>
    exact constant_mem_degree A 0 _
  | succ k ih =>
    let v : Bits n → Hilbert E := fun x => (step S a (b x))^[k] refVec
    have hM := fixed_linear_preserves_degree A k
      (scaledSpace S a).reflection.toLinearEquiv.toLinearMap v ih j
    have hj : (fun x => j.elim' 1 (fun i => sign (b x i))) ∈ degreeSpace A 1 := by
      cases j
      · exact constant_mem_degree A 1 1
      · exact hb _
    have hm := degree_mul A hj hM
    rw [Nat.add_comm] at hm
    change (fun x => (j.elim' 1 (fun i => sign (b x i))) *
      ((scaledSpace S a).reflection (v x)) j) ∈ _ at hm
    simpa only [Function.iterate_succ_apply', step_coord, v] using hm

lemma average_degree (A : ι → Bits n) (S : Space E) (a : ℝ)
    (b : Bits n → E → Bool) (hb : ∀ i, (fun x => sign (b x i)) ∈ degreeSpace A 1)
    (T : ℕ) (j : Option E) :
    (fun x => averageOrbit (step S a (b x)) T refVec j) ∈ degreeSpace A T := by
  have heq : (fun x => averageOrbit (step S a (b x)) T refVec j) =
      (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, (fun x => (step S a (b x))^[k] refVec j) := by
    funext x
    simp [averageOrbit, Finset.sum_apply]
  rw [heq]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro k hk
  exact degree_mono A (Nat.le_of_lt (Finset.mem_range.mp hk)) (orbit_degree A S a b hb k j)

lemma approx_degree (A : ι → Bits n) (S : Space E) (a : ℝ)
    (b : Bits n → E → Bool) (hb : ∀ i, (fun x => sign (b x i)) ∈ degreeSpace A 1)
    (T : ℕ) : (fun x => approx S a T (b x)) ∈ degreeSpace A (T+T) := by
  let v : Bits n → Hilbert E := fun x => averageOrbit (step S a (b x)) T refVec
  have heq : (fun x => approx S a T (b x)) = ∑ j : Option E, (fun x => v x j) * (fun x => v x j) := by
    funext x
    change ‖v x‖^2 = _
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [pow_two, Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem _ (fun j _ => degree_mul A (average_degree A S a b hb T j)
    (average_degree A S a b hb T j))

end
end AffineDecisionLists
