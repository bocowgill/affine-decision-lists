module

public import Mathlib

@[expose] public section

/-! Weighted real subspace witnesses for series and parallel compositions. -/
namespace AffineDecisionLists

open BigOperators
noncomputable section

abbrev Flow (E : Type*) := ℝ × (E → ℝ)
abbrev Space (E : Type*) := Submodule ℝ (Flow E)

def energy {E : Type*} [Fintype E] (w : E → ℝ) : ℝ := ∑ j, w j ^ 2

def Pos {E : Type*} [Fintype E] (S : Space E) (b : E → Bool) (W : ℝ) : Prop :=
  ∃ w : E → ℝ, (1, w) ∈ S ∧ (∀ j, b j = false → w j = 0) ∧ energy w ≤ W

def Neg {E : Type*} [Fintype E] (S : Space E) (b : E → Bool) (W : ℝ) : Prop :=
  ∃ w : E → ℝ, (∀ z : Flow E, z ∈ S → z.1 + ∑ j, w j * z.2 j = 0) ∧
    (∀ j, b j = true → w j = 0) ∧ energy w ≤ W

variable {E G : Type*} [Fintype E] [Fintype G]

lemma energy_nonneg (w : E → ℝ) : 0 ≤ energy w := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma pos_mono {S : Space E} {b : E → Bool} {W W' : ℝ}
    (h : Pos S b W) (hW : W ≤ W') : Pos S b W' := by
  obtain ⟨w, hw, hb, he⟩ := h
  exact ⟨w, hw, hb, he.trans hW⟩

lemma neg_mono {S : Space E} {b : E → Bool} {W W' : ℝ}
    (h : Neg S b W) (hW : W ≤ W') : Neg S b W' := by
  obtain ⟨w, hw, hb, he⟩ := h
  exact ⟨w, hw, hb, he.trans hW⟩

def leftFlow : Flow (E ⊕ G) →ₗ[ℝ] Flow E where
  toFun z := (z.1, fun j => z.2 (Sum.inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightFlow : Flow (E ⊕ G) →ₗ[ℝ] Flow G where
  toFun z := (z.1, fun j => z.2 (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Series: pass the same flow through both branches. -/
def series (S : Space E) (R : Space G) : Space (E ⊕ G) :=
  S.comap leftFlow ⊓ R.comap rightFlow

/-- Parallel: split the flow between disjoint branches. -/
def mergeFlow : (Flow E × Flow G) →ₗ[ℝ] Flow (E ⊕ G) where
  toFun z := (z.1.1 + z.2.1, Sum.elim z.1.2 z.2.2)
  map_add' x y := by
    apply Prod.ext
    · simp; ring
    · funext j; cases j <;> rfl
  map_smul' c x := by
    apply Prod.ext
    · simp [mul_add]
    · funext j; cases j <;> rfl

def parallel (S : Space E) (R : Space G) : Space (E ⊕ G) :=
  (S.prod R).map mergeFlow

lemma energy_sum (w : E → ℝ) (u : G → ℝ) :
    energy (Sum.elim w u) = energy w + energy u := by
  simp [energy, Fintype.sum_sum_type]

@[simp] lemma energy_zero : energy (0 : E → ℝ) = 0 := by simp [energy]

lemma pos_series {S : Space E} {R : Space G} {b : E → Bool} {c : G → Bool}
    {W V : ℝ} (hS : Pos S b W) (hR : Pos R c V) :
    Pos (series S R) (Sum.elim b c) (W + V) := by
  obtain ⟨w, hw, hb, hW⟩ := hS
  obtain ⟨v, hv, hc, hV⟩ := hR
  refine ⟨Sum.elim w v, ⟨hw, hv⟩, ?_, ?_⟩
  · intro j hj
    cases j with
    | inl i => exact hb i hj
    | inr i => exact hc i hj
  · rw [energy_sum]
    exact add_le_add hW hV

lemma neg_series_left {S : Space E} (R : Space G) {b : E → Bool} (c : G → Bool)
    {W : ℝ} (hS : Neg S b W) : Neg (series S R) (Sum.elim b c) W := by
  obtain ⟨w, hw, hb, hW⟩ := hS
  refine ⟨Sum.elim w 0, ?_, ?_, by simpa [energy_sum] using hW⟩
  · intro z hz
    rcases hz with ⟨h1, _⟩
    have hh := hw (leftFlow z) h1
    simpa [Fintype.sum_sum_type, leftFlow] using hh
  · intro j hj
    cases j with
    | inl i => exact hb i hj
    | inr i => rfl

lemma neg_series_right (S : Space E) {R : Space G} (b : E → Bool) {c : G → Bool}
    {V : ℝ} (hR : Neg R c V) : Neg (series S R) (Sum.elim b c) V := by
  obtain ⟨v, hv, hc, hV⟩ := hR
  refine ⟨Sum.elim 0 v, ?_, ?_, by simpa [energy_sum] using hV⟩
  · intro z hz
    rcases hz with ⟨_, h2⟩
    have hh := hv (rightFlow z) h2
    simpa [Fintype.sum_sum_type, rightFlow] using hh
  · intro j hj
    cases j with
    | inl i => rfl
    | inr i => exact hc i hj

lemma pos_parallel_left {S : Space E} (R : Space G) {b : E → Bool} (c : G → Bool)
    {W : ℝ} (hS : Pos S b W) : Pos (parallel S R) (Sum.elim b c) W := by
  obtain ⟨w, hw, hb, hW⟩ := hS
  refine ⟨Sum.elim w 0, ?_, ?_, by simpa [energy_sum] using hW⟩
  · refine ⟨((1, w), 0), ⟨hw, R.zero_mem⟩, ?_⟩
    simp [mergeFlow]
  · intro j hj
    cases j with
    | inl i => exact hb i hj
    | inr i => rfl

lemma pos_parallel_right (S : Space E) {R : Space G} (b : E → Bool) {c : G → Bool}
    {V : ℝ} (hR : Pos R c V) : Pos (parallel S R) (Sum.elim b c) V := by
  obtain ⟨v, hv, hc, hV⟩ := hR
  refine ⟨Sum.elim 0 v, ?_, ?_, by simpa [energy_sum] using hV⟩
  · refine ⟨(0, (1, v)), ⟨S.zero_mem, hv⟩, ?_⟩
    simp [mergeFlow]
  · intro j hj
    cases j with
    | inl i => rfl
    | inr i => exact hc i hj

lemma neg_parallel {S : Space E} {R : Space G} {b : E → Bool} {c : G → Bool}
    {W V : ℝ} (hS : Neg S b W) (hR : Neg R c V) :
    Neg (parallel S R) (Sum.elim b c) (W + V) := by
  obtain ⟨w, hw, hb, hW⟩ := hS
  obtain ⟨v, hv, hc, hV⟩ := hR
  refine ⟨Sum.elim w v, ?_, ?_, ?_⟩
  · rintro z ⟨⟨z1,z2⟩, ⟨hz1,hz2⟩, rfl⟩
    have h1 := hw z1 hz1
    have h2 := hv z2 hz2
    simp only [mergeFlow, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    linarith
  · intro j hj
    cases j with
    | inl i => exact hb i hj
    | inr i => exact hc i hj
  · rw [energy_sum]
    exact add_le_add hW hV

/-- Block in series: all coordinates carry equal weighted flow. -/
def seriesBlock (a : ℝ) : Space E where
  carrier := {z | ∀ j, z.2 j = a * z.1}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j; simp [hx j, hy j, mul_add]
  smul_mem' := by intro c x hx j; simp [hx j, mul_left_comm]

/-- Block in parallel: weighted sum of coordinates is total flow. -/
def parallelBlock (a : ℝ) : Space E where
  carrier := {z | z.1 = a * ∑ j, z.2 j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.1 = a * ∑ j, x.2 j at hx
    change y.1 = a * ∑ j, y.2 j at hy
    simp [hx, hy, Finset.sum_add_distrib, mul_add]
  smul_mem' := by
    intro c x hx
    change x.1 = a * ∑ j, x.2 j at hx
    change c * x.1 = a * ∑ j, c * x.2 j
    rw [hx, ← Finset.mul_sum]
    ring

def falseCount (b : E → Bool) : ℕ := (Finset.univ.filter fun j => b j = false).card

lemma energy_const (a : ℝ) : energy (fun _ : E => a) = (Fintype.card E : ℝ) * a^2 := by
  simp [energy]

lemma filtered_sum_const (b : E → Bool) (a : ℝ) :
    ∑ j : E, (if b j = false then a else 0) = (falseCount b : ℝ) * a := by
  rw [← Finset.sum_filter]
  simp [falseCount]

lemma energy_filtered (b : E → Bool) (a : ℝ) :
    energy (fun j => if b j = false then a else 0) = (falseCount b : ℝ) * a^2 := by
  simp only [energy, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  exact filtered_sum_const b (a^2)

lemma falseCount_zero_iff (b : E → Bool) : falseCount b = 0 ↔ ∀ j, b j = true := by
  simp [falseCount, Finset.filter_eq_empty_iff]

lemma seriesBlock_pos (a : ℝ) {b : E → Bool} (hb : ∀ j, b j = true) :
    Pos (seriesBlock a) b ((Fintype.card E : ℝ) * a^2) := by
  refine ⟨fun _ => a, ?_, ?_, by rw [energy_const]⟩
  · intro j
    simp
  · intro j h
    simp [hb j] at h

lemma seriesBlock_neg {a : ℝ} (ha : a ≠ 0) {b : E → Bool} (hk : 0 < falseCount b) :
    Neg (seriesBlock a) b ((falseCount b : ℝ) * (-1 / (a * falseCount b))^2) := by
  refine ⟨fun j => if b j = false then -1 / (a * falseCount b) else 0, ?_, ?_, ?_⟩
  · intro z hz
    change ∀ j, z.2 j = a * z.1 at hz
    simp_rw [hz, ← Finset.sum_mul, filtered_sum_const]
    have hk' : (falseCount b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    field_simp
    ring
  · intro j hj
    simp [hj]
  · rw [energy_filtered]

lemma parallelBlock_pos {a : ℝ} (ha : a ≠ 0) {b : E → Bool} (hk : 0 < falseCount b) :
    Pos (parallelBlock a) (fun j => !b j)
      ((falseCount b : ℝ) * (1 / (a * falseCount b))^2) := by
  refine ⟨fun j => if b j = false then 1 / (a * falseCount b) else 0, ?_, ?_, ?_⟩
  · change 1 = a * ∑ j : E, _
    rw [filtered_sum_const]
    have hk' : (falseCount b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    field_simp
  · intro j hj
    have h : b j = true := by simpa using hj
    simp [h]
  · rw [energy_filtered]

lemma parallelBlock_neg (a : ℝ) {b : E → Bool} (hb : ∀ j, b j = true) :
    Neg (parallelBlock a) (fun j => !b j) ((Fintype.card E : ℝ) * a^2) := by
  refine ⟨fun _ => -a, ?_, ?_, ?_⟩
  · intro z hz
    change z.1 = a * ∑ j, z.2 j at hz
    rw [hz, ← Finset.mul_sum]
    ring
  · intro j hj
    simp [hb j] at hj
  · simp [energy_const]

end
end AffineDecisionLists
