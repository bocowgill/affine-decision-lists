module

public import AffineDecisionLists.Fourier
public import AffineDecisionLists.Witness

@[expose] public section

namespace AffineDecisionLists

open BigOperators
noncomputable section

variable {E X : Type*} [Fintype E] [Fintype X]

/-- Each coordinate can be flipped by a permutation of the input space,
leaving all the other coordinates unchanged. This supplies the relevant
unconditional counting identity without requiring independence across tests. -/
def HasToggles [DecidableEq E] (b : X → E → Bool) : Prop :=
  ∀ j : E, ∃ e : X ≃ X, ∀ x i, b (e x) i = if i = j then !b x i else b x i

lemma count_eq_sum (b : E → Bool) :
    (falseCount b : ℝ) = ∑ j : E, if b j = false then 1 else 0 := by
  rw [filtered_sum_const]
  ring

lemma trueCount_eq (b : E → Bool) :
    (∑ j : E, if b j = true then (1 : ℝ) else 0) = Fintype.card E - falseCount b := by
  rw [count_eq_sum]
  have h : (∑ j : E, ((if b j = true then (1 : ℝ) else 0) +
      (if b j = false then 1 else 0))) = Fintype.card E := by
    simp only [show ∀ j, (if b j = true then (1 : ℝ) else 0) +
      (if b j = false then 1 else 0) = 1 from fun j => by cases b j <;> norm_num]
    simp
  rw [Finset.sum_add_distrib] at h
  linarith

lemma count_toggle_of_true [DecidableEq E] {b c : E → Bool} {j : E}
    (h : ∀ i, c i = if i = j then !b i else b i) (hb : b j = true) :
    falseCount c = falseCount b + 1 := by
  have heq : Finset.univ.filter (fun i => c i = false) =
      insert j (Finset.univ.filter (fun i => b i = false)) := by
    ext i
    simp [h]
    by_cases hi : i = j
    · subst i
      simp [hb]
    · simp [hi]
  have hn : j ∉ Finset.univ.filter (fun i => b i = false) := by simp [hb]
  rw [falseCount, heq, Finset.card_insert_of_notMem hn]
  rfl

lemma count_toggle_of_false [DecidableEq E] {b c : E → Bool} {j : E}
    (h : ∀ i, c i = if i = j then !b i else b i) (hb : b j = false) :
    falseCount b = falseCount c + 1 := by
  apply count_toggle_of_true (j := j)
  · intro i
    by_cases hi : i = j
    · simp [h, hi]
    · simp [h, hi]
  · simp [h, hb]

lemma reciprocal_identity [DecidableEq E] (b : X → E → Bool) (ht : HasToggles b) :
    ∑ x : X, ((Fintype.card E : ℝ) - falseCount (b x)) / (falseCount (b x) + 1) =
      ∑ x : X, if falseCount (b x) = 0 then 0 else 1 := by
  classical
  calc
    _ = ∑ x : X, ∑ j : E, (if b x j = true then (1 : ℝ) else 0) / (falseCount (b x) + 1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_div, trueCount_eq]
    _ = ∑ j : E, ∑ x : X, (if b x j = true then (1 : ℝ) else 0) / (falseCount (b x) + 1) :=
      Finset.sum_comm
    _ = ∑ j : E, ∑ x : X, (if b x j = false then (1 : ℝ) else 0) / falseCount (b x) := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨e, he⟩ := ht j
      calc
        _ = ∑ x : X, (if b (e x) j = false then (1 : ℝ) else 0) / falseCount (b (e x)) := by
          apply Finset.sum_congr rfl
          intro x _
          cases hx : b x j with
          | false =>
            have hh := he x j
            simp [hx] at hh
            simp [hh]
          | true =>
            have hh := he x j
            simp [hx] at hh
            rw [count_toggle_of_true (he x) hx]
            push_cast
            simp [hh]
        _ = _ := Equiv.sum_comp e (fun x => (if b x j = false then (1 : ℝ) else 0) / falseCount (b x))
    _ = ∑ x : X, ∑ j : E, (if b x j = false then (1 : ℝ) else 0) / falseCount (b x) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_div, ← count_eq_sum]
      by_cases h : falseCount (b x) = 0
      · simp [h]
      · simp [h]

/-- The expected reciprocal failed-test cost is at most four.
Real division is total, so the summand is zero at K = 0. -/
theorem mean_failed_cost [DecidableEq E] (b : X → E → Bool) (ht : HasToggles b) :
    ∑ x : X, (Fintype.card E : ℝ) / falseCount (b x) ≤ 4 * Fintype.card X := by
  have h1 : ∑ x : X, ((Fintype.card E : ℝ) - falseCount (b x)) / (falseCount (b x) + 1)
      ≤ Fintype.card X := by
    rw [reciprocal_identity b ht]
    calc
      _ ≤ ∑ _ : X, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs <;> norm_num
      _ = _ := by simp
  have h2 : ∑ x : X, (falseCount (b x) : ℝ) / (falseCount (b x) + 1) ≤ Fintype.card X := by
    calc
      _ ≤ ∑ _ : X, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        apply (div_le_iff₀ (by positivity)).2
        linarith
      _ = _ := by simp
  calc
    _ ≤ ∑ x : X, (2 : ℝ) * ((Fintype.card E : ℝ) / (falseCount (b x) + 1)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hk : falseCount (b x) = 0
      · simp [hk]
      · have hpos : (0 : ℝ) < falseCount (b x) := by exact_mod_cast Nat.pos_of_ne_zero hk
        rw [← mul_div_assoc, div_le_div_iff₀ hpos (by positivity)]
        have hone : 1 ≤ (falseCount (b x) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        nlinarith [mul_nonneg (show 0 ≤ (Fintype.card E : ℝ) by positivity) (sub_nonneg.mpr hone)]
    _ = 2 * ((∑ x : X, ((Fintype.card E : ℝ) - falseCount (b x)) / (falseCount (b x) + 1)) +
              (∑ x : X, (falseCount (b x) : ℝ) / (falseCount (b x) + 1))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← add_div, sub_add_cancel]
    _ ≤ _ := by linarith

end
end AffineDecisionLists
