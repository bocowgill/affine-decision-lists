module

public import Mathlib

@[expose] public section
/-! Finite binary characters and their filtration by actual dictionary labels. -/
namespace AffineDecisionLists

open BigOperators
noncomputable section

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def pairing {n : ℕ} (p x : Bits n) : ZMod 2 := ∑ i, p i * x i

def char {n : ℕ} (p x : Bits n) : ℝ := if pairing p x = 0 then 1 else -1

lemma pairing_add_left {n : ℕ} (p q x : Bits n) :
    pairing (p + q) x = pairing p x + pairing q x := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

lemma pairing_add_right {n : ℕ} (p x y : Bits n) :
    pairing p (x + y) = pairing p x + pairing p y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma char_add {n : ℕ} (p q x : Bits n) :
    char (p + q) x = char p x * char q x := by
  unfold char
  rw [pairing_add_left]
  generalize pairing p x = a
  generalize pairing q x = b
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

lemma char_add_input {n : ℕ} (p x y : Bits n) :
    char p (x + y) = char p x * char p y := by
  unfold char
  rw [pairing_add_right]
  generalize pairing p x = a
  generalize pairing p y = b
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

@[simp] lemma char_zero {n : ℕ} (x : Bits n) : char 0 x = 1 := by
  simp [char, pairing]

lemma char_sq {n : ℕ} (p x : Bits n) : char p x ^ 2 = 1 := by
  unfold char
  split <;> norm_num

lemma sum_char_eq_zero {n : ℕ} {p : Bits n} (hp : p ≠ 0) :
    ∑ x : Bits n, char p x = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  let y : Bits n := Pi.single i 1
  have hy : pairing p y = p i := by
    simp [pairing, y, Pi.single_apply, mul_ite]
  have hchar : char p y = -1 := by simp [char, hy, hi]
  have heq : ∑ x : Bits n, char p (x + y) = ∑ x : Bits n, char p x :=
    Equiv.sum_comp (Equiv.addRight y) (char p)
  simp only [char_add_input, hchar, mul_neg, mul_one, Finset.sum_neg_distrib] at heq
  linarith

lemma add_self_bits {n : ℕ} (p : Bits n) : p + p = 0 := by
  funext i
  change p i + p i = 0
  generalize p i = a
  fin_cases a <;> decide

lemma sum_char_mul_eq_zero {n : ℕ} {p q : Bits n} (h : p ≠ q) :
    ∑ x : Bits n, char p x * char q x = 0 := by
  simp only [← char_add]
  apply sum_char_eq_zero
  intro hpq
  apply h
  calc
    p = p + (q + q) := by rw [add_self_bits, add_zero]
    _ = (p + q) + q := by abel
    _ = q := by simp [hpq]

universe u
variable {ι : Type u} {n : ℕ}

/-- Each word uses actual labels of the dictionary. Repetition is allowed. -/
def wordVector (A : ι → Bits n) (w : List ι) : Bits n :=
  (w.map A).sum

@[simp] lemma wordVector_nil (A : ι → Bits n) : wordVector A [] = 0 := rfl

lemma wordVector_append (A : ι → Bits n) (u v : List ι) :
    wordVector A (u ++ v) = wordVector A u + wordVector A v := by
  simp [wordVector]

/-- No word shorter than ρ represents the target. -/
def DistanceAtLeast (A : ι → Bits n) (p : Bits n) (ρ : ℕ) : Prop :=
  ∀ w : List ι, wordVector A w = p → ρ ≤ w.length

/-- Real functions on the input space with Fourier frequencies writable
as words of length at most d over the actual dictionary. -/
def degreeSpace (A : ι → Bits n) (d : ℕ) : Submodule ℝ (Bits n → ℝ) :=
  Submodule.span ℝ {f | ∃ w : List ι, w.length ≤ d ∧ f = char (wordVector A w)}

lemma char_mem_degree (A : ι → Bits n) {d : ℕ} (w : List ι) (hw : w.length ≤ d) :
    char (wordVector A w) ∈ degreeSpace A d :=
  Submodule.subset_span ⟨w, hw, rfl⟩

lemma degree_mono (A : ι → Bits n) {d e : ℕ} (h : d ≤ e) :
    degreeSpace A d ≤ degreeSpace A e := by
  apply Submodule.span_mono
  rintro f ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

lemma constant_mem_degree (A : ι → Bits n) (d : ℕ) (c : ℝ) :
    (fun _ : Bits n => c) ∈ degreeSpace A d := by
  have h := char_mem_degree A (d := d) [] (by simp)
  simpa [Pi.smul_def] using (degreeSpace A d).smul_mem c h

lemma feature_mem_degree (A : ι → Bits n) (j : ι) :
    char (A j) ∈ degreeSpace A 1 := by
  simpa [wordVector] using char_mem_degree A [j] (d := 1) (by simp)

lemma char_mul_char (A : ι → Bits n) (u v : List ι) :
    char (wordVector A u) * char (wordVector A v) = char (wordVector A (u ++ v)) := by
  funext x
  simp [wordVector_append, char_add]

lemma degree_mul (A : ι → Bits n) {d e : ℕ} {f g : Bits n → ℝ}
    (hf : f ∈ degreeSpace A d) (hg : g ∈ degreeSpace A e) :
    f * g ∈ degreeSpace A (d + e) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨v, hv, rfl⟩ := hg
      rw [char_mul_char]
      exact char_mem_degree A _ (by simpa using Nat.add_le_add hu hv)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- Fourier correlation with a fixed target frequency as a linear map. -/
def correlation (p : Bits n) : (Bits n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, char p x * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem correlation_zero_of_degree (A : ι → Bits n) {p : Bits n} {ρ d : ℕ}
    (hρ : DistanceAtLeast A p ρ) (hd : d < ρ)
    {f : Bits n → ℝ} (hf : f ∈ degreeSpace A d) : correlation p f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, hw, rfl⟩ := hf
    change ∑ x : Bits n, char p x * char (wordVector A w) x = 0
    apply sum_char_mul_eq_zero
    intro h
    exact (not_le_of_gt (lt_of_le_of_lt hw hd)) (hρ w h.symm)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end
end AffineDecisionLists
