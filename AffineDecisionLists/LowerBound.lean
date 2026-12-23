module

public import AffineDecisionLists.Rules

@[expose] public section

namespace AffineDecisionLists

open BigOperators
noncomputable section

universe u
variable {ι : Type u} {n : ℕ}

/-- The target output is the parity of the target row. -/
def target (p x : Bits n) : Bool := decide (pairing p x ≠ 0)

def error (f : Bool) (q : ℝ) : ℝ := if f then 1-q else q

lemma error_character (p x : Bits n) (q : ℝ) :
    error (target p x) q = (1 - char p x)/2 + char p x * q := by
  by_cases h : pairing p x = 0 <;> simp [error, target, char, h]; ring

lemma total_error_eq (p : Bits n) (hp : p ≠ 0) (q : Bits n → ℝ) :
    ∑ x, error (target p x) (q x) = (Fintype.card (Bits n) : ℝ)/2 + correlation p q := by
  simp only [error_character, Finset.sum_add_distrib]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_char_eq_zero hp]
  simp [correlation]


/-- The averaged reflection polynomial forces a short dictionary word.
The list program has a mean witness energy depending on the rule count. -/
theorem distance_bound_of_program (A : ι → Bits n) {p : Bits n} (hp : p ≠ 0)
    {ρ s m : ℕ} (hρ : DistanceAtLeast A p ρ) (hs : 1 ≤ s) (hm : m ≤ s^2)
    (P : ListProgram A (target p) s m) :
    ρ ≤ 128*s := by
  classical
  let T : ℕ := 64*s
  let a := Real.sqrt (T : ℝ)
  let q : Bits n → ℝ := fun x => approx P.S a T (P.b x)
  have hT : 0 < T := by dsimp [T]; omega
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have ha2 : a^2 = T := Real.sq_sqrt (by positivity)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := by linarith
  have hm' : (m : ℝ) ≤ (s : ℝ)^2 := by exact_mod_cast hm
  have hT64 : (64 : ℝ) ≤ T := by dsimp [T]; push_cast; linarith
  have hTval : (T : ℝ) = 64 * (s : ℝ) := by simp [T]
  have hW : ∑ x, P.W x ≤ (Fintype.card (Bits n) : ℝ) * (5 * s) := by
    apply P.total.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : (4 * (m : ℝ)) / s ≤ 4 * s := by
      apply (div_le_iff₀ hspos).2
      nlinarith
    linarith
  have hpoint : ∀ x, error (target p x) (q x) ≤ P.W x / T + 1/(T : ℝ)^2 := by
    intro x
    cases h : target p x with
    | false =>
      have hh := approx_negative_error (P.negative x h) ha hT
      rw [ha2] at hh
      simp only [error, Bool.false_eq_true, ite_false]
      change _ ≤ _ at hh
      have he : (1 + (T : ℝ)*P.W x)/(T : ℝ)^2 =
          P.W x / T + 1/(T : ℝ)^2 := by
        field_simp
        ring
      exact hh.trans_eq he
    | true =>
      have hh := approx_positive_error (P.positive x h) ha hT
      rw [ha2] at hh
      simp only [error, ite_true]
      exact hh.trans (le_add_of_nonneg_right (by positivity))
  have hsum : ∑ x, error (target p x) (q x) ≤
      (Fintype.card (Bits n) : ℝ) * (5/64 + 1/4096) := by
    calc
      _ ≤ ∑ x, (P.W x / T + 1/(T : ℝ)^2) := Finset.sum_le_sum fun x _ => hpoint x
      _ = (∑ x, P.W x) / T + (Fintype.card (Bits n) : ℝ) * (1/(T : ℝ)^2) := by
        simp [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (Fintype.card (Bits n) : ℝ) * (5 * s) / T +
          (Fintype.card (Bits n) : ℝ) * (1/4096) := by
        apply add_le_add (div_le_div_of_nonneg_right hW hT'.le)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith
      _ = _ := by
        rw [hTval]
        field_simp
  by_contra! hbad
  have hdeg := approx_degree A P.S a P.b P.degree T
  have hz := correlation_zero_of_degree A hρ (d := T+T) (by dsimp [T]; omega) hdeg
  change correlation p q = 0 at hz
  rw [total_error_eq p hp q, hz, add_zero] at hsum
  have hc : 0 < (Fintype.card (Bits n) : ℝ) := by positivity
  linarith

/-- The number of rules, including the final default, is at least
ρ² / 65536. There is no independence, width, or regularity assumption
on the dictionary or the raw rules. -/
theorem quadratic_lower_bound (A : ι → Bits n) (p : Bits n) (hp : p ≠ 0)
    (ρ : ℕ) (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι)) (d : Bool)
    (hcorrect : ∀ x, evaluate A d rules x = target p x) :
    ρ^2 ≤ 65536 * (rules.length+1) := by
  let L := rules.length + 1
  let s := Nat.sqrt L + 1
  have hL : 0 < L := by dsimp [L]; omega
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hm : rules.length ≤ s^2 :=
    (Nat.le_of_lt (show rules.length < L by dsimp [L]; omega)).trans
      (Nat.le_of_lt (Nat.lt_succ_sqrt' L))
  obtain ⟨P⟩ := list_program A d rules (s := (s : ℝ)) (by exact_mod_cast hs)
  have he : evaluate A d rules = target p := funext hcorrect
  rw [he] at P
  have hshort := distance_bound_of_program A hp hρ hs hm P
  have hroot : 1 ≤ Nat.sqrt L := Nat.sqrt_pos.mpr hL
  have hsq : s^2 ≤ 4*L := by
    have hh : s ≤ 2*Nat.sqrt L := by dsimp [s]; omega
    calc
      _ ≤ (2*Nat.sqrt L)^2 := Nat.pow_le_pow_left hh _
      _ = 4*(Nat.sqrt L)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' L)
  calc
    _ ≤ (128*s)^2 := Nat.pow_le_pow_left hshort _
    _ = 16384*s^2 := by ring
    _ ≤ 16384*(4*L) := Nat.mul_le_mul_left _ hsq
    _ = _ := by change 16384*(4*L) = 65536*L; ring

/-- A list with no explicit default returns the first matching rule,
or none if the input is not covered. -/
def evaluatePartial (A : ι → Bits n) (rules : List (Rule ι)) (x : Bits n) : Option Bool :=
  open Classical in
  rules.foldr (fun r v => if testHolds A r x then some r.label else v) none

lemma partial_append_last (A : ι → Bits n) (rs : List (Rule ι)) (r : Rule ι)
    (x : Bits n) (b : Bool) (h : evaluatePartial A (rs ++ [r]) x = some b) :
    evaluate A r.label rs x = b := by
  induction rs with
  | nil =>
    by_cases hr : testHolds A r x <;> simp [evaluatePartial, evaluate, hr] at h ⊢
    exact h
  | cons r' rs ih =>
    by_cases hr : testHolds A r' x
    · simpa [evaluatePartial, evaluate, hr] using h
    · simp only [List.cons_append, evaluatePartial, List.foldr_cons, ite_eq_right hr] at h
      have hh : evaluatePartial A (rs ++ [r]) x = some b := h
      simpa [evaluate, hr] using ih hh

/-- Original covering-list formulation, counting every raw rule. -/
theorem covering_quadratic_lower_bound (A : ι → Bits n) (p : Bits n) (hp : p ≠ 0)
    (ρ : ℕ) (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι))
    (hcorrect : ∀ x, evaluatePartial A rules x = some (target p x)) :
    ρ^2 ≤ 65536 * rules.length := by
  have hn : rules ≠ [] := by
    intro h
    have hh := hcorrect 0
    simp [h, evaluatePartial] at hh
  let rs := rules.dropLast
  let r := rules.getLast hn
  have he : rs ++ [r] = rules := List.dropLast_append_getLast hn
  have hc : ∀ x, evaluate A r.label rs x = target p x := fun x =>
    partial_append_last A rs r x _ (by rw [he]; exact hcorrect x)
  have hb := quadratic_lower_bound A p hp ρ hρ rs r.label hc
  rw [← he]
  simpa using hb

/-- Spanning implies representability by an actual dictionary word. -/
theorem exists_word_of_mem_span (A : ι → Bits n) {p : Bits n}
    (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    ∃ w : List ι, wordVector A w = p := by
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    exact ⟨[j], by simp [wordVector]⟩
  | zero => exact ⟨[], rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u++v, by simp [wordVector_append, hu, hv]⟩
  | smul c a _ ha =>
    have hh : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hh c with rfl | rfl
    · exact ⟨[], by simp⟩
    · simpa using ha

/-- The minimum actual-label word length, attained whenever the target
is in the span. The natural infimum is zero on the empty set. -/
def xorDistance (A : ι → Bits n) (p : Bits n) : ℕ :=
  sInf {k : ℕ | ∃ w : List ι, wordVector A w = p ∧ w.length = k}

lemma xorDistance_spec (A : ι → Bits n) (p : Bits n) (h : ∃ w : List ι, wordVector A w = p) :
    ∃ w : List ι, wordVector A w = p ∧ w.length = xorDistance A p := by
  obtain ⟨w,hw⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ v : List ι, wordVector A v = p ∧ v.length = k})
    ⟨w.length,w,hw,rfl⟩

lemma xorDistance_min (A : ι → Bits n) (p : Bits n) :
    DistanceAtLeast A p (xorDistance A p) := by
  intro w hw
  exact Nat.sInf_le ⟨w,hw,rfl⟩

/-- Spanning dictionary formulation with the exact minimum representation
length. Constants of affine features are absorbed in the raw literals. -/
theorem spanning_quadratic_lower_bound (A : ι → Bits n) (p : Bits n) (hp : p ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι))
    (hcorrect : ∀ x, evaluatePartial A rules x = some (target p x)) :
    (xorDistance A p)^2
      ≤ 65536 * rules.length := by
  have _attained := xorDistance_spec A p (exists_word_of_mem_span A (by rw [hspan]; trivial))
  exact covering_quadratic_lower_bound A p hp _ (xorDistance_min A p) rules hcorrect

end
end AffineDecisionLists
