module

public import AffineDecisionLists.Approximation
public import AffineDecisionLists.Distribution

@[expose] public section

namespace AffineDecisionLists

open BigOperators
noncomputable section

universe u
variable {ι : Type u} {n : ℕ}

/-- A literal asserts a dictionary row has the specified parity. For an
affine bit the constant offset is absorbed into the specified parity. -/
abbrev Literal (ι : Type u) := ι × ZMod 2

def literal (A : ι → Bits n) (l : Literal ι) (x : Bits n) : Bool :=
  decide (pairing (A l.1) x = l.2)

structure Rule (ι : Type u) where
  test : Finset (Literal ι)
  label : Bool

def testHolds (A : ι → Bits n) (r : Rule ι) (x : Bits n) : Prop :=
  ∀ l ∈ r.test, pairing (A l.1) x = l.2

/-- First match, with an explicit final default. -/
def evaluate (A : ι → Bits n) (d : Bool) (rules : List (Rule ι)) (x : Bits n) : Bool :=
  open Classical in
  rules.foldr (fun r v => if testHolds A r x then r.label else v) d

lemma literal_sign_degree (A : ι → Bits n) (l : Literal ι) :
    (fun x => sign (literal A l x)) ∈ degreeSpace A 1 := by
  have h : l.2 = 0 ∨ l.2 = 1 := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h _
  rcases h with h | h
  · have heq : (fun x => sign (literal A l x)) = char (A l.1) := by
      funext x
      simp [literal, sign, h, char]
    rw [heq]
    exact feature_mem_degree A _
  · have heq : (fun x => sign (literal A l x)) = -char (A l.1) := by
      funext x
      simp only [literal, sign, h, char, Pi.neg_apply, decide_eq_true_eq]
      have hh : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hh (pairing (A l.1) x) with h' | h' <;> simp [h']
    rw [heq]
    exact Submodule.neg_mem _ (feature_mem_degree A _)

lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

lemma pairing_smul_left (c : ZMod 2) (p x : Bits n) :
    pairing (c • p) x = c * pairing p x := by
  simp [pairing, mul_assoc, Finset.mul_sum]

lemma pairing_eq_on_span {x y : Bits n} {B : Set (Bits n)}
    (h : ∀ b ∈ B, pairing b x = pairing b y) {a : Bits n}
    (ha : a ∈ Submodule.span (ZMod 2) B) : pairing a x = pairing a y := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp [pairing]
  | add a b _ _ h1 h2 => simp [pairing_add_left, h1, h2]
  | smul c a _ ha => simp [pairing_smul_left, ha]

/-- A consistent test is equivalent to a subset of its own literals whose
linear parts are linearly independent. The index type is a subtype of the
original literal type, so no new feature is created. -/
theorem test_basis (A : ι → Bits n) (r : Rule ι) {x0 : Bits n}
    (h0 : testHolds A r x0) :
    ∃ B : Set (Literal ι), B ⊆ (r.test : Set (Literal ι)) ∧
      LinearIndependent (ZMod 2) (fun l : B => A l.val.1) ∧
      ∀ x, testHolds A r x ↔ ∀ l : B, literal A l.val x = true := by
  classical
  let f : Literal ι → Bits n := fun l => A l.1
  have hEmpty : LinearIndepOn (ZMod 2) f (∅ : Set (Literal ι)) := linearIndepOn_empty _ _
  obtain ⟨B,hB,_,hspan,hind⟩ := exists_linearIndepOn_extension hEmpty
    (Set.empty_subset (r.test : Set (Literal ι)))
  refine ⟨B,hB,hind,?_⟩
  intro x
  constructor
  · intro hx l
    simpa [literal] using hx l.val (hB l.prop)
  · intro hx l hl
    have hB' : ∀ b ∈ f '' B, pairing b x = pairing b x0 := by
      rintro b ⟨l,hl,rfl⟩
      have hh := hx ⟨l,hl⟩
      simp [literal] at hh
      exact hh.trans (h0 l (hB hl)).symm
    have heq := pairing_eq_on_span hB' (hspan (Set.mem_image_of_mem f hl))
    exact heq.trans (h0 l hl)

/-- Independent actual rows admit individual literal toggles by translations. -/
lemma independent_toggles {E : Type*} [Fintype E] [DecidableEq E]
    (A : ι → Bits n) (l : E → Literal ι)
    (hlin : LinearIndependent (ZMod 2) (fun j => A (l j).1)) :
    HasToggles (fun x j => literal A (l j) x) := by
  classical
  let M : Matrix E (Fin n) (ZMod 2) := fun j => A (l j).1
  have hsurj : Function.Surjective M.mulVec := LinearIndependent.mulVec_surjective hlin
  intro j
  obtain ⟨y,hy⟩ := hsurj ((fun i => if i = j then (1 : ZMod 2) else 0))
  refine ⟨Equiv.addRight y, ?_⟩
  intro x i
  have hpair : pairing (A (l i).1) y = (if i = j then (1 : ZMod 2) else 0) := by
    exact congrFun hy i
  change literal A (l i) (x+y) = _
  unfold literal
  rw [pairing_add_right, hpair]
  by_cases h : i = j
  · subst i
    have hh : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hh (pairing (A (l j).1) x) with h1 | h1 <;>
      rcases hh (l j).2 with h2 | h2 <;>
      simp [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [h]

/-- A witness construction with an input-dependent energy envelope that
is at least s. Its mean bound counts only the number of proper rules. -/
structure ListProgram (A : ι → Bits n) (f : Bits n → Bool) (s : ℝ) (m : ℕ) where
  E : Type u
  [finiteE : Fintype E]
  [decE : DecidableEq E]
  S : Space E
  b : Bits n → E → Bool
  W : Bits n → ℝ
  degree : ∀ j, (fun x => sign (b x j)) ∈ degreeSpace A 1
  positive : ∀ x, f x = true → Pos S (b x) (W x)
  negative : ∀ x, f x = false → Neg S (b x) (W x)
  lower : ∀ x, s ≤ W x
  total : ∑ x, W x ≤ (Fintype.card (Bits n) : ℝ) * (s + 4 * m / s)

attribute [instance] ListProgram.finiteE ListProgram.decE

def defaultProgram (A : ι → Bits n) (d : Bool) {s : ℝ} (hs : 1 ≤ s) (m : ℕ) :
    ListProgram A (fun _ => d) s m where
  E := PUnit
  S := seriesBlock 1
  b := fun _ _ => d
  W := fun _ => s
  degree := fun _ => constant_mem_degree A 1 _
  positive := by
    intro x hx
    apply pos_mono (seriesBlock_pos (E := PUnit) 1 (fun _ => hx))
    simpa
  negative := by
    intro x hx
    have hk : falseCount (fun _ : PUnit => d) = 1 := by simp [falseCount, hx]
    apply neg_mono (seriesBlock_neg one_ne_zero (b := fun _ : PUnit => d) (by omega))
    simpa [hk] using hs
  lower := fun _ => le_rfl
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : 0 ≤ 4 * (m : ℝ) / s := by positivity
    linarith

/-- Reciprocal weights for a proper rule of rank r. -/
def blockScale (s : ℝ) (r : ℕ) : ℝ := Real.sqrt (s / r)

def failedCost {E : Type*} [Fintype E] (s : ℝ) (b : E → Bool) : ℝ :=
  (Fintype.card E : ℝ) / (s * falseCount b)

lemma failedCost_nonneg {E : Type*} [Fintype E] {s : ℝ} (hs : 0 ≤ s) (b : E → Bool) :
    0 ≤ failedCost s b := by unfold failedCost; positivity

lemma proper_block_costs {E : Type*} [Fintype E] {s : ℝ} (hs : 0 < s)
    (hr : 0 < Fintype.card E) (b : E → Bool) :
    let a := blockScale s (Fintype.card E)
    ((∀ j, b j = true) → Pos (seriesBlock a) b s ∧ Neg (parallelBlock a) (fun j => !b j) s) ∧
    ((¬ ∀ j, b j = true) →
      Neg (seriesBlock a) b (failedCost s b) ∧ Pos (parallelBlock a) (fun j => !b j) (failedCost s b)) := by
  dsimp only
  let a := blockScale s (Fintype.card E)
  have hr' : 0 < (Fintype.card E : ℝ) := by exact_mod_cast hr
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hs hr')
  have ha2 : a^2 = s / Fintype.card E := Real.sq_sqrt (by positivity)
  have hcost : (Fintype.card E : ℝ) * a^2 = s := by rw [ha2]; field_simp
  constructor
  · intro hb
    change Pos (seriesBlock a) b s ∧ Neg (parallelBlock a) (fun j => !b j) s
    rw [← hcost]
    exact ⟨seriesBlock_pos a hb, parallelBlock_neg a hb⟩
  · intro hb
    have hk : 0 < falseCount b := Nat.pos_of_ne_zero (by intro h; exact hb ((falseCount_zero_iff b).1 h))
    have hk' : 0 < (falseCount b : ℝ) := by exact_mod_cast hk
    have hcost' : (falseCount b : ℝ) * (1 / (a * falseCount b))^2 = failedCost s b := by
      have ha2' : a^2 * Fintype.card E = s := by linarith
      unfold failedCost
      field_simp
      nlinarith [ha2']
    have hcost'' : (falseCount b : ℝ) * (-1 / (a * falseCount b))^2 = failedCost s b := by
      rw [neg_div, neg_sq, hcost']
    rw [← hcost'']
    refine ⟨seriesBlock_neg (ne_of_gt ha) hk, ?_⟩
    rw [hcost'', ← hcost']
    exact parallelBlock_pos (ne_of_gt ha) hk


variable {E : Type u} [Fintype E] [DecidableEq E]

lemma total_extend (A : ι → Bits n) {f : Bits n → Bool} {s : ℝ} {m : ℕ}
    (hs : 0 < s) (P : ListProgram A f s m) (b : Bits n → E → Bool)
    (ht : HasToggles b) :
    ∑ x, (P.W x + failedCost s (b x)) ≤
      (Fintype.card (Bits n) : ℝ) * (s + 4 * (m + 1 : ℕ) / s) := by
  rw [Finset.sum_add_distrib]
  have h := mean_failed_cost b ht
  have he : ∑ x, failedCost s (b x) =
      (∑ x, (Fintype.card E : ℝ) / falseCount (b x)) / s := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    unfold failedCost
    rw [div_div, mul_comm s]
  rw [he, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (Fintype.card (Bits n) : ℝ) * (s + 4 * m / s) +
        (4 * Fintype.card (Bits n) : ℝ) / s :=
      add_le_add P.total (div_le_div_of_nonneg_right h hs.le)
    _ = _ := by ring

/-- Attach a label-one test, in parallel with the suffix. -/
def attachOne (A : ι → Bits n) {f : Bits n → Bool} {s : ℝ} {m : ℕ}
    (hs : 0 < s) (P : ListProgram A f s m) (b : Bits n → E → Bool)
    (hr : 0 < Fintype.card E) (ht : HasToggles b)
    (hd : ∀ j, (fun x => sign (b x j)) ∈ degreeSpace A 1) :
    ListProgram A (fun x => if ∀ j, b x j = true then true else f x) s (m+1) where
  E := E ⊕ P.E
  S := parallel (seriesBlock (blockScale s (Fintype.card E))) P.S
  b := fun x => Sum.elim (b x) (P.b x)
  W := fun x => P.W x + failedCost s (b x)
  degree := by
    intro j
    cases j
    · exact hd _
    · exact P.degree _
  positive := by
    intro x hx
    have hcost := proper_block_costs hs hr (b x)
    have hnon := failedCost_nonneg hs.le (b x)
    by_cases h : ∀ j, b x j = true
    · refine pos_mono (pos_parallel_left P.S (P.b x) (hcost.1 h).1) ?_
      linarith [P.lower x]
    · simp [h] at hx
      apply pos_mono (pos_parallel_right _ (b x) (P.positive x hx))
      linarith
  negative := by
    intro x hx
    have hcost := proper_block_costs hs hr (b x)
    by_cases h : ∀ j, b x j = true
    · simp [h] at hx
    · simp [h] at hx
      apply neg_mono (neg_parallel (hcost.2 h).1 (P.negative x hx))
      linarith
  lower := by intro x; linarith [P.lower x, failedCost_nonneg hs.le (b x)]
  total := total_extend A hs P b ht

/-- Attach a label-zero test, whose negated literals are in parallel;
that block is in series with the suffix. -/
def attachZero (A : ι → Bits n) {f : Bits n → Bool} {s : ℝ} {m : ℕ}
    (hs : 0 < s) (P : ListProgram A f s m) (b : Bits n → E → Bool)
    (hr : 0 < Fintype.card E) (ht : HasToggles b)
    (hd : ∀ j, (fun x => sign (b x j)) ∈ degreeSpace A 1) :
    ListProgram A (fun x => if ∀ j, b x j = true then false else f x) s (m+1) where
  E := E ⊕ P.E
  S := series (parallelBlock (blockScale s (Fintype.card E))) P.S
  b := fun x => Sum.elim (fun j => !b x j) (P.b x)
  W := fun x => P.W x + failedCost s (b x)
  degree := by
    intro j
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, sign_not]
      change -(fun x => sign (b x j)) ∈ degreeSpace A 1
      exact Submodule.neg_mem _ (hd j)
    | inr j => exact P.degree j
  positive := by
    intro x hx
    have hcost := proper_block_costs hs hr (b x)
    by_cases h : ∀ j, b x j = true
    · simp [h] at hx
    · simp [h] at hx
      apply pos_mono (pos_series (hcost.2 h).2 (P.positive x hx))
      linarith
  negative := by
    intro x hx
    have hcost := proper_block_costs hs hr (b x)
    have hnon := failedCost_nonneg hs.le (b x)
    by_cases h : ∀ j, b x j = true
    · refine neg_mono (neg_series_left P.S (P.b x) (hcost.1 h).2) ?_
      linarith [P.lower x]
    · simp [h] at hx
      apply neg_mono (neg_series_right _ (fun j => !b x j) (P.negative x hx))
      linarith
  lower := by intro x; linarith [P.lower x, failedCost_nonneg hs.le (b x)]
  total := total_extend A hs P b ht

def enlargeProgram (A : ι → Bits n) {f : Bits n → Bool} {s : ℝ} {m m' : ℕ}
    (hs : 0 < s) (P : ListProgram A f s m) (hm : m ≤ m') : ListProgram A f s m' where
  E := P.E
  S := P.S
  b := P.b
  W := P.W
  degree := P.degree
  positive := P.positive
  negative := P.negative
  lower := P.lower
  total := P.total.trans (by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    gcongr)

/-- Normalize each rule in place in the inductive construction. The raw
list can contain inconsistent tests, empty tests, and dependent literals. -/
theorem list_program (A : ι → Bits n) (d : Bool) (rules : List (Rule ι))
    {s : ℝ} (hs : 1 ≤ s) :
    Nonempty (ListProgram A (evaluate A d rules) s rules.length) := by
  classical
  have hs' : 0 < s := by linarith
  induction rules with
  | nil => exact ⟨defaultProgram A d hs 0⟩
  | cons r rs ih =>
    obtain ⟨P⟩ := ih
    by_cases hc : ∃ x, testHolds A r x
    · obtain ⟨x0,h0⟩ := hc
      obtain ⟨B,hB,hlin,hB'⟩ := test_basis A r h0
      have hFin : B.Finite := (r.test.finite_toSet).subset hB
      let _ : Fintype B := hFin.fintype
      let _ : DecidableEq B := Classical.decEq _
      let b : Bits n → B → Bool := fun x j => literal A j.val x
      have hd : ∀ j, (fun x => sign (b x j)) ∈ degreeSpace A 1 := fun j =>
        literal_sign_degree A j.val
      have ht := independent_toggles A (fun j : B => j.val) hlin
      by_cases hr : 0 < Fintype.card B
      · cases hl : r.label
        · have he : evaluate A d (r :: rs) =
              fun x => if ∀ j, b x j = true then false else evaluate A d rs x := by
            funext x
            simp [evaluate, hl, hB', b]
          rw [he]
          exact ⟨attachZero A hs' P b hr ht hd⟩
        · have he : evaluate A d (r :: rs) =
              fun x => if ∀ j, b x j = true then true else evaluate A d rs x := by
            funext x
            simp [evaluate, hl, hB', b]
          rw [he]
          exact ⟨attachOne A hs' P b hr ht hd⟩
      · have hempty : IsEmpty B := Fintype.card_eq_zero_iff.mp (by omega)
        have he : evaluate A d (r :: rs) = fun _ => r.label := by
          funext x
          have hh : testHolds A r x := (hB' x).2 (fun j => isEmptyElim j)
          simp [evaluate, hh]
        rw [he]
        exact ⟨defaultProgram A r.label hs _⟩
    · push Not at hc
      have he : evaluate A d (r :: rs) = evaluate A d rs := by
        funext x
        simp [evaluate, hc]
      rw [he]
      exact ⟨enlargeProgram A hs' P (by simp)⟩

end
end AffineDecisionLists
