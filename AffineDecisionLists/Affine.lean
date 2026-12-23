module

public import AffineDecisionLists.LowerBound

@[expose] public section

/-! Transport the result from linear-row literals to actual affine
features, including arbitrary offsets and repeated feature labels. -/
namespace AffineDecisionLists

noncomputable section
universe u
variable {ι : Type u} {n : ℕ}

def affineValue (A : ι → Bits n) (offset : ι → ZMod 2) (j : ι) (x : Bits n) : ZMod 2 :=
  pairing (A j) x + offset j

def affineTestHolds (A : ι → Bits n) (offset : ι → ZMod 2)
    (r : Rule ι) (x : Bits n) : Prop :=
  ∀ l ∈ r.test, affineValue A offset l.1 x = l.2

def evaluateAffinePartial (A : ι → Bits n) (offset : ι → ZMod 2)
    (rules : List (Rule ι)) (x : Bits n) : Option Bool :=
  open Classical in
  rules.foldr (fun r v => if affineTestHolds A offset r x then some r.label else v) none

def absorbOffset (offset : ι → ZMod 2) (r : Rule ι) : Rule ι :=
  open Classical in
  ⟨r.test.image (fun l => (l.1, l.2 - offset l.1)), r.label⟩

lemma absorbOffset_test (A : ι → Bits n) (offset : ι → ZMod 2) (r : Rule ι) (x : Bits n) :
    testHolds A (absorbOffset offset r) x ↔ affineTestHolds A offset r x := by
  classical
  constructor
  · intro h l hl
    have hm : (l.1, l.2 - offset l.1) ∈ (absorbOffset offset r).test :=
      Finset.mem_image.mpr ⟨l, hl, rfl⟩
    have hh := h _ hm
    change pairing (A l.1) x = l.2 - offset l.1 at hh
    exact eq_sub_iff_add_eq.mp hh
  · intro h l hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    exact eq_sub_iff_add_eq.mpr (h j hj)

lemma absorbOffset_eval (A : ι → Bits n) (offset : ι → ZMod 2)
    (rules : List (Rule ι)) (x : Bits n) :
    evaluatePartial A (rules.map (absorbOffset offset)) x =
      evaluateAffinePartial A offset rules x := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    by_cases hr : affineTestHolds A offset r x
    · have hl := (absorbOffset_test A offset r x).mpr hr
      simp only [List.map_cons, evaluatePartial, evaluateAffinePartial, List.foldr_cons, ite_eq_left hr, ite_eq_left hl]
      rfl
    · have hl : ¬ testHolds A (absorbOffset offset r) x := fun h => hr ((absorbOffset_test A offset r x).mp h)
      simp only [List.map_cons, evaluatePartial, evaluateAffinePartial, List.foldr_cons,
        ite_eq_right hr, ite_eq_right hl]
      exact ih

/-- For a finite spanning dictionary of affine features, every covering
first-match conjunction decision list computing the target parity has
at least ρ²/65536 rules, where ρ is the shortest XOR of actual linear
parts (including all rule labels and the last/default rule in the count).
The statement also permits an infinite dictionary, since each list is finite. -/
theorem affine_quadratic_lower_bound (A : ι → Bits n) (offset : ι → ZMod 2)
    (p : Bits n) (hp : p ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι))
    (hcorrect : ∀ x, evaluateAffinePartial A offset rules x = some (target p x)) :
    (xorDistance A p)^2
      ≤ 65536 * rules.length := by
  have h := spanning_quadratic_lower_bound A p hp hspan (rules.map (absorbOffset offset))
    (fun x => (absorbOffset_eval A offset rules x).trans (hcorrect x))
  simpa using h

end
end AffineDecisionLists
