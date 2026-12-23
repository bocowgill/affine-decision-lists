module

public import Mathlib

@[expose] public section

/-! A quadratic lower bound for covering affine conjunction decision lists.
The distance counts actual dictionary labels in a shortest XOR word.
Each rule is a finite conjunction with a constant output. All rules count. -/

namespace AffineDecisionLists

open BigOperators
noncomputable section
universe u

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def pairing {n : ℕ} (p x : Bits n) : ZMod 2 := ∑ i, p i * x i

variable {ι : Type u} {n : ℕ}

def wordVector (A : ι → Bits n) (w : List ι) : Bits n :=
  (w.map A).sum

def DistanceAtLeast (A : ι → Bits n) (p : Bits n) (ρ : ℕ) : Prop :=
  ∀ w : List ι, wordVector A w = p → ρ ≤ w.length

abbrev Literal (ι : Type u) := ι × ZMod 2

def literal (A : ι → Bits n) (l : Literal ι) (x : Bits n) : Bool :=
  decide (pairing (A l.1) x = l.2)

structure Rule (ι : Type u) where
  test : Finset (Literal ι)
  label : Bool

def testHolds (A : ι → Bits n) (r : Rule ι) (x : Bits n) : Prop :=
  ∀ l ∈ r.test, pairing (A l.1) x = l.2

def evaluate (A : ι → Bits n) (d : Bool) (rules : List (Rule ι)) (x : Bits n) : Bool :=
  open Classical in
  rules.foldr (fun r v => if testHolds A r x then r.label else v) d

def target (p x : Bits n) : Bool := decide (pairing p x ≠ 0)

def evaluatePartial (A : ι → Bits n) (rules : List (Rule ι)) (x : Bits n) : Option Bool :=
  open Classical in
  rules.foldr (fun r v => if testHolds A r x then some r.label else v) none

def xorDistance (A : ι → Bits n) (p : Bits n) : ℕ :=
  sInf {k : ℕ | ∃ w : List ι, wordVector A w = p ∧ w.length = k}

def affineValue (A : ι → Bits n) (offset : ι → ZMod 2) (j : ι) (x : Bits n) : ZMod 2 :=
  pairing (A j) x + offset j

def affineTestHolds (A : ι → Bits n) (offset : ι → ZMod 2)
    (r : Rule ι) (x : Bits n) : Prop :=
  ∀ l ∈ r.test, affineValue A offset l.1 x = l.2

def evaluateAffinePartial (A : ι → Bits n) (offset : ι → ZMod 2)
    (rules : List (Rule ι)) (x : Bits n) : Option Bool :=
  open Classical in
  rules.foldr (fun r v => if affineTestHolds A offset r x then some r.label else v) none

theorem quadratic_lower_bound (A : ι → Bits n) (p : Bits n) (hp : p ≠ 0)
    (ρ : ℕ) (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι)) (d : Bool)
    (hcorrect : ∀ x, evaluate A d rules x = target p x) :
    ρ^2 ≤ 65536 * (rules.length+1) := by
  sorry

theorem covering_quadratic_lower_bound (A : ι → Bits n) (p : Bits n) (hp : p ≠ 0)
    (ρ : ℕ) (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι))
    (hcorrect : ∀ x, evaluatePartial A rules x = some (target p x)) :
    ρ^2 ≤ 65536 * rules.length := by
  sorry

theorem spanning_quadratic_lower_bound (A : ι → Bits n) (p : Bits n) (hp : p ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι))
    (hcorrect : ∀ x, evaluatePartial A rules x = some (target p x)) :
    (xorDistance A p)^2
      ≤ 65536 * rules.length := by
  sorry

theorem affine_quadratic_lower_bound (A : ι → Bits n) (offset : ι → ZMod 2)
    (p : Bits n) (hp : p ≠ 0)
    (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι))
    (hcorrect : ∀ x, evaluateAffinePartial A offset rules x = some (target p x)) :
    (xorDistance A p)^2
      ≤ 65536 * rules.length := by
  sorry

end
end AffineDecisionLists
