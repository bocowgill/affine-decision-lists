module

import Solution

open AffineDecisionLists
open scoped BigOperators

namespace AffineFixtures

def rows : Fin 3 → Bits 2 :=
  ![![1,0], ![0,1], ![1,0]]

def offset : Fin 3 → ZMod 2 := ![0,0,1]

def p : Bits 2 := ![1,1]

-- The first rule is inconsistent. The second contains a redundant affine
-- literal whose row duplicates the first dictionary row. The final rule
-- covers the remaining two assignments.
def rules : List (Rule (Fin 3)) :=
  [⟨{(0,0),(0,1)}, false⟩,
   ⟨{(0,0),(1,1),(2,1)}, true⟩,
   ⟨{(0,1),(1,0)}, true⟩,
   ⟨∅, false⟩]

lemma allSingleton {α : Type} (a : α) (P : α → Prop) :
    (∀ l ∈ ({a} : Finset α), P l) ↔ P a := by simp

theorem correct : ∀ x, evaluateAffinePartial rows offset rules x = some (target p x) := by
  intro x
  have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hc (x 0) with h0 | h0 <;> rcases hc (x 1) with h1 | h1 <;>
    simp only [evaluateAffinePartial, rules, List.foldr_cons, List.foldr_nil,
      affineTestHolds, Finset.forall_mem_insert, allSingleton] <;>
    simp [affineValue, rows, offset, target, pairing, p, Fin.sum_univ_two, h0, h1,
      show (1 : ZMod 2) + 1 = 0 by decide]

theorem p_nonzero : p ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [p] at hh

theorem distance_at_least_two : DistanceAtLeast rows p 2 := by
  intro w hw
  cases w with
  | nil => simp [wordVector] at hw; exact False.elim (p_nonzero hw.symm)
  | cons j w =>
    cases w with
    | nil =>
      have hh : rows j = p := by simpa [wordVector] using hw
      fin_cases j
      · have hj := congrFun hh 1
        norm_num [rows, p] at hj
      · have hj := congrFun hh 0
        norm_num [rows, p] at hj
      · have hj := congrFun hh 1
        norm_num [rows, p] at hj
    | cons j' w' => simp

theorem distance_exact : xorDistance rows p = 2 := by
  have hw : wordVector rows [0,1] = p := by
    funext i
    fin_cases i <;> simp [rows, p, wordVector]
  have hlo := xorDistance_min rows p [0,1] hw
  have hhi := distance_at_least_two
    (Classical.choose (xorDistance_spec rows p ⟨[0,1],hw⟩))
    (Classical.choose_spec (xorDistance_spec rows p ⟨[0,1],hw⟩)).1
  rw [(Classical.choose_spec (xorDistance_spec rows p ⟨[0,1],hw⟩)).2] at hhi
  exact le_antisymm hlo hhi

-- A noncovering list does not meet the theorem's premise.
example : evaluateAffinePartial rows offset [] 0 = none := rfl

-- Both an inconsistent rule and dependent literals occur in the checked list.
example : 2^2 ≤ 65536 * rules.length := by
  have hcorrect : ∀ x, evaluatePartial rows (rules.map (absorbOffset offset)) x = some (target p x) :=
    fun x => (absorbOffset_eval rows offset rules x).trans (correct x)
  simpa using covering_quadratic_lower_bound rows p p_nonzero 2 distance_at_least_two
    (rules.map (absorbOffset offset)) hcorrect

end AffineFixtures
