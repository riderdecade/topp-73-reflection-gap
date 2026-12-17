import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ReflectionGap

/- Verify the statements separately from their proofs. In particular, the gap
   precedes the choice of the motion and tile, and K need not be closed. -/

open Topp73Reflections MeasureTheory

example (h : ℝ) : PH h = {p | 0 ≤ p.2 ∧ h * |p.1| + p.2 ≤ h} := rfl

example (g : ℝ × ℝ → ℝ × ℝ) : IsDirectIsometry g ↔
    (∀ z w, sqd (g z) (g w) = sqd z w) ∧
    (∀ o p q, crossP (g o) (g p) (g q) = crossP o p q) := Iff.rfl

example {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    ∃ ε > 0, ∀ (g : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)), IsDirectIsometry g → IsOpen U →
      IsConnected U → U ⊆ PH h → g '' U ⊆ PH h → Disjoint U (g '' U) →
      volume.real (U ∪ g '' U) + ε ≤ volume.real (PH h) :=
  topp73_reflections_positive_gap hh hh3

example {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    ∃ ε > 0, ∀ (g : ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)), IsDirectIsometry g →
      IsConnected (interior K) → volume (frontier K) = 0 → K ⊆ PH h → g '' K ⊆ PH h →
      Disjoint (interior K) (interior (g '' K)) →
      volume.real (K ∪ g '' K) + ε ≤ volume.real (PH h) :=
  topp73_reflections_positive_gap_tile hh hh3

example {h : ℝ} (hh : 0 < h) :
    halfLeft h ∪ halfRight h = PH h ∧ refl '' halfLeft h = halfRight h ∧
      Convex ℝ (halfLeft h) ∧ Convex ℝ (halfRight h) ∧
      (∀ z w, sqd (refl z) (refl w) = sqd z w) ∧
      (∀ o p q, crossP (refl o) (refl p) (refl q) = -crossP o p q) ∧
      volume (halfLeft h ∩ halfRight h) = 0 :=
  topp73_reflection_exact_cover hh

example {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    (AdmissiblePair h (halfLeft h) (refl '' halfLeft h) ∧
      halfLeft h ∪ refl '' halfLeft h = PH h) ∧
    (∃ ε > 0, ∀ (g : ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)),
      IsDirectIsometry g → AdmissiblePair h K (g '' K) →
      volume.real (K ∪ g '' K) + ε ≤ volume.real (PH h)) :=
  topp73_reflection_separation hh hh3

#print axioms topp73_reflections_positive_gap
#print axioms topp73_reflections_positive_gap_tile
#print axioms topp73_reflection_exact_cover
#print axioms topp73_reflection_separation

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``topp73_reflections_positive_gap, ``topp73_reflections_positive_gap_tile,
            ``topp73_reflection_exact_cover, ``topp73_reflection_separation] do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless allowed.contains a do
        throwError "{n} depends on the non-standard axiom {a}"
  IO.println "ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS"
