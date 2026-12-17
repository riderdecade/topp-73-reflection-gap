import ReflectionGap.Topp73PhFinal
import Mathlib.Analysis.Convex.Measure

/-! Compare both classes of motions with exactly the same tile conditions. -/

namespace Topp73Reflections

open MeasureTheory

/-- Both tiles lie in the triangle, have connected interiors and null boundaries,
and may touch along their boundaries. -/
def AdmissiblePair (h : ℝ) (K L : Set (ℝ × ℝ)) : Prop :=
  K ⊆ PH h ∧ L ⊆ PH h ∧
  IsConnected (interior K) ∧ IsConnected (interior L) ∧
  volume (frontier K) = 0 ∧ volume (frontier L) = 0 ∧
  Disjoint (interior K) (interior L)

private theorem half_interior {h x : ℝ} (hh : 0 < h) (hx : |x| = 1 / 4)
    {S : Set (ℝ × ℝ)} (hS : (x, h / 4) ∈ interior S) :
    (interior (PH h ∩ S)).Nonempty := by
  refine ⟨(x, h / 4), ?_⟩
  rw [interior_inter]
  refine ⟨?_, hS⟩
  rw [mem_interior]
  refine ⟨{p : ℝ × ℝ | 0 < p.2 ∧ h * |p.1| + p.2 < h}, ?_, ?_, ?_⟩
  · exact fun _ hp => ⟨hp.1.le, hp.2.le⟩
  · have hy : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hx' : IsOpen {p : ℝ × ℝ | h * |p.1| + p.2 < h} := isOpen_lt (by fun_prop) continuous_const
    exact hy.inter hx'
  · simp only [Set.mem_ofPred_eq, hx]
    constructor <;> linarith

theorem mirror_halves_admissible {h : ℝ} (hh : 0 < h) :
    AdmissiblePair h (halfLeft h) (halfRight h) := by
  obtain ⟨-, -, hl, hr, -, -, hnull⟩ := topp73_reflection_exact_cover hh
  have left : (interior (halfLeft h)).Nonempty := by
    apply half_interior (S := {p : ℝ × ℝ | p.1 ≤ 0}) (x := -(1 / 4)) hh (by norm_num)
    rw [mem_interior]
    exact ⟨{p : ℝ × ℝ | p.1 < 0}, fun p hp => (show p.1 < 0 from hp).le,
      isOpen_lt continuous_fst continuous_const, by norm_num⟩
  have right : (interior (halfRight h)).Nonempty := by
    apply half_interior (S := {p : ℝ × ℝ | 0 ≤ p.1}) (x := 1 / 4) hh (by norm_num)
    rw [mem_interior]
    exact ⟨{p : ℝ × ℝ | 0 < p.1}, fun p hp => (show 0 < p.1 from hp).le,
      isOpen_lt continuous_const continuous_fst, by norm_num⟩
  refine ⟨fun _ hp => hp.1, fun _ hp => hp.1, hl.interior.isConnected left,
    hr.interior.isConnected right, hl.addHaar_frontier volume, hr.addHaar_frontier volume, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hq
  have hpos := (isOpen_interior.inter isOpen_interior).measure_pos volume
    (show (interior (halfLeft h) ∩ interior (halfRight h)).Nonempty from ⟨p, hp, hq⟩)
  exact hpos.ne' (measure_mono_null (Set.inter_subset_inter interior_subset interior_subset) hnull)

/-- A mirror pair covers the whole triangle. For the very same admissibility
condition, every direct pair loses a positive amount depending only on h. -/
theorem topp73_reflection_separation {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    (AdmissiblePair h (halfLeft h) (refl '' halfLeft h) ∧
      halfLeft h ∪ refl '' halfLeft h = PH h) ∧
    (∃ ε > 0, ∀ (g : ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)),
      IsDirectIsometry g → AdmissiblePair h K (g '' K) →
      volume.real (K ∪ g '' K) + ε ≤ volume.real (PH h)) := by
  obtain ⟨hunion, himage, -⟩ := topp73_reflection_exact_cover hh
  obtain ⟨ε, hε, hbound⟩ := topp73_reflections_positive_gap_tile hh hh3
  rw [himage]
  refine ⟨⟨mirror_halves_admissible hh, hunion⟩, ε, hε, ?_⟩
  rintro g K hg ⟨hK, hL, hconn, -, hfr, -, hd⟩
  exact hbound g K hg hconn hfr hK hL hd

end Topp73Reflections
