import ReflectionGap.Topp73ReflectionsGeneralTriangle
import ReflectionGap.Topp73GapCompactness

/-! The isosceles triangle `P_h = conv {(-1,0), (1,0), (0,h)}` as a set in `ℝ × ℝ`:
closedness, convexity, boundedness and nonempty interior, as inputs to the
compactness theorem for proper placements. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles

/-- The closed triangle `P_h`. -/
def PH (h : ℝ) : Set (ℝ × ℝ) := {p | realTriangleH h p}

theorem mem_PH {h : ℝ} {p : ℝ × ℝ} : p ∈ PH h ↔ 0 ≤ p.2 ∧ h * |p.1| + p.2 ≤ h := Iff.rfl

theorem isClosed_PH (h : ℝ) : IsClosed (PH h) := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | h * |p.1| + p.2 ≤ h} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

theorem convex_PH {h : ℝ} (hh : 0 ≤ h) : Convex ℝ (PH h) := realTriangleH_convex h hh

theorem bounded_PH {h : ℝ} (hh : 0 < h) :
    ∀ z ∈ PH h, |z.1| ≤ max 1 h ∧ |z.2| ≤ max 1 h := by
  rintro ⟨x, y⟩ ⟨hy, hb⟩
  simp only at hy hb ⊢
  have hx : |x| ≤ 1 := by
    by_contra hx
    push_neg at hx
    nlinarith [mul_pos hh (sub_pos.mpr hx)]
  refine ⟨hx.trans (le_max_left _ _), ?_⟩
  rw [abs_of_nonneg hy]
  have : y ≤ h := by nlinarith [mul_nonneg hh.le (abs_nonneg x)]
  exact this.trans (le_max_right _ _)

theorem interior_PH_nonempty {h : ℝ} (hh : 0 < h) : (interior (PH h)).Nonempty := by
  refine ⟨(0, h / 2), ?_⟩
  rw [mem_interior]
  refine ⟨{p : ℝ × ℝ | 0 < p.2 ∧ h * |p.1| + p.2 < h}, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1.le, hp.2.le⟩
  · have h3 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h4 : IsOpen {p : ℝ × ℝ | h * |p.1| + p.2 < h} :=
      isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => h * |p.1| + p.2) continuous_const
    exact h3.inter h4
  · simp only [Set.mem_setOf_eq, abs_zero, mul_zero, zero_add]
    constructor <;> linarith

#print axioms isClosed_PH
#print axioms convex_PH
#print axioms bounded_PH
#print axioms interior_PH_nonempty

end Topp73Reflections
