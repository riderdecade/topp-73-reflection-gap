import Mathlib

/-!
An exact rational certificate for the h = 2 triangle in Section 2(10).
The orientation-preserving rotation considered in the three-farthest-vertices
case has a genuine point of the triangle whose forward and inverse images
both lie outside it. This is one geometric case, not the positive-area-gap
theorem for arbitrary direct isometries and connected tiles.
-/

namespace Topp73Reflections

abbrev RatPoint := ℚ × ℚ

def triangle2 (p : RatPoint) : Prop :=
  0 ≤ p.2 ∧ 2 * |p.1| + p.2 ≤ 2

def forward (p : RatPoint) : RatPoint :=
  ((-3 * p.1 - 4 * (p.2 - 3 / 4)) / 5,
    3 / 4 + (4 * p.1 - 3 * (p.2 - 3 / 4)) / 5)

def backward (p : RatPoint) : RatPoint :=
  ((-3 * p.1 + 4 * (p.2 - 3 / 4)) / 5,
    3 / 4 + (-4 * p.1 - 3 * (p.2 - 3 / 4)) / 5)

def sqDist (p q : RatPoint) : ℚ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def crossFrom (o p q : RatPoint) : ℚ :=
  (p.1 - o.1) * (q.2 - o.2) - (p.2 - o.2) * (q.1 - o.1)

/-- The maps are inverse affine rotations of the rational plane. -/
theorem forward_backward (p : RatPoint) : forward (backward p) = p := by
  apply Prod.ext <;> dsimp [forward, backward] <;> ring

theorem backward_forward (p : RatPoint) : backward (forward p) = p := by
  apply Prod.ext <;> dsimp [forward, backward] <;> ring

/-- Exact distance and orientation preservation, avoiding numerical angles. -/
theorem forward_sqDist (p q : RatPoint) :
    sqDist (forward p) (forward q) = sqDist p q := by
  dsimp [sqDist, forward]
  ring

theorem forward_crossFrom (o p q : RatPoint) :
    crossFrom (forward o) (forward p) (forward q) =
      crossFrom o p q := by
  dsimp [crossFrom, forward]
  ring

def baseLeft : RatPoint := (-1, 0)
def apex : RatPoint := (0, 2)
def uncoveredWitness : RatPoint := (-1 / 2, 0)

theorem forward_apex : forward apex = baseLeft := by
  norm_num [forward, apex, baseLeft]

theorem uncoveredWitness_mem : triangle2 uncoveredWitness := by
  norm_num [triangle2, uncoveredWitness]

theorem forward_uncoveredWitness_not_mem :
    ¬ triangle2 (forward uncoveredWitness) := by
  norm_num [triangle2, forward, uncoveredWitness]

theorem backward_uncoveredWitness_not_mem :
    ¬ triangle2 (backward uncoveredWitness) := by
  norm_num [triangle2, backward, uncoveredWitness]

/-- The specific nontrivial direct isometry forced by the three-vertex case
cannot satisfy the limiting covering condition P ⊆ gP ∪ g⁻¹P. -/
theorem three_vertex_rotation_fails_coverage :
    ∃ x : RatPoint,
      triangle2 x ∧ ¬ triangle2 (forward x) ∧
        ¬ triangle2 (backward x) :=
  ⟨uncoveredWitness, uncoveredWitness_mem,
    forward_uncoveredWitness_not_mem,
    backward_uncoveredWitness_not_mem⟩

abbrev RealPoint := ℝ × ℝ

def realTriangle2 (p : RealPoint) : Prop :=
  0 ≤ p.2 ∧ 2 * |p.1| + p.2 ≤ 2

theorem realTriangle2_iff_linear (p : RealPoint) :
    realTriangle2 p ↔
      0 ≤ p.2 ∧ 2 * p.1 + p.2 ≤ 2 ∧ -2 * p.1 + p.2 ≤ 2 := by
  constructor
  · rintro ⟨h0, hb⟩
    exact ⟨h0, by nlinarith [le_abs_self p.1],
      by nlinarith [neg_le_abs p.1]⟩
  · rintro ⟨h0, hplus, hminus⟩
    constructor
    · exact h0
    · rcases le_total 0 p.1 with hx | hx
      · rw [abs_of_nonneg hx]
        nlinarith
      · rw [abs_of_nonpos hx]
        nlinarith

noncomputable def realForward (p : RealPoint) : RealPoint :=
  ((-3 * p.1 - 4 * (p.2 - 3 / 4)) / 5,
    3 / 4 + (4 * p.1 - 3 * (p.2 - 3 / 4)) / 5)

noncomputable def realBackward (p : RealPoint) : RealPoint :=
  ((-3 * p.1 + 4 * (p.2 - 3 / 4)) / 5,
    3 / 4 + (-4 * p.1 - 3 * (p.2 - 3 / 4)) / 5)

def realSqDist (p q : RealPoint) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def realCrossFrom (o p q : RealPoint) : ℝ :=
  (p.1 - o.1) * (q.2 - o.2) - (p.2 - o.2) * (q.1 - o.1)

theorem realForward_backward (p : RealPoint) :
    realForward (realBackward p) = p := by
  apply Prod.ext <;> dsimp [realForward, realBackward] <;> ring

theorem realBackward_forward (p : RealPoint) :
    realBackward (realForward p) = p := by
  apply Prod.ext <;> dsimp [realForward, realBackward] <;> ring

theorem realForward_sqDist (p q : RealPoint) :
    realSqDist (realForward p) (realForward q) = realSqDist p q := by
  dsimp [realSqDist, realForward]
  ring

theorem realForward_crossFrom (o p q : RealPoint) :
    realCrossFrom (realForward o) (realForward p) (realForward q) =
      realCrossFrom o p q := by
  dsimp [realCrossFrom, realForward]
  ring

theorem real_three_vertex_rotation_fails_coverage :
    ∃ x : RealPoint,
      realTriangle2 x ∧ ¬ realTriangle2 (realForward x) ∧
        ¬ realTriangle2 (realBackward x) := by
  refine ⟨(-1 / 2, 0), ?_, ?_, ?_⟩
  all_goals norm_num [realTriangle2, realForward, realBackward]

/-- The two closed half-triangles obtained by cutting on the vertical axis. -/
def realLeftHalf (p : RealPoint) : Prop :=
  realTriangle2 p ∧ p.1 ≤ 0

def realRightHalf (p : RealPoint) : Prop :=
  realTriangle2 p ∧ 0 ≤ p.1

def realReflection (p : RealPoint) : RealPoint := (-p.1, p.2)

theorem realReflection_sqDist (p q : RealPoint) :
    realSqDist (realReflection p) (realReflection q) = realSqDist p q := by
  dsimp [realSqDist, realReflection]
  ring

theorem realReflection_reverses_orientation (o p q : RealPoint) :
    realCrossFrom (realReflection o) (realReflection p) (realReflection q) =
      -realCrossFrom o p q := by
  dsimp [realCrossFrom, realReflection]
  ring

theorem realReflection_involutive (p : RealPoint) :
    realReflection (realReflection p) = p := by
  cases p
  simp [realReflection]

theorem realReflection_preserves_triangle (p : RealPoint) :
    realTriangle2 (realReflection p) ↔ realTriangle2 p := by
  simp [realTriangle2, realReflection]

theorem realReflection_exchanges_halves (p : RealPoint) :
    realLeftHalf (realReflection p) ↔ realRightHalf p := by
  change (realTriangle2 (realReflection p) ∧ -p.1 ≤ 0) ↔
    (realTriangle2 p ∧ 0 ≤ p.1)
  constructor
  · rintro ⟨ht, hx⟩
    exact ⟨(realReflection_preserves_triangle p).mp ht, neg_nonpos.mp hx⟩
  · rintro ⟨ht, hx⟩
    exact ⟨(realReflection_preserves_triangle p).mpr ht, neg_nonpos.mpr hx⟩

theorem realTriangle2_union_halves (p : RealPoint) :
    realTriangle2 p ↔ realLeftHalf p ∨ realRightHalf p := by
  simp only [realLeftHalf, realRightHalf]
  constructor
  · intro hp
    rcases le_total p.1 0 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

theorem real_halves_overlap_only_on_axis (p : RealPoint)
    (hl : realLeftHalf p) (hr : realRightHalf p) : p.1 = 0 := by
  exact le_antisymm hl.2 hr.2

def realTranslate (p t : RealPoint) : RealPoint := (p.1 + t.1, p.2 + t.2)

theorem realTriangle2_not_mem_below (x y : ℝ) (hy : y < 0) :
    ¬ realTriangle2 (x, y) := by
  intro h
  exact (not_le.mpr hy) h.1

theorem realTriangle2_not_mem_right (x y : ℝ) (hx : 1 ≤ x) (hy : 0 < y) :
    ¬ realTriangle2 (x, y) := by
  rintro ⟨_, hb⟩
  have hxa : x ≤ |x| := le_abs_self x
  nlinarith

theorem realTriangle2_not_mem_left (x y : ℝ) (hx : x ≤ -1) (hy : 0 < y) :
    ¬ realTriangle2 (x, y) := by
  rintro ⟨_, hb⟩
  have hxa : -x ≤ |x| := neg_le_abs x
  nlinarith

/-- Every nonzero translation violates the necessary two-sided coverage
condition at one of the three actual vertices of the h=2 triangle. -/
theorem real_nonzero_translation_fails_coverage (t : RealPoint) (ht : t ≠ (0, 0)) :
    ∃ p : RealPoint, realTriangle2 p ∧
      ¬ realTriangle2 (realTranslate p t) ∧
      ¬ realTriangle2 (realTranslate p (-t.1, -t.2)) := by
  rcases t with ⟨a, b⟩
  simp only [realTranslate] at *
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rcases le_total a 0 with ha | ha
    · refine ⟨(1, 0), by norm_num [realTriangle2], ?_, ?_⟩
      · apply realTriangle2_not_mem_below
        simpa [realTranslate] using hb
      · apply realTriangle2_not_mem_right
        · change 1 ≤ 1 - a
          linarith
        · simpa using (show 0 < -b by linarith)
    · refine ⟨(-1, 0), by norm_num [realTriangle2], ?_, ?_⟩
      · apply realTriangle2_not_mem_below
        simpa [realTranslate] using hb
      · apply realTriangle2_not_mem_left
        · change -1 - a ≤ -1
          linarith
        · simpa using (show 0 < -b by linarith)
  · have ha : a ≠ 0 := by
      intro ha
      apply ht
      exact Prod.ext ha hb
    refine ⟨(0, 2), by norm_num [realTriangle2], ?_, ?_⟩
    · simp only [realTriangle2, zero_add]
      intro h
      have hpos : 0 < |a| := abs_pos.mpr ha
      nlinarith [h.2]
    · simp only [realTriangle2, zero_add]
      intro h
      have hpos : 0 < |-a| := abs_pos.mpr (neg_ne_zero.mpr ha)
      nlinarith [h.2]
  · rcases le_total a 0 with ha | ha
    · refine ⟨(-1, 0), by norm_num [realTriangle2], ?_, ?_⟩
      · apply realTriangle2_not_mem_left
        · change -1 + a ≤ -1
          linarith
        · simpa using hb
      · apply realTriangle2_not_mem_below
        simpa using (show -b < 0 by linarith)
    · refine ⟨(1, 0), by norm_num [realTriangle2], ?_, ?_⟩
      · apply realTriangle2_not_mem_right
        · change 1 ≤ 1 + a
          linarith
        · simpa using hb
      · apply realTriangle2_not_mem_below
        simpa using (show -b < 0 by linarith)

#print axioms forward_backward
#print axioms backward_forward
#print axioms forward_sqDist
#print axioms forward_crossFrom
#print axioms three_vertex_rotation_fails_coverage
#print axioms realForward_backward
#print axioms realTriangle2_iff_linear
#print axioms realBackward_forward
#print axioms realForward_sqDist
#print axioms realForward_crossFrom
#print axioms real_three_vertex_rotation_fails_coverage
#print axioms realReflection_involutive
#print axioms realReflection_sqDist
#print axioms realReflection_reverses_orientation
#print axioms realReflection_preserves_triangle
#print axioms realReflection_exchanges_halves
#print axioms realTriangle2_union_halves
#print axioms real_halves_overlap_only_on_axis
#print axioms real_nonzero_translation_fails_coverage

end Topp73Reflections
