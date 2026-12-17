import ReflectionGap.Topp73ReflectionsArithmetic

/-!
The translation case of TOPP #73, Section 2(10), for the entire family
P_h = conv {(-1,0), (1,0), (0,h)} with h > 0. The source's h > sqrt 3 range
is included. No connected-tile area or compactness result is asserted here.
-/

namespace Topp73Reflections

def realTriangleH (h : ℝ) (p : RealPoint) : Prop :=
  0 ≤ p.2 ∧ h * |p.1| + p.2 ≤ h

theorem realTriangleH_iff_linear (h : ℝ) (hh : 0 ≤ h) (p : RealPoint) :
    realTriangleH h p ↔
      0 ≤ p.2 ∧ h * p.1 + p.2 ≤ h ∧ -h * p.1 + p.2 ≤ h := by
  constructor
  · rintro ⟨hy, hb⟩
    have hplus : h * p.1 ≤ h * |p.1| :=
      mul_le_mul_of_nonneg_left (le_abs_self p.1) hh
    have hminus : h * (-p.1) ≤ h * |p.1| :=
      mul_le_mul_of_nonneg_left (neg_le_abs p.1) hh
    exact ⟨hy, by nlinarith, by nlinarith⟩
  · rintro ⟨hy, hplus, hminus⟩
    constructor
    · exact hy
    · rcases le_total 0 p.1 with hx | hx
      · rw [abs_of_nonneg hx]
        exact hplus
      · rw [abs_of_nonpos hx]
        nlinarith

theorem realTriangleH_convex (h : ℝ) (hh : 0 ≤ h) :
    Convex ℝ {p : RealPoint | realTriangleH h p} := by
  intro p hp q hq a b ha hb hab
  have hp' := (realTriangleH_iff_linear h hh p).mp hp
  have hq' := (realTriangleH_iff_linear h hh q).mp hq
  apply (realTriangleH_iff_linear h hh (a • p + b • q)).mpr
  have hcalc :
      0 ≤ a * p.2 + b * q.2 ∧
      h * (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ h ∧
      -h * (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ h := by
    have hp0 := hp'.1
    have hpplus := hp'.2.1
    have hpminus := hp'.2.2
    have hq0 := hq'.1
    have hqplus := hq'.2.1
    have hqminus := hq'.2.2
    constructor
    · nlinarith [mul_nonneg ha hp0, mul_nonneg hb hq0]
    constructor
    · have hpa : 0 ≤ a * (h - (h * p.1 + p.2)) :=
        mul_nonneg ha (sub_nonneg.mpr hpplus)
      have hqb : 0 ≤ b * (h - (h * q.1 + q.2)) :=
        mul_nonneg hb (sub_nonneg.mpr hqplus)
      nlinarith
    · have hpa : 0 ≤ a * (h - (-h * p.1 + p.2)) :=
        mul_nonneg ha (sub_nonneg.mpr hpminus)
      have hqb : 0 ≤ b * (h - (-h * q.1 + q.2)) :=
        mul_nonneg hb (sub_nonneg.mpr hqminus)
      nlinarith
  simpa using hcalc

theorem realTriangleH_not_mem_below (h x y : ℝ) (hy : y < 0) :
    ¬ realTriangleH h (x, y) := by
  intro hp
  exact (not_le.mpr hy) hp.1

theorem realTriangleH_not_mem_right (h x y : ℝ)
    (hh : 0 < h) (hx : 1 ≤ x) (hy : 0 < y) :
    ¬ realTriangleH h (x, y) := by
  rintro ⟨_, hb⟩
  have hxa : x ≤ |x| := le_abs_self x
  have hmul : 0 ≤ h * (|x| - x) := mul_nonneg hh.le (sub_nonneg.mpr hxa)
  nlinarith

theorem realTriangleH_not_mem_left (h x y : ℝ)
    (hh : 0 < h) (hx : x ≤ -1) (hy : 0 < y) :
    ¬ realTriangleH h (x, y) := by
  rintro ⟨_, hb⟩
  have hxa : -x ≤ |x| := neg_le_abs x
  have hmul : 0 ≤ h * (|x| + x) := mul_nonneg hh.le (by linarith)
  nlinarith

/-- Every nonzero translation violates the necessary two-sided coverage
condition for every h > 0, hence also throughout the target h > sqrt 3
family. The witness is one of the three actual vertices. -/
theorem realTriangleH_nonzero_translation_fails_coverage
    (h : ℝ) (hh : 0 < h) (t : RealPoint) (ht : t ≠ (0, 0)) :
    ∃ p : RealPoint, realTriangleH h p ∧
      ¬ realTriangleH h (realTranslate p t) ∧
      ¬ realTriangleH h (realTranslate p (-t.1, -t.2)) := by
  rcases t with ⟨a, b⟩
  simp only [realTranslate] at *
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rcases le_total a 0 with ha | ha
    · refine ⟨(1, 0), ?_, ?_, ?_⟩
      · norm_num [realTriangleH]
      · apply realTriangleH_not_mem_below
        simpa using hb
      · apply realTriangleH_not_mem_right
        · exact hh
        · change 1 ≤ 1 - a
          linarith
        · simpa using (show 0 < -b by linarith)
    · refine ⟨(-1, 0), ?_, ?_, ?_⟩
      · norm_num [realTriangleH]
      · apply realTriangleH_not_mem_below
        simpa using hb
      · apply realTriangleH_not_mem_left
        · exact hh
        · change -1 - a ≤ -1
          linarith
        · simpa using (show 0 < -b by linarith)
  · have ha : a ≠ 0 := by
      intro ha
      apply ht
      exact Prod.ext ha hb
    refine ⟨(0, h), ?_, ?_, ?_⟩
    · simp [realTriangleH, hh.le]
    · simp only [realTriangleH, zero_add]
      intro hp
      have hpos : 0 < |a| := abs_pos.mpr ha
      nlinarith [hp.2, mul_pos hh hpos]
    · simp only [realTriangleH, zero_add]
      intro hp
      have hpos : 0 < |-a| := abs_pos.mpr (neg_ne_zero.mpr ha)
      nlinarith [hp.2, mul_pos hh hpos]
  · rcases le_total a 0 with ha | ha
    · refine ⟨(-1, 0), ?_, ?_, ?_⟩
      · norm_num [realTriangleH]
      · apply realTriangleH_not_mem_left
        · exact hh
        · change -1 + a ≤ -1
          linarith
        · simpa using hb
      · apply realTriangleH_not_mem_below
        simpa using (show -b < 0 by linarith)
    · refine ⟨(1, 0), ?_, ?_, ?_⟩
      · norm_num [realTriangleH]
      · apply realTriangleH_not_mem_right
        · exact hh
        · change 1 ≤ 1 + a
          linarith
        · simpa using hb
      · apply realTriangleH_not_mem_below
        simpa using (show -b < 0 by linarith)

#print axioms realTriangleH_nonzero_translation_fails_coverage
#print axioms realTriangleH_iff_linear
#print axioms realTriangleH_convex

end Topp73Reflections
