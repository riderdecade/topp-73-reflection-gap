import ReflectionGap.Topp73PhGeometry

/-! Rotation centers, the squared-distance invariant, and the farthest-point
principle for `P_h`, in the parametrization `piMap q`. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles

/-- Parameters of the inverse placement. -/
def invP (q : IsoParams) : IsoParams :=
  (q.1, -q.2.1, -(q.1 * q.2.2.1 + q.2.1 * q.2.2.2), q.2.1 * q.2.2.1 - q.1 * q.2.2.2)

theorem piInv_eq_piMap_invP (q : IsoParams) (z : ℝ × ℝ) : piInv q z = piMap (invP q) z := by
  unfold piInv piMap invP
  ext <;> simp <;> ring

theorem invP_unit {q : IsoParams} (hq : q.IsUnit) : (invP q).IsUnit := by
  unfold invP IsoParams.IsUnit at *; simpa using hq

theorem invP_invP {q : IsoParams} (hq : q.IsUnit) : invP (invP q) = q := by
  unfold invP IsoParams.IsUnit at *
  obtain ⟨a, b, p, r⟩ := q
  simp only at hq ⊢
  ext
  · rfl
  · simp
  · simp only; linear_combination p * hq
  · simp only; linear_combination r * hq

/-- A rotation (with `a ≠ 1`) has a center. -/
theorem exists_center {q : IsoParams} (hq : q.IsUnit) (ha : q.1 ≠ 1) :
    ∃ c : ℝ × ℝ, ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2))) := by
  obtain ⟨a, b, p, r⟩ := q
  simp only [IsoParams.IsUnit] at hq
  simp only at ha ⊢
  have ha1 : a < 1 := by
    have : a ≤ 1 := by nlinarith [sq_nonneg b]
    exact lt_of_le_of_ne this ha
  have hdet : 0 < 2 - 2 * a := by linarith
  refine ⟨(((1 - a) * p - b * r) / (2 - 2 * a), (b * p + (1 - a) * r) / (2 - 2 * a)), ?_⟩
  intro z
  set c1 : ℝ := ((1 - a) * p - b * r) / (2 - 2 * a) with hc1def
  set c2 : ℝ := (b * p + (1 - a) * r) / (2 - 2 * a) with hc2def
  have hc1 : (1 - a) * c1 + b * c2 = p := by
    rw [hc1def, hc2def]; field_simp; linear_combination p * hq
  have hc2 : -b * c1 + (1 - a) * c2 = r := by
    rw [hc1def, hc2def]; field_simp; linear_combination r * hq
  ext
  · simp only [piMap]; linear_combination (-1 : ℝ) * hc1
  · simp only [piMap]; linear_combination (-1 : ℝ) * hc2

/-- Squared distance to a point. -/
def dd (c z : ℝ × ℝ) : ℝ := (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2

theorem dd_piMap {q : IsoParams} (hq : q.IsUnit) {c : ℝ × ℝ}
    (hc : ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2)))) (z : ℝ × ℝ) :
    dd c (piMap q z) = dd c z := by
  unfold dd IsoParams.IsUnit at *
  rw [hc z]
  simp only
  linear_combination ((z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) * hq

theorem dd_piInv {q : IsoParams} (hq : q.IsUnit) {c : ℝ × ℝ}
    (hc : ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2)))) (z : ℝ × ℝ) :
    dd c (piInv q z) = dd c z := by
  have := dd_piMap hq hc (piInv q z)
  rw [piMap_piInv q hq] at this
  exact this.symm

/-- The only fixed point of a rotation is its center. -/
theorem piMap_fixed_eq_center {q : IsoParams} (hq : q.IsUnit) (ha : q.1 ≠ 1) {c : ℝ × ℝ}
    (hc : ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2)))) {z : ℝ × ℝ}
    (hz : piMap q z = z) : z = c := by
  unfold IsoParams.IsUnit at hq
  have ha1 : q.1 < 1 := by
    have : q.1 ≤ 1 := by nlinarith [sq_nonneg q.2.1]
    exact lt_of_le_of_ne this ha
  rw [hc z] at hz
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  simp only at h1 h2
  have e1 : (q.1 - 1) * (z.1 - c.1) - q.2.1 * (z.2 - c.2) = 0 := by linarith
  have e2 : q.2.1 * (z.1 - c.1) + (q.1 - 1) * (z.2 - c.2) = 0 := by linarith
  have hx : (2 - 2 * q.1) * (z.1 - c.1) = 0 := by
    linear_combination (q.1 - 1) * e1 + q.2.1 * e2 - (z.1 - c.1) * hq
  have hy : (2 - 2 * q.1) * (z.2 - c.2) = 0 := by
    linear_combination (q.1 - 1) * e2 - q.2.1 * e1 - (z.2 - c.2) * hq
  have hne : (2 - 2 * q.1) ≠ 0 := by linarith
  ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hne)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hne)

#print axioms piInv_eq_piMap_invP
#print axioms invP_invP
#print axioms exists_center
#print axioms dd_piMap
#print axioms dd_piInv
#print axioms piMap_fixed_eq_center

/-- A point of `P_h` at least as far from `c` as each of the three vertices is itself a vertex. -/
theorem farthest_point_is_vertex {h : ℝ} (hh : 0 < h) (c : ℝ × ℝ) {z : ℝ × ℝ} (hz : z ∈ PH h)
    (hL : dd c (-1, 0) ≤ dd c z) (hR : dd c (1, 0) ≤ dd c z) (hA : dd c (0, h) ≤ dd c z) :
    z = (-1, 0) ∨ z = (1, 0) ∨ z = (0, h) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨hy, hb⟩ := hz
  simp only at hy hb
  have habs := abs_le.mp (show |x| ≤ 1 - y / h by
    have : h * |x| ≤ h - y := by linarith
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    have h2 : |x| ≤ (h - y) / h := by rw [le_div_iff₀ hh]; linarith
    calc |x| ≤ (h - y) / h := h2
      _ = 1 - y / h := by field_simp)
  set lA : ℝ := y / h with hlA
  set lR : ℝ := (1 - lA + x) / 2 with hlR
  set lL : ℝ := (1 - lA - x) / 2 with hlL
  have hlA0 : 0 ≤ lA := div_nonneg hy hh.le
  have hlR0 : 0 ≤ lR := by rw [hlR]; linarith [habs.1]
  have hlL0 : 0 ≤ lL := by rw [hlL]; linarith [habs.2]
  have hsum : lL + lR + lA = 1 := by rw [hlR, hlL]; ring
  have hxe : x = lR - lL := by rw [hlR, hlL]; ring
  have hye : y = h * lA := by rw [hlA]; field_simp
  have hid : dd c (x, y) = lL * dd c (-1, 0) + lR * dd c (1, 0) + lA * dd c (0, h)
      - 4 * (lL * lR) - (1 + h ^ 2) * (lL * lA + lR * lA) := by
    unfold dd
    simp only
    have hlL' : lL = 1 - lR - lA := by linarith
    rw [hxe, hye, hlL']
    ring
  have hP1 := mul_nonneg hlL0 hlR0
  have hP2 := mul_nonneg hlL0 hlA0
  have hP3 := mul_nonneg hlR0 hlA0
  have hle : lL * dd c (-1, 0) + lR * dd c (1, 0) + lA * dd c (0, h) ≤ dd c (x, y) := by
    have e : lL * dd c (x, y) + lR * dd c (x, y) + lA * dd c (x, y) = dd c (x, y) := by
      rw [← add_mul, ← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left hL hlL0, mul_le_mul_of_nonneg_left hR hlR0,
      mul_le_mul_of_nonneg_left hA hlA0]
  have hpos : 0 < 1 + h ^ 2 := by positivity
  have hQ : 0 ≤ (1 + h ^ 2) * (lL * lA + lR * lA) := mul_nonneg hpos.le (add_nonneg hP2 hP3)
  have hcomb : 4 * (lL * lR) + (1 + h ^ 2) * (lL * lA + lR * lA) ≤ 0 := by linarith
  have hP1z : lL * lR = 0 := le_antisymm (by linarith) hP1
  have h23 : (1 + h ^ 2) * (lL * lA + lR * lA) ≤ 0 := by linarith
  have h23' : lL * lA + lR * lA ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos hpos hcon
    linarith
  have hP2z : lL * lA = 0 := le_antisymm (by linarith) hP2
  have hP3z : lR * lA = 0 := le_antisymm (by linarith) hP3
  by_cases hA0 : lA = 0
  · have hsum' : lL + lR = 1 := by linarith
    rcases mul_eq_zero.mp hP1z with h1 | h1
    · right; left
      have hR1 : lR = 1 := by linarith
      ext
      · simp only; rw [hxe, h1, hR1]; ring
      · simp only; rw [hye, hA0]; ring
    · left
      have hL1 : lL = 1 := by linarith
      ext
      · simp only; rw [hxe, h1, hL1]; ring
      · simp only; rw [hye, hA0]; ring
  · have hL0 : lL = 0 := (mul_eq_zero.mp hP2z).resolve_right hA0
    have hR0 : lR = 0 := (mul_eq_zero.mp hP3z).resolve_right hA0
    right; right
    have hA1 : lA = 1 := by linarith
    ext
    · simp only; rw [hxe, hL0, hR0]; ring
    · simp only; rw [hye, hA1]; ring

#print axioms farthest_point_is_vertex

end Topp73Reflections
