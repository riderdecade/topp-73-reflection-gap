import Mathlib

/-! Elementary real-algebra contradictions used in the rotation classification
for `P_h`, `h² > 3`.  `s = √(1+h²) > 2` is the length of a leg. -/

namespace Topp73Reflections

/-- Two unit vectors inside the apex cone cannot make an angle as large as a base angle. -/
theorem apex_wedge_contradiction {h s a b : ℝ} (hh : 0 < h) (hs2 : 2 < s)
    (hs : s ^ 2 = 1 + h ^ 2) (hab : a ^ 2 + b ^ 2 = 1)
    (h1 : h * |a| + b ≤ 0) (h2 : h * |a - b * h| + (b + a * h) ≤ 0) : False := by
  have hs0 : 0 < s := by linarith
  have hb0 : b ≤ 0 := by nlinarith [mul_nonneg hh.le (abs_nonneg a)]
  -- first vector
  have hbsq : h ^ 2 * a ^ 2 ≤ b ^ 2 := by
    have : h * |a| ≤ -b := by linarith
    have h3 : (h * |a|) ^ 2 ≤ (-b) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hh.le (abs_nonneg a)) this 2
    rw [mul_pow, sq_abs] at h3
    nlinarith
  have hbs : b * s ≤ -h := by
    have h4 : h ^ 2 ≤ (b * s) ^ 2 := by
      rw [mul_pow, hs]; nlinarith [hab]
    have h5 : b * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hs0.le
    nlinarith [sq_nonneg (b * s + h)]
  have has : (a * s) ^ 2 ≤ 1 := by
    rw [mul_pow, hs]; nlinarith [hab, hbs, hs]
  -- second vector
  have hY0 : b + a * h ≤ 0 := by nlinarith [mul_nonneg hh.le (abs_nonneg (a - b * h))]
  have hXY : (a - b * h) ^ 2 + (b + a * h) ^ 2 = s ^ 2 := by
    rw [hs]; nlinarith [hab]
  have hY2 : h ^ 2 * (a - b * h) ^ 2 ≤ (b + a * h) ^ 2 := by
    have : h * |a - b * h| ≤ -(b + a * h) := by linarith
    have h3 : (h * |a - b * h|) ^ 2 ≤ (-(b + a * h)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hh.le (abs_nonneg _)) this 2
    rw [mul_pow, sq_abs] at h3
    nlinarith
  have hYh : b + a * h ≤ -h := by
    have h4 : h ^ 2 ≤ (b + a * h) ^ 2 := by
      have : (b + a * h) ^ 2 * (1 + h ^ 2) ≥ h ^ 2 * (1 + h ^ 2) := by
        nlinarith [hXY, hY2, hs]
      have hpos : 0 < 1 + h ^ 2 := by positivity
      nlinarith
    nlinarith [sq_nonneg (b + a * h + h)]
  have hX2 : (a - b * h) ^ 2 ≤ 1 := by nlinarith [hXY, hYh, hs, sq_nonneg (b + a * h)]
  -- the dot product is 1
  have hdot : a * (a - b * h) + b * (b + a * h) = 1 := by nlinarith [hab]
  have hX : |a - b * h| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact hX2
  have has' : |a * s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact has
  have e1 : -1 ≤ (a * s) * (a - b * h) := by
    have := abs_mul (a * s) (a - b * h)
    have h6 : |(a * s) * (a - b * h)| ≤ 1 := by
      rw [this]; nlinarith [abs_nonneg (a * s), abs_nonneg (a - b * h)]
    exact (abs_le.mp h6).1
  have e2 : h ^ 2 ≤ (b * s) * (b + a * h) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(b * s) - h) (by linarith : 0 ≤ -(b + a * h) - h)]
  have e3 : s = (a * s) * (a - b * h) + (b * s) * (b + a * h) := by
    nlinarith [hdot]
  nlinarith [e1, e2, e3, hs]

/-- On the boundary case `b + a h = 0` the apex image sits at horizontal distance `s - 1 > 1`. -/
theorem base_pair_core {h s a b : ℝ} (hh : 0 < h) (hs2 : 2 < s) (hs : s ^ 2 = 1 + h ^ 2)
    (hab : a ^ 2 + b ^ 2 = 1) (hb0 : 0 ≤ b) (hy : b + a * h = 0) :
    1 + a - b * h = 1 - s ∧ b * h - a - 1 = s - 1 := by
  have hs0 : 0 < s := by linarith
  have ha0 : a ≤ 0 := by nlinarith
  have hbe : b = -(a * h) := by linarith
  have has2 : (a * s) ^ 2 = 1 := by
    rw [mul_pow, hs]; rw [hbe] at hab; nlinarith [hab]
  have has0 : a * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hs0.le
  have has1 : a * s = -1 := by nlinarith [sq_nonneg (a * s + 1)]
  have hx : a * (1 + h ^ 2) = -s := by
    rw [← hs]; nlinarith [has1]
  constructor
  · rw [hbe]; nlinarith [hx]
  · rw [hbe]; nlinarith [hx]

theorem base_pair_gA_not_mem {h s a b : ℝ} (hh : 0 < h) (hs2 : 2 < s) (hs : s ^ 2 = 1 + h ^ 2)
    (hab : a ^ 2 + b ^ 2 = 1) (hb0 : 0 ≤ b) (hloc : h * a + b ≤ 0) :
    ¬ (0 ≤ b + a * h ∧ h * |1 + a - b * h| + (b + a * h) ≤ h) := by
  rintro ⟨hy0, hm⟩
  have hy : b + a * h = 0 := le_antisymm (by linarith) hy0
  obtain ⟨hx, -⟩ := base_pair_core hh hs2 hs hab hb0 hy
  rw [hx, hy] at hm
  have : |1 - s| = s - 1 := by rw [abs_of_neg (by linarith)]; ring
  rw [this] at hm
  nlinarith

theorem base_pair_hA_not_mem {h s a b : ℝ} (hh : 0 < h) (hs2 : 2 < s) (hs : s ^ 2 = 1 + h ^ 2)
    (hab : a ^ 2 + b ^ 2 = 1) (hb0 : 0 ≤ b) (hloc : h * a + b ≤ 0) :
    ¬ (0 ≤ b + a * h ∧ h * |b * h - a - 1| + (b + a * h) ≤ h) := by
  rintro ⟨hy0, hm⟩
  have hy : b + a * h = 0 := le_antisymm (by linarith) hy0
  obtain ⟨-, hx⟩ := base_pair_core hh hs2 hs hab hb0 hy
  rw [hx, hy] at hm
  have : |s - 1| = s - 1 := abs_of_pos (by linarith)
  rw [this] at hm
  nlinarith

#print axioms base_pair_core
#print axioms base_pair_gA_not_mem
#print axioms base_pair_hA_not_mem

end Topp73Reflections
