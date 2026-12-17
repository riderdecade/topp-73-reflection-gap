import Mathlib

/-! Planar area through polar coordinates: if every angular slice of a
measurable set has measure at most `b` and the set lies in the annulus
`rmin ≤ |z| ≤ rmax`, then its area is at most `rmax * b * (rmax - rmin)`. -/

namespace NearPerfectCongruentTiles

open MeasureTheory Set Real
open scoped ENNReal

set_option maxHeartbeats 1000000 in
theorem polar_measure_le {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) {b rmin rmax : ℝ}
    (hb : 0 ≤ b) (hrmax : 0 ≤ rmax) (hrr : rmin ≤ rmax)
    (hann : ∀ z ∈ C, rmin ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) ≤ rmax)
    (hslice : ∀ r : ℝ, 0 < r →
      volume {θ : ℝ | θ ∈ Ioo (-π) π ∧ (r * cos θ, r * sin θ) ∈ C} ≤ ENNReal.ofReal b) :
    volume C ≤ ENNReal.ofReal (rmax * b * (rmax - rmin)) := by
  have hFmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_one.indicator hC).comp continuous_polarCoord_symm.measurable)
  have h1 : volume C = ∫⁻ p, C.indicator (1 : ℝ × ℝ → ℝ≥0∞) p := (lintegral_indicator_one hC).symm
  have hpolar := lintegral_comp_polarCoord_symm (C.indicator (1 : ℝ × ℝ → ℝ≥0∞))
  simp only [smul_eq_mul] at hpolar
  rw [h1, ← hpolar]
  have htonelli : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p)
      = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r * C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ)) := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hFmeas.aemeasurable]
  rw [htonelli]
  have hinner : ∀ r : ℝ, ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r * C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))
      ≤ (Icc rmin rmax).indicator (fun _ => ENNReal.ofReal rmax * ENNReal.ofReal b) r := by
    intro r
    by_cases hr : 0 < r
    · set A : Set ℝ := {θ | (r * cos θ, r * sin θ) ∈ C} with hA
      have hAmeas : MeasurableSet A :=
        hC.preimage ((measurable_const.mul Real.measurable_cos).prodMk
          (measurable_const.mul Real.measurable_sin))
      have hind : ∀ θ, C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm (r, θ))
          = A.indicator (1 : ℝ → ℝ≥0∞) θ := by
        intro θ
        have hsym : (polarCoord.symm (r, θ) : ℝ × ℝ) = (r * cos θ, r * sin θ) := by
          simp [polarCoord_symm_apply]
        rw [hsym]
        by_cases h : (r * cos θ, r * sin θ) ∈ C
        · have h' : θ ∈ A := h
          simp [Set.indicator, h, h']
        · have h' : θ ∉ A := h
          simp [Set.indicator, h, h']
      simp_rw [hind]
      rw [lintegral_const_mul _ (measurable_one.indicator hAmeas),
        lintegral_indicator_one hAmeas, Measure.restrict_apply hAmeas]
      have hset : A ∩ Ioo (-π) π = {θ : ℝ | θ ∈ Ioo (-π) π ∧ (r * cos θ, r * sin θ) ∈ C} := by
        ext θ; simp [hA, and_comm]
      rw [hset]
      by_cases hmem : r ∈ Icc rmin rmax
      · rw [indicator_of_mem hmem]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hmem.2) (hslice r hr)
      · rw [indicator_of_notMem hmem]
        have hempty : {θ : ℝ | θ ∈ Ioo (-π) π ∧ (r * cos θ, r * sin θ) ∈ C} = ∅ := by
          ext θ
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ hθ
          have hr2 : √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
            have : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
              nlinarith [sin_sq_add_cos_sq θ]
            rw [this, Real.sqrt_sq hr.le]
          have := hann _ hθ
          rw [hr2] at this
          exact hmem ⟨this.1, this.2⟩
        rw [hempty]
        simp
    · have : ENNReal.ofReal r = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hr)
      simp [this]
  have h2 : ∫⁻ r in Ioi (0 : ℝ),
      (Icc rmin rmax).indicator (fun _ => ENNReal.ofReal rmax * ENNReal.ofReal b) r ≤
      ∫⁻ r, (Icc rmin rmax).indicator (fun _ => ENNReal.ofReal rmax * ENNReal.ofReal b) r :=
    setLIntegral_le_lintegral _ _
  have h3 : ∫⁻ r, (Icc rmin rmax).indicator
        (fun _ => ENNReal.ofReal rmax * ENNReal.ofReal b) r =
      ENNReal.ofReal rmax * ENNReal.ofReal b * volume (Icc rmin rmax) :=
    lintegral_indicator_const measurableSet_Icc _
  have h4 : ENNReal.ofReal rmax * ENNReal.ofReal b * volume (Icc rmin rmax) =
      ENNReal.ofReal (rmax * b * (rmax - rmin)) := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hrmax,
      ← ENNReal.ofReal_mul (mul_nonneg hrmax hb)]
  exact (lintegral_mono hinner).trans (h2.trans (h3.le.trans h4.le))

#print axioms polar_measure_le

end NearPerfectCongruentTiles
