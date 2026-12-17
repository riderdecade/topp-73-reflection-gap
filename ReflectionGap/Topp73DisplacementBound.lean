import ReflectionGap.Topp73RotationBranch

/-! Displacement form of the connected-tile area bound: a connected open tile
of diameter at most `D` that is disjoint from its image under a nontrivial
isometry moving each of its points by at most `δ` has area at most
`(π/2) δ D`.  This file treats rotations about the origin. -/

namespace NearPerfectCongruentTiles

open MeasureTheory Set Real
open scoped ENNReal

theorem rotBy_displacement_sq (β : ℝ) (w : ℝ × ℝ) :
    ((rotBy β w).1 - w.1) ^ 2 + ((rotBy β w).2 - w.2) ^ 2
      = (2 * Real.sin (β / 2)) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
  have hc : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    have := Real.cos_two_mul (β / 2)
    have h2 : 2 * (β / 2) = β := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (β / 2)]
  simp only [rotBy]
  have hs := Real.sin_sq_add_cos_sq β
  nlinarith [hc, hs]

/-- For `|β| ≤ π`: `|β| ≤ π |sin (β/2)|`. -/
theorem abs_le_pi_mul_abs_sin_half {β : ℝ} (h : |β| ≤ π) : |β| ≤ π * |Real.sin (β / 2)| := by
  have h0 : 0 ≤ |β| / 2 := by positivity
  have h1 : |β| / 2 ≤ π / 2 := by linarith
  have := Real.mul_le_sin h0 h1
  have habs : Real.sin (|β| / 2) = |Real.sin (β / 2)| := by
    rcases abs_cases β with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      have : 0 ≤ Real.sin (β / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [abs_of_nonneg this]
    · rw [h]
      have : Real.sin (β / 2) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -β / 2) (by linarith) (by linarith)
        have h3 : Real.sin (-β / 2) = - Real.sin (β / 2) := by
          rw [neg_div, Real.sin_neg]
        linarith
      rw [abs_of_nonpos this]
      have h3 : Real.sin (-β / 2) = - Real.sin (β / 2) := by rw [neg_div, Real.sin_neg]
      rw [h3]
  rw [habs] at this
  have hpi := Real.pi_pos
  have : 2 / π * (|β| / 2) ≤ |Real.sin (β / 2)| := this
  have h4 : |β| / π ≤ |Real.sin (β / 2)| := by
    calc |β| / π = 2 / π * (|β| / 2) := by field_simp
      _ ≤ _ := this
  rw [div_le_iff₀ hpi] at h4
  linarith

/-- Reverse triangle inequality for the Euclidean norm on `ℝ × ℝ` written with square roots. -/
theorem sqrt_norm_sub_le (z w : ℝ × ℝ) :
    √(z.1 ^ 2 + z.2 ^ 2) - √(w.1 ^ 2 + w.2 ^ 2) ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
  set a := √(z.1 ^ 2 + z.2 ^ 2) with ha
  set b := √(w.1 ^ 2 + w.2 ^ 2) with hb
  set d := √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) with hd
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hd2 : d ^ 2 = (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := Real.sq_sqrt (by positivity)
  by_contra hcon
  push_neg at hcon
  have hab : a > b + d := by linarith
  have h1 : (b + d) ^ 2 < a ^ 2 := by nlinarith
  have hcs : (z.1 * w.1 + z.2 * w.2) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, ha2, hb2]
    nlinarith [sq_nonneg (z.1 * w.2 - z.2 * w.1)]
  have hcs' : z.1 * w.1 + z.2 * w.2 ≤ a * b := by
    have := abs_le_of_sq_le_sq' hcs (mul_nonneg ha0 hb0)
    exact this.2
  nlinarith [hd2, ha2, hb2]

/-- Displacement area bound for a rotation about the origin. -/
theorem rotation_displacement_area_le {C : Set (ℝ × ℝ)} (hC : IsOpen C) (hconn : IsConnected C)
    {β : ℝ} (hβ : β ≠ 0) (hβπ : |β| ≤ π) (hdisj : ∀ z ∈ C, rotBy β z ∉ C)
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hdiam : ∀ z ∈ C, ∀ w ∈ C, √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤ D)
    (hdisp : ∀ z ∈ C,
      √(((rotBy β z).1 - z.1) ^ 2 + ((rotBy β z).2 - z.2) ^ 2) ≤ δ) :
    volume.real C ≤ π / 2 * δ * D := by
  obtain ⟨z0, hz0⟩ := hconn.nonempty
  set S : Set ℝ := (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) '' C with hS
  have hSne : S.Nonempty := ⟨_, z0, hz0, rfl⟩
  have hSbl : BddBelow S := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Real.sqrt_nonneg _⟩
  have hSbd : BddAbove S := by
    refine ⟨√(z0.1 ^ 2 + z0.2 ^ 2) + D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have := sqrt_norm_sub_le z z0
    have := hdiam z hz z0 hz0
    linarith
  have hpi := Real.pi_pos
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  -- pointwise control of the angle times the radius
  have hrad : ∀ z ∈ C, |β| * √(z.1 ^ 2 + z.2 ^ 2) ≤ π / 2 * δ := by
    intro z hz
    have h1 := hdisp z hz
    have h2 : √(((rotBy β z).1 - z.1) ^ 2 + ((rotBy β z).2 - z.2) ^ 2)
        = |2 * Real.sin (β / 2)| * √(z.1 ^ 2 + z.2 ^ 2) := by
      rw [rotBy_displacement_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [h2] at h1
    have h3 := abs_le_pi_mul_abs_sin_half hβπ
    have h4 : |2 * Real.sin (β / 2)| = 2 * |Real.sin (β / 2)| := by
      rw [abs_mul]; norm_num
    rw [h4] at h1
    have h5 : 0 ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h3 h5]
  have hann : ∀ z ∈ C, sInf S ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) ≤ sSup S :=
    fun z hz => ⟨csInf_le hSbl ⟨z, hz, rfl⟩, le_csSup hSbd ⟨z, hz, rfl⟩⟩
  have hrmax0 : 0 ≤ sSup S := (Real.sqrt_nonneg _).trans (hann z0 hz0).2
  have hrr : sInf S ≤ sSup S := csInf_le_csSup hSne hSbl hSbd
  have hsup : |β| * sSup S ≤ π / 2 * δ := by
    have : sSup S ≤ π / 2 * δ / |β| := by
      apply csSup_le hSne
      rintro _ ⟨z, hz, rfl⟩
      rw [le_div_iff₀ hβpos]
      have := hrad z hz
      linarith
    rw [le_div_iff₀ hβpos] at this
    linarith
  have hgap : sSup S - sInf S ≤ D := by
    have : sSup S ≤ sInf S + D := by
      apply csSup_le hSne
      rintro _ ⟨z, hz, rfl⟩
      have : √(z.1 ^ 2 + z.2 ^ 2) - D ≤ sInf S := by
        apply le_csInf hSne
        rintro _ ⟨w, hw, rfl⟩
        have := sqrt_norm_sub_le z w
        have := hdiam z hz w hw
        linarith
      linarith
    linarith
  have harea := rotation_area_le hC hconn hβ hdisj hrmax0 hrr hann
  have hnn : 0 ≤ sSup S * |β| * (sSup S - sInf S) :=
    mul_nonneg (mul_nonneg hrmax0 (abs_nonneg _)) (sub_nonneg.mpr hrr)
  have hreal : volume.real C ≤ sSup S * |β| * (sSup S - sInf S) :=
    ENNReal.toReal_le_of_le_ofReal hnn harea
  calc volume.real C ≤ sSup S * |β| * (sSup S - sInf S) := hreal
    _ = (|β| * sSup S) * (sSup S - sInf S) := by ring
    _ ≤ (π / 2 * δ) * D :=
        mul_le_mul hsup hgap (sub_nonneg.mpr hrr) (by positivity)

#print axioms sqrt_norm_sub_le
#print axioms rotation_displacement_area_le

end NearPerfectCongruentTiles
