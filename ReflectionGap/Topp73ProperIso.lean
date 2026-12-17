import ReflectionGap.Topp73DisplacementBound

/-! Orientation-preserving plane isometries `z ↦ (a x - b y + p, b x + a y + r)`
with `a² + b² = 1`, and the displacement area bound for an open connected
tile that they move off itself. -/

namespace NearPerfectCongruentTiles

open MeasureTheory Set Real
open scoped ENNReal

/-- Parameters `(a, b, p, r)` of the map `z ↦ (a x - b y + p, b x + a y + r)`. -/
abbrev IsoParams := ℝ × ℝ × ℝ × ℝ

/-- The orientation-preserving isometry with parameters `q`. -/
def piMap (q : IsoParams) (z : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * z.1 - q.2.1 * z.2 + q.2.2.1, q.2.1 * z.1 + q.1 * z.2 + q.2.2.2)

/-- The inverse isometry. -/
def piInv (q : IsoParams) (z : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * (z.1 - q.2.2.1) + q.2.1 * (z.2 - q.2.2.2),
   -q.2.1 * (z.1 - q.2.2.1) + q.1 * (z.2 - q.2.2.2))

def IsoParams.IsUnit (q : IsoParams) : Prop := q.1 ^ 2 + q.2.1 ^ 2 = 1

theorem piInv_piMap (q : IsoParams) (hq : q.IsUnit) (z : ℝ × ℝ) : piInv q (piMap q z) = z := by
  unfold piInv piMap IsoParams.IsUnit at *
  ext
  · simp only; linear_combination z.1 * hq
  · simp only; linear_combination z.2 * hq

theorem piMap_piInv (q : IsoParams) (hq : q.IsUnit) (z : ℝ × ℝ) : piMap q (piInv q z) = z := by
  unfold piInv piMap IsoParams.IsUnit at *
  ext
  · simp only; linear_combination (z.1 - q.2.2.1) * hq
  · simp only; linear_combination (z.2 - q.2.2.2) * hq

theorem piMap_sq_dist (q : IsoParams) (hq : q.IsUnit) (z w : ℝ × ℝ) :
    ((piMap q z).1 - (piMap q w).1) ^ 2 + ((piMap q z).2 - (piMap q w).2) ^ 2
      = (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
  unfold piMap IsoParams.IsUnit at *
  simp only
  linear_combination ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) * hq

theorem sqrt_le_of_sq_le {x D : ℝ} (hD : 0 ≤ D) (h : √x ≤ D) : x ≤ D ^ 2 := by
  by_cases hx : 0 ≤ x
  · have := Real.sq_sqrt hx
    nlinarith [Real.sqrt_nonneg x]
  · have : x < 0 := not_le.mp hx
    nlinarith

set_option maxHeartbeats 1000000 in
/-- Displacement area bound for an arbitrary non-identity orientation-preserving isometry. -/
theorem proper_iso_area_le {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconn : IsConnected U)
    {q : IsoParams} (hq : q.IsUnit) (hne : q ≠ (1, 0, 0, 0))
    {D δ : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ z ∈ U, ∀ w ∈ U, √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤ D)
    (hdisp : ∀ z ∈ U,
      √(((piMap q z).1 - z.1) ^ 2 + ((piMap q z).2 - z.2) ^ 2) ≤ δ)
    (hdisj : ∀ z ∈ U, piMap q z ∉ U) :
    volume.real U ≤ π / 2 * δ * D := by
  obtain ⟨z0, hz0⟩ := hconn.nonempty
  have hδ : 0 ≤ δ := (Real.sqrt_nonneg _).trans (hdisp z0 hz0)
  have hpi := Real.pi_gt_three
  obtain ⟨a, b, p, r⟩ := q
  simp only [IsoParams.IsUnit] at hq
  by_cases ha : a = 1
  · -- translation
    have hb : b = 0 := by subst ha; nlinarith [sq_nonneg b]
    subst ha hb
    have ht : ((p, r) : ℝ × ℝ) ≠ 0 := by
      intro h
      apply hne
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      simp [h1, h2]
    have hmap : ∀ z : ℝ × ℝ, piMap (1, 0, p, r) z = z + (p, r) := by
      intro z; ext <;> simp [piMap]
    have harea := translation_area_le_of_connected hU hconn ht hD
      (fun z hz w hw => sqrt_le_of_sq_le hD (hdiam z hz w hw))
      (fun z hz => by rw [← hmap]; exact hdisj z hz)
    have hdisp0 := hdisp z0 hz0
    have hnorm : √(p ^ 2 + r ^ 2) ≤ δ := by
      have : ((piMap (1, 0, p, r) z0).1 - z0.1) ^ 2 + ((piMap (1, 0, p, r) z0).2 - z0.2) ^ 2
          = p ^ 2 + r ^ 2 := by simp [piMap]
      rw [this] at hdisp0
      exact hdisp0
    calc volume.real U ≤ √(p ^ 2 + r ^ 2) * D := by simpa using harea
      _ ≤ δ * D := mul_le_mul_of_nonneg_right hnorm hD
      _ ≤ π / 2 * δ * D := by nlinarith [mul_nonneg hδ hD]
  · -- genuine rotation about a center
    have ha1 : a < 1 := by
      have : a ≤ 1 := by nlinarith [sq_nonneg b]
      exact lt_of_le_of_ne this ha
    have hdet : 0 < 2 - 2 * a := by linarith
    set c1 : ℝ := ((1 - a) * p - b * r) / (2 - 2 * a) with hc1def
    set c2 : ℝ := (b * p + (1 - a) * r) / (2 - 2 * a) with hc2def
    have hc1 : (1 - a) * c1 + b * c2 = p := by
      rw [hc1def, hc2def]; field_simp; linear_combination p * hq
    have hc2 : -b * c1 + (1 - a) * c2 = r := by
      rw [hc1def, hc2def]; field_simp; linear_combination r * hq
    have hkey : ∀ z : ℝ × ℝ, piMap (a, b, p, r) z =
        (c1 + (a * (z.1 - c1) - b * (z.2 - c2)), c2 + (b * (z.1 - c1) + a * (z.2 - c2))) := by
      intro z
      ext
      · simp only [piMap]; linear_combination (-1 : ℝ) * hc1
      · simp only [piMap]; linear_combination (-1 : ℝ) * hc2
    -- the rotation angle
    set w0 : ℂ := ⟨a, b⟩ with hw0
    have hnorm : ‖w0‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      have : a * a + b * b = 1 := by nlinarith [hq]
      rw [this]; simp
    have hw0ne : w0 ≠ 0 := by
      intro h; rw [h] at hnorm; simp at hnorm
    set β : ℝ := Complex.arg w0 with hβdef
    have hcos : Real.cos β = a := by
      rw [hβdef, Complex.cos_arg hw0ne, hnorm]; simp [hw0]
    have hsin : Real.sin β = b := by
      rw [hβdef, Complex.sin_arg, hnorm]; simp [hw0]
    have hβπ : |β| ≤ π := Complex.abs_arg_le_pi w0
    have hβ0 : β ≠ 0 := by
      intro h
      apply ha
      rw [← hcos, h]; simp
    -- translate the center to the origin
    set v : ℝ × ℝ := (-c1, -c2) with hv
    set U0 : Set (ℝ × ℝ) := (fun z => z + v) '' U with hU0
    have hU0open : IsOpen U0 := (Homeomorph.addRight v).isOpen_image.mpr hU
    have hU0conn : IsConnected U0 := hconn.image _ (continuous_id.add continuous_const).continuousOn
    have hU0vol : volume U0 = volume U := by
      rw [hU0, Set.image_add_right]
      exact measure_preimage_add_right volume (-v) U
    have hrot : ∀ z : ℝ × ℝ, rotBy β (z + v) = piMap (a, b, p, r) z + v := by
      intro z
      rw [hkey]
      ext <;> simp [rotBy, hcos, hsin, hv] <;> ring
    have hdisj0 : ∀ w ∈ U0, rotBy β w ∉ U0 := by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzeq⟩
      apply hdisj z hz
      rw [hrot] at hzeq
      have : z' = piMap (a, b, p, r) z := add_right_cancel hzeq
      rw [← this]; exact hz'
    have hdiam0 : ∀ w ∈ U0, ∀ w' ∈ U0,
        √((w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2) ≤ D := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
      have := hdiam z hz z' hz'
      simpa using this
    have hdisp0 : ∀ w ∈ U0,
        √(((rotBy β w).1 - w.1) ^ 2 + ((rotBy β w).2 - w.2) ^ 2) ≤ δ := by
      rintro _ ⟨z, hz, rfl⟩
      have := hdisp z hz
      rw [hrot]
      simpa using this
    have harea := rotation_displacement_area_le hU0open hU0conn hβ0 hβπ hdisj0 hD hδ
      hdiam0 hdisp0
    have hreal : volume.real U0 = volume.real U := by simp [Measure.real, hU0vol]
    rw [hreal] at harea
    exact harea

#print axioms piInv_piMap
#print axioms piMap_piInv
#print axioms piMap_sq_dist
#print axioms proper_iso_area_le

end NearPerfectCongruentTiles
