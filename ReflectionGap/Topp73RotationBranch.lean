import ReflectionGap.Topp73PolarLift
import ReflectionGap.Topp73RotationArea
import ReflectionGap.Topp73SliceMeasure
import ReflectionGap.Topp73PolarMeasure

/-! The nontrivial-rotation branch of the connected-tile area bound.

If an open connected tile `C` is disjoint from its image under a rotation
about the origin, then it lifts through `(x, y) ↦ e^x (cos y, sin y)` to an
open connected set whose vertical integer translates are disjoint; the
angular slices of `C` are folded images of the slices of the lift. -/

namespace NearPerfectCongruentTiles

open MeasureTheory Set Real
open scoped ENNReal

/-- The exponential polar covering `(x, y) ↦ e^x (cos y, sin y)`. -/
noncomputable def polarExp (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2)

/-- Rotation by the angle `β` about the origin. -/
noncomputable def rotBy (β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos β * z.1 - Real.sin β * z.2, Real.sin β * z.1 + Real.cos β * z.2)

theorem polarExp_add_angle (p : ℝ × ℝ) (β : ℝ) :
    polarExp (p + (0, β)) = rotBy β (polarExp p) := by
  simp only [polarExp, rotBy, Prod.fst_add, Prod.snd_add, add_zero, Real.cos_add, Real.sin_add]
  ext <;> simp <;> ring

theorem rotBy_zero_point (β : ℝ) : rotBy β (0, 0) = (0, 0) := by simp [rotBy]

private theorem polarExp_eq_equiv (ζ : ℂ) :
    Complex.equivRealProdCLM (Complex.exp ζ) = polarExp (Complex.equivRealProdCLM ζ) := by
  simp [polarExp, Complex.exp_re, Complex.exp_im]

theorem exists_polarExp_lift {C : Set (ℝ × ℝ)} (hC : IsOpen C) (hconn : IsConnected C)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ C) :
    ∃ L : Set (ℝ × ℝ), IsOpen L ∧ IsConnected L ∧ (∀ p ∈ L, polarExp p ∈ C) ∧
      ∀ z ∈ C, ∃ p ∈ L, polarExp p = z := by
  let Φ := Complex.equivRealProdCLM
  let Cc : Set ℂ := Φ ⁻¹' C
  have hCc : IsOpen Cc := hC.preimage Φ.continuous
  have hconnc : IsConnected Cc := (Φ.toHomeomorph.isConnected_preimage).mpr hconn
  have h0c : (0 : ℂ) ∉ Cc := by
    intro h
    apply h0
    have : Φ 0 = ((0 : ℝ), (0 : ℝ)) := by simp [Φ]
    simpa [Cc, this] using h
  obtain ⟨Lc, hLo, hLc, hLmem, hLcov⟩ := exists_exp_lift_component hCc hconnc h0c
  refine ⟨Φ '' Lc, Φ.toHomeomorph.isOpenMap _ hLo, hLc.image _ Φ.continuous.continuousOn, ?_, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    have := hLmem ζ hζ
    have h2 : Φ (Complex.exp ζ) ∈ C := this
    rwa [polarExp_eq_equiv] at h2
  · intro z hz
    have : Φ.symm z ∈ Cc := by simpa [Cc] using hz
    obtain ⟨ζ, hζ, hζe⟩ := hLcov this
    refine ⟨Φ ζ, ⟨ζ, hζ, rfl⟩, ?_⟩
    rw [← polarExp_eq_equiv, hζe]
    exact Φ.apply_symm_apply z

/-- Folding: if every point of `A ⊆ (-π, π)` has a `2π`-translate in `S`, then
`A` is no longer than `S`. -/
theorem measure_fold_le {S A : Set ℝ} (hS : MeasurableSet S) (hA : A ⊆ Ioo (-π) π)
    (hcov : ∀ θ ∈ A, ∃ k : ℤ, θ + 2 * π * k ∈ S) : volume A ≤ volume S := by
  let P : ℤ → Set ℝ := fun k => S ∩ Ioo (2 * π * k - π) (2 * π * k + π)
  have hPm : ∀ k, MeasurableSet (P k) := fun k => hS.inter measurableSet_Ioo
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, hxj⟩ ⟨_, hxk⟩
    rcases lt_or_gt_of_ne hjk with h | h
    · have : ((j : ℝ) + 1) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith [hxj.2, hxk.1, Real.pi_pos]
    · have : ((k : ℝ) + 1) ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith [hxk.2, hxj.1, Real.pi_pos]
  let Q : ℤ → Set ℝ := fun k => (fun θ => θ + 2 * π * k) ⁻¹' (P k)
  have hsub : A ⊆ ⋃ k : ℤ, Q k := by
    intro θ hθ
    obtain ⟨k, hk⟩ := hcov θ hθ
    refine mem_iUnion.mpr ⟨k, hk, ?_, ?_⟩ <;> nlinarith [(hA hθ).1, (hA hθ).2]
  calc volume A ≤ volume (⋃ k : ℤ, Q k) := measure_mono hsub
    _ ≤ ∑' k, volume (Q k) := measure_iUnion_le _
    _ = ∑' k, volume (P k) := by
        congr 1; ext k; exact measure_preimage_add_right volume _ _
    _ = volume (⋃ k : ℤ, P k) := (measure_iUnion hPd hPm).symm
    _ ≤ volume S := measure_mono (iUnion_subset fun k => inter_subset_left)

theorem cos_sin_eq_exists_int {a b : ℝ} (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    ∃ k : ℤ, a = b + 2 * π * k := by
  have h : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  linarith

set_option maxHeartbeats 1000000 in
/-- Area bound for an open connected set disjoint from its image under a
rotation about the origin, contained in the annulus `rmin ≤ |z| ≤ rmax`. -/
theorem rotation_area_le {C : Set (ℝ × ℝ)} (hC : IsOpen C) (hconn : IsConnected C)
    {β : ℝ} (hβ : β ≠ 0) (hdisj : ∀ z ∈ C, rotBy β z ∉ C)
    {rmin rmax : ℝ} (hrmax : 0 ≤ rmax) (hrr : rmin ≤ rmax)
    (hann : ∀ z ∈ C, rmin ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) ≤ rmax) :
    volume C ≤ ENNReal.ofReal (rmax * |β| * (rmax - rmin)) := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∉ C := fun h => hdisj _ h (by rw [rotBy_zero_point]; exact h)
  obtain ⟨L, hLo, hLc, hLmem, hLcov⟩ := exists_polarExp_lift hC hconn h0
  have hLdisj : ∀ p ∈ L, p + (0, β) ∉ L := by
    intro p hp hq
    apply hdisj _ (hLmem p hp)
    rw [← polarExp_add_angle]
    exact hLmem _ hq
  have hv : ((0 : ℝ), β) ≠ 0 := fun h => hβ (congrArg Prod.snd h)
  have hSm : ∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ L} := fun x =>
    (hLo.preimage (Continuous.prodMk continuous_const continuous_id)).measurableSet
  have hslice : ∀ x : ℝ, volume {y : ℝ | (x, y) ∈ L} ≤ ENNReal.ofReal |β| := by
    intro x
    apply measure_le_of_disjoint_int_translates (hSm x) (abs_pos.mpr hβ)
    intro y hy k hk hmem
    obtain ⟨k', hk', hkk⟩ : ∃ k' : ℤ, k' ≠ 0 ∧ (k : ℝ) * |β| = k' * β := by
      rcases lt_or_gt_of_ne hβ with h | h
      · exact ⟨-k, neg_ne_zero.mpr hk, by rw [abs_of_neg h]; push_cast; ring⟩
      · exact ⟨k, hk, by rw [abs_of_pos h]⟩
    apply no_integer_multiple_translate_of_disjoint hLo hLc hv hLdisj hy hk'
    have e : ((x, y) : ℝ × ℝ) + (k' : ℝ) • ((0 : ℝ), β) = (x, y + k * |β|) := by
      ext <;> simp [hkk]
    rw [e]
    exact hmem
  refine polar_measure_le hC.measurableSet (abs_nonneg β) hrmax hrr hann ?_
  intro r hr
  have hAsub : {θ : ℝ | θ ∈ Ioo (-π) π ∧ (r * Real.cos θ, r * Real.sin θ) ∈ C} ⊆ Ioo (-π) π :=
    fun θ hθ => hθ.1
  refine (measure_fold_le (hSm (Real.log r)) hAsub ?_).trans (hslice _)
  intro θ hθ
  obtain ⟨p, hp, hpe⟩ := hLcov _ hθ.2
  have h1 := congrArg Prod.fst hpe
  have h2 := congrArg Prod.snd hpe
  simp only [polarExp] at h1 h2
  have hep := Real.exp_pos p.1
  have e1 : Real.exp p.1 ^ 2 =
      (Real.exp p.1 * Real.cos p.2) ^ 2 + (Real.exp p.1 * Real.sin p.2) ^ 2 := by
    linear_combination (-(Real.exp p.1) ^ 2) * Real.sin_sq_add_cos_sq p.2
  have e2 : r ^ 2 = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
    linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq θ
  have hsq : Real.exp p.1 ^ 2 = r ^ 2 := by rw [e1, e2, h1, h2]
  have hexp : Real.exp p.1 = r := (sq_eq_sq₀ hep.le hr.le).mp hsq
  have hx : p.1 = Real.log r := by rw [← hexp, Real.log_exp]
  have hc : Real.cos p.2 = Real.cos θ := by
    rw [hexp] at h1
    exact mul_left_cancel₀ hr.ne' h1
  have hs : Real.sin p.2 = Real.sin θ := by
    rw [hexp] at h2
    exact mul_left_cancel₀ hr.ne' h2
  obtain ⟨k, hk⟩ := cos_sin_eq_exists_int hc hs
  refine ⟨k, ?_⟩
  show (Real.log r, θ + 2 * π * k) ∈ L
  rw [← hk, ← hx]
  exact hp

#print axioms exists_polarExp_lift
#print axioms measure_fold_le
#print axioms cos_sin_eq_exists_int
#print axioms rotation_area_le

end NearPerfectCongruentTiles
