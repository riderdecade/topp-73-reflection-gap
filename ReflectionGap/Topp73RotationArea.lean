import ReflectionGap.Topp73FreeTranslation

/-! Area-preserving rotations of the plane, used to reduce an arbitrary
nonzero translation to the horizontal case. -/

namespace NearPerfectCongruentTiles

open MeasureTheory

/-- The rotation by the unit vector `(c, s)`: `(x, y) ↦ (c x + s y, -s x + c y)`. -/
def rotMap (c s : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod
    (c • LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ)
    ((-s) • LinearMap.fst ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ)

theorem rotMap_apply (c s : ℝ) (z : ℝ × ℝ) :
    rotMap c s z = (c * z.1 + s * z.2, -s * z.1 + c * z.2) := by
  simp [rotMap]

theorem rotMap_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : LinearMap.det (rotMap c s) = 1 := by
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  have hconj : (e.symm : ℝ × ℝ →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ rotMap c s ∘ₗ (e : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ)
      = Matrix.toLin' !![c, s; -s, c] := by
    ext v i
    fin_cases i <;> simp [rotMap, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have := LinearMap.det_conj (rotMap c s) e.symm
  rw [LinearEquiv.symm_symm, hconj, LinearMap.det_toLin'] at this
  rw [← this, Matrix.det_fin_two_of]
  nlinarith

theorem volume_image_rotMap (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (S : Set (ℝ × ℝ)) :
    volume (rotMap c s '' S) = volume S := by
  rw [Measure.addHaar_image_linearMap, rotMap_det c s h]
  simp


theorem rotMap_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) :
    rotMap c (-s) (rotMap c s z) = z := by
  rw [rotMap_apply, rotMap_apply]
  ext
  · simp only
    linear_combination z.1 * h
  · simp only
    linear_combination z.2 * h

theorem rotMap_inv' (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) :
    rotMap c s (rotMap c (-s) z) = z := by
  have := rotMap_inv c (-s) (by simpa using h) z
  simpa using this

/-- Area bound for an open connected set of Euclidean diameter at most `D`
that is disjoint from its translate by a nonzero vector `t`. -/
theorem translation_area_le_of_connected
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconn : IsConnected U)
    {t : ℝ × ℝ} (ht : t ≠ 0) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ z ∈ U, ∀ w ∈ U, (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 ≤ D ^ 2)
    (hdisj : ∀ z ∈ U, z + t ∉ U) :
    volume.real U ≤ Real.sqrt (t.1 ^ 2 + t.2 ^ 2) * D := by
  have hsq : 0 < t.1 ^ 2 + t.2 ^ 2 := by
    by_contra h
    apply ht
    have h1 : t.1 = 0 := by nlinarith [sq_nonneg t.1, sq_nonneg t.2]
    have h2 : t.2 = 0 := by nlinarith [sq_nonneg t.1, sq_nonneg t.2]
    exact Prod.ext h1 h2
  set ℓ := Real.sqrt (t.1 ^ 2 + t.2 ^ 2) with hℓdef
  have hℓ : 0 < ℓ := Real.sqrt_pos.mpr hsq
  have hℓ2 : ℓ ^ 2 = t.1 ^ 2 + t.2 ^ 2 := Real.sq_sqrt hsq.le
  set c := t.1 / ℓ with hcdef
  set s := t.2 / ℓ with hsdef
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hcdef, hsdef, div_pow, div_pow, ← add_div, ← hℓ2]
    exact div_self (pow_pos hℓ 2).ne'
  have hρt : rotMap c s t = (ℓ, 0) := by
    rw [rotMap_apply]
    ext
    · simp only
      rw [hcdef, hsdef]
      field_simp
      nlinarith [hℓ2]
    · simp only
      rw [hcdef, hsdef]
      field_simp
      ring
  let H : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := rotMap c s
      invFun := rotMap c (-s)
      left_inv := rotMap_inv c s hcs
      right_inv := rotMap_inv' c s hcs
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  have hH : ∀ z, H z = rotMap c s z := fun _ => rfl
  have hU' : IsOpen (rotMap c s '' U) := by
    have := H.isOpen_image.mpr hU
    simpa [hH] using this
  have hconn' : IsConnected (rotMap c s '' U) :=
    hconn.image _ (LinearMap.continuous_of_finiteDimensional _).continuousOn
  have hinj : Function.Injective (rotMap c s) := H.injective
  have hdisj' : ∀ z ∈ rotMap c s '' U, z + (ℓ, (0 : ℝ)) ∉ rotMap c s '' U := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hweq⟩
    apply hdisj z hz
    have : rotMap c s w = rotMap c s (z + t) := by
      rw [map_add, hρt]; exact hweq
    rw [← hinj this]
    exact hw
  obtain ⟨z0, hz0⟩ := hconn.nonempty
  have hbound : ∀ z ∈ U, ∀ w ∈ U,
      |(rotMap c s z).1 - (rotMap c s w).1| ≤ D ∧ |(rotMap c s z).2 - (rotMap c s w).2| ≤ D := by
    intro z hz w hw
    have h := hdiam z hz w hw
    rw [rotMap_apply, rotMap_apply]
    constructor
    · apply abs_le_of_sq_le_sq _ hD
      nlinarith [sq_nonneg (c * (z.2 - w.2) - s * (z.1 - w.1)), hcs]
    · apply abs_le_of_sq_le_sq _ hD
      nlinarith [sq_nonneg (c * (z.1 - w.1) + s * (z.2 - w.2)), hcs]
  let Y : Set ℝ := (fun z => (rotMap c s z).2) '' U
  have hYne : Y.Nonempty := ⟨_, z0, hz0, rfl⟩
  have hYbdd : BddBelow Y := ⟨(rotMap c s z0).2 - D, by
    rintro _ ⟨z, hz, rfl⟩
    have := (abs_le.mp (hbound z0 hz0 z hz).2).2
    linarith⟩
  set C := sInf Y with hCdef
  have hrect : rotMap c s '' U ⊆
      Set.Icc ((rotMap c s z0).1 - D) ((rotMap c s z0).1 + D) ×ˢ Set.Icc C (C + D) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, csInf_le hYbdd ⟨z, hz, rfl⟩, ?_⟩
    · have := abs_le.mp (hbound z hz z0 hz0).1
      constructor <;> linarith [this.1, this.2]
    · have : (rotMap c s z).2 - D ≤ C := by
        apply le_csInf hYne
        rintro _ ⟨w, hw, rfl⟩
        have := abs_le.mp (hbound z hz w hw).2
        linarith [this.1, this.2]
      linarith
  have harea := horizontal_area_le_of_connected hU' hconn'
    (by linarith : (rotMap c s z0).1 - D ≤ (rotMap c s z0).1 + D) (by linarith : C ≤ C + D)
    hℓ hrect hdisj'
  have hvol : volume.real (rotMap c s '' U) = volume.real U := by
    simp [Measure.real, volume_image_rotMap c s hcs]
  rw [hvol] at harea
  calc volume.real U ≤ ℓ * (C + D - C) := harea
    _ = ℓ * D := by ring

#print axioms translation_area_le_of_connected

/-- Rotation data for a nonzero vector: `rotMap c s` sends `v` to `(ℓ, 0)`. -/
theorem exists_rotation_to_horizontal {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ ℓ c s : ℝ, 0 < ℓ ∧ c ^ 2 + s ^ 2 = 1 ∧ rotMap c s v = (ℓ, 0) := by
  have hsq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra h
    apply hv
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext h1 h2
  have hℓ : 0 < Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_pos.mpr hsq
  have hℓ2 : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hsq.le
  set ℓ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  refine ⟨ℓ, v.1 / ℓ, v.2 / ℓ, hℓ, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hℓ2]
    exact div_self (pow_pos hℓ 2).ne'
  · rw [rotMap_apply]
    ext
    · simp only
      field_simp
      nlinarith [hℓ2]
    · simp only
      field_simp
      ring

/-- Free-translation lemma for an arbitrary nonzero translation vector. -/
theorem no_integer_multiple_translate_of_disjoint
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconn : IsConnected U)
    {v : ℝ × ℝ} (hv : v ≠ 0) (hdisj : ∀ z ∈ U, z + v ∉ U)
    {z : ℝ × ℝ} (hz : z ∈ U) {n : ℤ} (hn : n ≠ 0) :
    z + (n : ℝ) • v ∉ U := by
  obtain ⟨ℓ, c, s, hℓ, hcs, hρv⟩ := exists_rotation_to_horizontal hv
  let H : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := rotMap c s
      invFun := rotMap c (-s)
      left_inv := rotMap_inv c s hcs
      right_inv := rotMap_inv' c s hcs
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  have hH : ∀ w, H w = rotMap c s w := fun _ => rfl
  have hU' : IsOpen (rotMap c s '' U) := by
    have := H.isOpen_image.mpr hU
    simpa [hH] using this
  have hconn' : IsConnected (rotMap c s '' U) :=
    hconn.image _ (LinearMap.continuous_of_finiteDimensional _).continuousOn
  have hinj : Function.Injective (rotMap c s) := H.injective
  have hdisj' : ∀ w ∈ rotMap c s '' U, w + (ℓ, (0 : ℝ)) ∉ rotMap c s '' U := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hweq⟩
    apply hdisj w hw
    have : rotMap c s w' = rotMap c s (w + v) := by
      rw [map_add, hρv]; exact hweq
    rw [← hinj this]
    exact hw'
  -- Pairwise disjointness of the horizontal integer multiples of the step `ℓ`.
  have key : ∀ x ∈ rotMap c s '' U, ∀ k : ℤ, k ≠ 0 → x + ((k : ℝ) * ℓ, (0 : ℝ)) ∉ rotMap c s '' U := by
    intro x hx k hk
    let ϕ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      Homeomorph.prodCongr (Homeomorph.mulRight₀ ℓ⁻¹ (inv_ne_zero hℓ.ne')) (Homeomorph.refl ℝ)
    have hϕ : ∀ w : ℝ × ℝ, ϕ w = (w.1 * ℓ⁻¹, w.2) := fun _ => rfl
    have hV : IsOpen (ϕ '' (rotMap c s '' U)) := ϕ.isOpen_image.mpr hU'
    have hC : IsConnected (ϕ '' (rotMap c s '' U)) := hconn'.image ϕ ϕ.continuous.continuousOn
    have hunit : ∀ w ∈ ϕ '' (rotMap c s '' U), w + ((1 : ℝ), (0 : ℝ)) ∉ ϕ '' (rotMap c s '' U) := by
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hweq⟩
      apply hdisj' w hw
      have hw'' : w' = w + (ℓ, (0 : ℝ)) := by
        rw [hϕ, hϕ] at hweq
        have h1 := congrArg Prod.fst hweq
        have h2 := congrArg Prod.snd hweq
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        ext
        · simp only [Prod.fst_add]
          field_simp at h1
          linarith
        · simpa using h2
      rw [← hw'']
      exact hw'
    intro hmem
    apply no_integer_translate_of_unit_disjoint hV hC hunit (Set.mem_image_of_mem ϕ hx) hk
    refine ⟨_, hmem, ?_⟩
    rw [hϕ, hϕ]
    ext
    · simp only [Prod.fst_add]
      field_simp
    · simp
  intro hmem
  apply key (rotMap c s z) (Set.mem_image_of_mem _ hz) n hn
  refine ⟨_, hmem, ?_⟩
  rw [map_add, map_smul, hρv]
  ext <;> simp

#print axioms no_integer_multiple_translate_of_disjoint

end NearPerfectCongruentTiles
