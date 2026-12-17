import ReflectionGap.Topp73ConnectedAreaBound
import ReflectionGap.Topp73InjectiveArc

/-! The free-translation lemma for open connected planar sets.

If an open connected set `U` is disjoint from its translate by the unit
horizontal vector, then no two of its points differ by a nonzero integer
horizontal vector.  This is Le Roux's free-disk lemma for translations; the
proof joins the two points by an injective Lipschitz arc and applies the
verified Jordan winding bound on the cylinder `ℝ² / ℤ(1,0)`. -/

namespace NearPerfectCongruentTiles

open Topp73Reflections

theorem no_integer_translate_of_unit_disjoint
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconn : IsConnected U)
    (hdisj : ∀ z ∈ U, z + ((1 : ℝ), (0 : ℝ)) ∉ U)
    {x : ℝ × ℝ} (hx : x ∈ U) {n : ℤ} (hn : n ≠ 0) :
    x + ((n : ℝ), (0 : ℝ)) ∉ U := by
  intro hy
  have hne : x ≠ x + ((n : ℝ), (0 : ℝ)) := by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1
    exact hn h1
  obtain ⟨γ, K, hLip, hinj, h0, h1, hmem⟩ := exists_injective_lipschitz_arc hU hconn hx hy hne
  have hclosed : cylinderProjection (γ 0) = cylinderProjection (γ 1) := by
    rw [h0, h1]
    exact (cylinderProjection_eq_iff _ _).mpr ⟨by simp, -n, by simp⟩
  have hne' : γ 0 ≠ γ 1 := by rw [h0, h1]; exact hne
  obtain ⟨s, t, hs, ht, hst, hcase⟩ :=
    simple_lipschitz_arc_has_unit_deck_collision γ K hLip hinj hclosed hne'
  have hsU := hmem s hs
  have htU := hmem t ht
  rcases hcase with h | h
  · exact hdisj (γ t) htU (by
      have : γ t + ((1 : ℝ), (0 : ℝ)) = γ s := by
        ext <;> simp [h, hst]
      rw [this]; exact hsU)
  · exact hdisj (γ s) hsU (by
      have : γ s + ((1 : ℝ), (0 : ℝ)) = γ t := by
        ext <;> simp [h, hst]
      rw [this]; exact htU)

#print axioms no_integer_translate_of_unit_disjoint

/-- Area bound for an open connected set disjoint from its translate by
`(a,0)`, with `a > 0`: the area is at most `a` times the height of a
bounding rectangle. -/
theorem horizontal_area_le_of_connected
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconn : IsConnected U)
    {A B C D a : ℝ} (hAB : A ≤ B) (hCD : C ≤ D) (ha : 0 < a)
    (hbounded : U ⊆ Set.Icc A B ×ˢ Set.Icc C D)
    (hdisj : ∀ z ∈ U, z + (a, (0 : ℝ)) ∉ U) :
    MeasureTheory.volume.real U ≤ a * (D - C) := by
  let ϕ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    Homeomorph.prodCongr (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')) (Homeomorph.refl ℝ)
  have hϕ : ∀ z : ℝ × ℝ, ϕ z = (z.1 * a⁻¹, z.2) := fun _ => rfl
  have hU' : IsOpen (ϕ '' U) := ϕ.isOpen_image.mpr hU
  have hconn' : IsConnected (ϕ '' U) := hconn.image ϕ ϕ.continuous.continuousOn
  have hunit : ∀ z ∈ ϕ '' U, z + ((1 : ℝ), (0 : ℝ)) ∉ ϕ '' U := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hweq⟩
    apply hdisj z hz
    have hw' : w = z + (a, (0 : ℝ)) := by
      rw [hϕ, hϕ] at hweq
      have h1 := congrArg Prod.fst hweq
      have h2 := congrArg Prod.snd hweq
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      ext
      · simp only [Prod.fst_add]
        field_simp at h1
        linarith
      · simpa using h2
    rw [← hw']
    exact hw
  have hpd : (Set.univ : Set ℕ).PairwiseDisjoint
      (fun n : ℕ => (fun x : ℝ × ℝ => x + ((n : ℝ) * a, 0)) '' U) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyeq⟩
    have hint : ((m : ℤ) - n) ≠ 0 := by
      intro h
      exact hmn (by exact_mod_cast sub_eq_zero.mp h)
    have key := no_integer_translate_of_unit_disjoint hU' hconn' hunit
      (Set.mem_image_of_mem ϕ hx) hint
    apply key
    refine ⟨y, hy, ?_⟩
    rw [hϕ, hϕ]
    have h1 := congrArg Prod.fst hyeq
    have h2 := congrArg Prod.snd hyeq
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext
    · simp only [Prod.fst_add]
      push_cast
      field_simp
      linarith
    · simpa using h2
  exact horizontal_area_le_step_mul_height U A B C D a hU.measurableSet hAB hCD ha hbounded hpd

#print axioms horizontal_area_le_of_connected

end NearPerfectCongruentTiles
