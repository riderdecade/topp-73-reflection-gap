import Mathlib

/-! Lifting a connected open set avoiding the origin through the covering
map `Complex.exp`.  The lift is a connected component of the preimage; it
is open and connected, lies over the set, and covers it. -/

namespace NearPerfectCongruentTiles

open Set

theorem exists_exp_lift_component {C : Set ℂ} (hC : IsOpen C) (hconn : IsConnected C)
    (h0 : (0 : ℂ) ∉ C) :
    ∃ L : Set ℂ, IsOpen L ∧ IsConnected L ∧ (∀ ζ ∈ L, Complex.exp ζ ∈ C) ∧
      C ⊆ Complex.exp '' L := by
  set P : Set ℂ := Complex.exp ⁻¹' C with hPdef
  have hP : IsOpen P := hC.preimage Complex.continuous_exp
  obtain ⟨z0, hz0⟩ := hconn.nonempty
  have hz0ne : z0 ≠ 0 := fun h => h0 (h ▸ hz0)
  set ζ0 : ℂ := Complex.log z0 with hζ0
  have hexp0 : Complex.exp ζ0 = z0 := Complex.exp_log hz0ne
  have hζ0P : ζ0 ∈ P := by
    show Complex.exp ζ0 ∈ C
    rw [hexp0]; exact hz0
  refine ⟨connectedComponentIn P ζ0, hP.connectedComponentIn, ?_,
    fun ζ hζ => connectedComponentIn_subset P ζ0 hζ, ?_⟩
  · exact isConnected_connectedComponentIn_iff.mpr hζ0P
  · intro w hw
    have hpc : IsPathConnected C := (hC.isConnected_iff_isPathConnected).mp hconn
    have hjoin := hpc.joinedIn z0 hz0 w hw
    let γ : Path z0 w := hjoin.somePath
    have hγC : ∀ t, γ t ∈ C := hjoin.somePath_mem
    have hγne : ∀ t, γ t ≠ 0 := fun t h => h0 (h ▸ hγC t)
    let γX : C(unitInterval, {z : ℂ // z ≠ 0}) :=
      ⟨fun t => ⟨γ t, hγne t⟩, γ.continuous.subtype_mk _⟩
    have hcov := Complex.isCoveringMap_exp
    have hstart : γX 0 =
        (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ζ0 := by
      apply Subtype.ext
      simp [γX, hexp0]
    let Γ := hcov.liftPath γX ζ0 hstart
    have hlift : ∀ t, Complex.exp (Γ t) = γ t := by
      intro t
      have := congrFun (hcov.liftPath_lifts γX ζ0 hstart) t
      simpa [γX, Function.comp] using congrArg Subtype.val this
    have hΓ0 : Γ 0 = ζ0 := hcov.liftPath_zero γX ζ0 hstart
    have hrange : IsPreconnected (range Γ) := isPreconnected_range Γ.continuous
    have hsub : range Γ ⊆ P := by
      rintro _ ⟨t, rfl⟩
      show Complex.exp (Γ t) ∈ C
      rw [hlift]; exact hγC t
    have hin := hrange.subset_connectedComponentIn (x := ζ0) ⟨0, hΓ0⟩ hsub
    exact ⟨Γ 1, hin ⟨1, rfl⟩, by rw [hlift]; simp⟩

#print axioms exists_exp_lift_component

end NearPerfectCongruentTiles
