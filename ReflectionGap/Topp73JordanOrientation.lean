/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
Adapted from Isoperimetric.Topology.Orientation at commit
919aa52aca02625e4525d67d688940261ab5d459. The adapted version
uses the direct continuous interval path and only the minimal imported
Jordan and winding modules.
-/
import Isoperimetric.Topology.NormalWindingJump
import MovingSofa.Curve.Jordan.Separation

/-!
# Winding orientation from Jordan geometry

Winding is constant on each complement component and vanishes on the unbounded one. A local
unit jump forces winding to be uniformly positive or negative one on the interior of the
arclength loop.
-/

noncomputable section

open Set

namespace Isoperimetric

/-- Winding is constant on every preconnected subset of the complement of a
continuous closed loop. This uses MovingSofa's local constancy theorem. -/
theorem curveWinding_eq_on_preconnected_complement {a b : ℝ} (hab : a ≤ b)
    {x : Icc a b → Plane} (hx : Continuous x)
    (hclosed : x ⟨a, le_rfl, hab⟩ = x ⟨b, hab, le_rfl⟩)
    {S : Set Plane} (hS : IsPreconnected S) (havoid : S ⊆ (range x)ᶜ)
    {p q : Plane} (hp : p ∈ S) (hq : q ∈ S) :
    MovingSofa.curveWinding hab x p = MovingSofa.curveWinding hab x q := by
  let _ : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hlc : IsLocallyConstant (fun z : S ↦ MovingSofa.curveWinding hab x z.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    obtain ⟨W, hW, hzW, heq⟩ := MovingSofa.curveWinding_locally_constant_off_range
      hab hx hclosed (havoid z.property)
    exact ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hzW,
      fun z' hz' ↦ heq z'.val hz'⟩
  exact hlc.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

/-- The four geometric hypotheses imply a genuine winding orientation for the
arclength loop. No orientation is supplied as an additional assumption. -/
theorem RectifiableJordan.exists_orientation_arclength {γ : ℝ → Plane} (h : RectifiableJordan γ) :
    ∃ b : Bool, MovingSofa.IsOrientedJordanParametrization (by norm_num : (0 : ℝ) ≤ 1)
      (trace (arclengthParam γ)) b
        (fun t : Icc (0 : ℝ) 1 ↦ arclengthParam γ t) := by
  let ha := h.arclengthParam_isRectifiableJordan
  let x : Icc (0 : ℝ) 1 → Plane := fun t ↦ arclengthParam γ t
  have hx : Continuous x := continuousOn_iff_continuous_domRestrict.mp ha.continuousOn
  have hxclosed : x ⟨0, by norm_num⟩ = x ⟨1, by norm_num⟩ := ha.closed
  have hrange : range x = trace (arclengthParam γ) := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨U, V, hUopen, hVopen, hUconn, hVconn, hUb, hVb, hdisj, hcover,
    hfrontU, hfrontV, hcompU, hcompV⟩ := MovingSofa.jordan_separation ha.isJordanCurve
  have hUavoid : U ⊆ (range x)ᶜ := by
    rw [hrange]
    exact subset_union_left.trans hcover.subset
  have hVavoid : V ⊆ (range x)ᶜ := by
    rw [hrange]
    exact subset_union_right.trans hcover.subset
  have hUconst {p q : Plane} (hp : p ∈ U) (hq : q ∈ U) :
      MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x p =
        MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x q :=
    curveWinding_eq_on_preconnected_complement (by norm_num) hx hxclosed
      hUconn.isPreconnected hUavoid hp hq
  have hVzero {p : Plane} (hp : p ∈ V) :
      MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x p = 0 := by
    apply MovingSofa.curveWinding_eq_zero_of_unbounded_component (by norm_num) hx hxclosed
      (hVavoid hp)
    rw [hrange, hcompV p hp]
    exact hVb
  have hIntU : MovingSofa.jordanInterior (trace (arclengthParam γ)) ⊆ U := by
    intro z hz
    have hzout := hz.1
    have hzUV : z ∈ U ∪ V := by rw [hcover]; exact hzout
    rcases hzUV with hzU | hzV
    · exact hzU
    · exact False.elim (hVb (by simpa only [hcompV z hzV] using hz.2))
  obtain ⟨p, q, hp, hq, hjump⟩ := h.exists_winding_jump
  change MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x p -
    MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x q = 1 at hjump
  have hpUV : p ∈ U ∪ V := by rw [hcover, ← hrange]; exact hp
  have hqUV : q ∈ U ∪ V := by rw [hcover, ← hrange]; exact hq
  have hwind : ∃ b : Bool, ∀ z ∈ MovingSofa.jordanInterior (trace (arclengthParam γ)),
      MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x z = if b then 1 else -1 := by
    rcases hpUV with hpU | hpV <;> rcases hqUV with hqU | hqV
    · have heq := hUconst hpU hqU
      rw [heq, sub_self] at hjump
      norm_num at hjump
    · refine ⟨true, fun z hz ↦ ?_⟩
      rw [hVzero hqV, sub_zero] at hjump
      exact (hUconst (hIntU hz) hpU).trans hjump
    · refine ⟨false, fun z hz ↦ ?_⟩
      rw [hVzero hpV, zero_sub] at hjump
      have hqm : MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x q = -1 := by linarith
      exact (hUconst (hIntU hz) hqU).trans hqm
    · rw [hVzero hpV, hVzero hqV] at hjump
      norm_num at hjump
  obtain ⟨b, hb⟩ := hwind
  refine ⟨b, by norm_num, ha.isJordanCurve, hx, hrange, hxclosed, ?_, hb⟩
  intro s hs t ht heq
  apply Subtype.ext
  exact ha.injectiveOn ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ heq


private theorem intervalPath_range (γ : ℝ → Plane) :
    range (fun t : Icc (0 : ℝ) 1 ↦ γ t) = trace γ := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

theorem RectifiableJordan.curveWinding_arclengthParam_direct {γ : ℝ → Plane}
    (h : RectifiableJordan γ) {p : Plane} (hp : p ∉ trace γ) :
    MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1)
      (fun t : Icc (0 : ℝ) 1 ↦ arclengthParam γ t) p =
    MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1)
      (fun t : Icc (0 : ℝ) 1 ↦ γ t) p := by
  let ha := h.arclengthParam_isRectifiableJordan
  have hp' : p ∉ range (fun t : Icc (0 : ℝ) 1 ↦ arclengthParam γ t) := by
    rw [intervalPath_range, h.trace_arclengthParam]
    exact hp
  obtain ⟨θ, hθ⟩ := MovingSofa.exists_curveAngleLift_of_avoids
    (by norm_num : (0 : ℝ) < 1)
    (continuousOn_iff_continuous_domRestrict.mp ha.continuousOn) hp'
  have hfactor : (fun t : Icc (0 : ℝ) 1 ↦ γ t) =
      (fun t : Icc (0 : ℝ) 1 ↦ arclengthParam γ t) ∘ h.normalizedLengthMap := by
    funext t
    exact (h.arclengthParam_normalizedLength t.property).symm
  rw [hfactor]
  exact (MovingSofa.curveWinding_comp_of_endpoints
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    ⟨θ, hθ⟩ h.continuous_normalizedLengthMap
    h.normalizedLengthMap_zero h.normalizedLengthMap_one).symm

theorem RectifiableJordan.exists_orientation_direct {γ : ℝ → Plane}
    (h : RectifiableJordan γ) :
    ∃ b : Bool, MovingSofa.IsOrientedJordanParametrization
      (by norm_num : (0 : ℝ) ≤ 1) (trace γ) b
      (fun t : Icc (0 : ℝ) 1 ↦ γ t) := by
  obtain ⟨b, _, _, _, _, _, _, hwind⟩ := h.exists_orientation_arclength
  refine ⟨b, by norm_num, h.isJordanCurve,
    continuousOn_iff_continuous_domRestrict.mp h.continuousOn,
    intervalPath_range γ, h.closed, ?_, ?_⟩
  · intro s hs t ht heq
    apply Subtype.ext
    exact h.injectiveOn ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ heq
  · intro p hp
    rw [← h.curveWinding_arclengthParam_direct hp.1]
    apply hwind p
    rwa [h.trace_arclengthParam]

theorem RectifiableJordan.curveWinding_eq_zero_or_one_or_neg_one
    {γ : ℝ → Plane} (h : RectifiableJordan γ) {p : Plane}
    (hp : p ∉ trace γ) :
    MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1)
      (fun t : Icc (0 : ℝ) 1 ↦ γ t) p = 0 ∨
    MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1)
      (fun t : Icc (0 : ℝ) 1 ↦ γ t) p = 1 ∨
    MovingSofa.curveWinding (by norm_num : (0 : ℝ) ≤ 1)
      (fun t : Icc (0 : ℝ) 1 ↦ γ t) p = -1 := by
  let x : Icc (0 : ℝ) 1 → Plane := fun t ↦ γ t
  by_cases hInt : p ∈ MovingSofa.jordanInterior (trace γ)
  · obtain ⟨b, hb⟩ := h.exists_orientation_direct
    have hw := hb.2.2.2.2.2.2 p hInt
    cases b with
    | false => exact Or.inr (Or.inr (by simpa [x] using hw))
    | true => exact Or.inr (Or.inl (by simpa [x] using hw))
  · have hUnbounded : ¬ Bornology.IsBounded
        (connectedComponentIn (trace γ)ᶜ p) := by
      intro hBounded
      exact hInt ⟨hp, hBounded⟩
    have hx : Continuous x :=
      continuousOn_iff_continuous_domRestrict.mp h.continuousOn
    have hp' : p ∉ range x := by
      rw [show range x = trace γ from intervalPath_range γ]
      exact hp
    have hw := MovingSofa.curveWinding_eq_zero_of_unbounded_component
      (by norm_num : (0 : ℝ) ≤ 1) hx h.closed hp'
      (by simpa only [show range x = trace γ from intervalPath_range γ]
        using hUnbounded)
    exact Or.inl (by simpa [x] using hw)

/-- For a rectifiable simple closed path, every continuous angle lift changes
by at most one full turn. This is the form needed for the cylinder argument. -/
theorem RectifiableJordan.angleLift_endpoint_increment_cases
    {γ : ℝ → Plane} (h : RectifiableJordan γ) {p : Plane}
    (hp : p ∉ trace γ) {θ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hθ : MovingSofa.IsCurveAngleLift
      (fun t : Set.Icc (0 : ℝ) 1 ↦ γ t) p θ) :
    (θ ⟨1, by norm_num, le_rfl⟩ - θ ⟨0, le_rfl, by norm_num⟩) /
      (2 * Real.pi) = 0 ∨
    (θ ⟨1, by norm_num, le_rfl⟩ - θ ⟨0, le_rfl, by norm_num⟩) /
      (2 * Real.pi) = 1 ∨
    (θ ⟨1, by norm_num, le_rfl⟩ - θ ⟨0, le_rfl, by norm_num⟩) /
      (2 * Real.pi) = -1 := by
  rw [← hθ.curveWinding_eq (by norm_num : (0 : ℝ) ≤ 1)]
  exact h.curveWinding_eq_zero_or_one_or_neg_one hp

/-- A simple closed path projected from a covering path can have only deck
displacement zero or one step in either direction. -/
theorem RectifiableJordan.integer_deck_displacement_cases
    {γ : ℝ → Plane} (h : RectifiableJordan γ) {p : Plane}
    (hp : p ∉ trace γ) {θ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hθ : MovingSofa.IsCurveAngleLift
      (fun t : Set.Icc (0 : ℝ) 1 ↦ γ t) p θ) (n : ℤ)
    (hinc : θ ⟨1, by norm_num, le_rfl⟩ - θ ⟨0, le_rfl, by norm_num⟩ =
      2 * Real.pi * n) : n = 0 ∨ n = 1 ∨ n = -1 := by
  have hcases := h.angleLift_endpoint_increment_cases hp hθ
  rw [hinc] at hcases
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : (n : ℝ) = 0 ∨ (n : ℝ) = 1 ∨ (n : ℝ) = -1 := by
    simpa [mul_div_cancel_left₀, hpi] using hcases
  rcases hreal with h0 | h1 | hm1
  · exact Or.inl (by simpa using h0)
  · exact Or.inr (Or.inl (by simpa using h1))
  · exact Or.inr (Or.inr (Int.cast_inj.mp (by simpa only [Int.cast_neg, Int.cast_one] using hm1)))

#print axioms RectifiableJordan.exists_orientation_arclength
#print axioms RectifiableJordan.curveWinding_arclengthParam_direct
#print axioms RectifiableJordan.exists_orientation_direct
#print axioms RectifiableJordan.curveWinding_eq_zero_or_one_or_neg_one
#print axioms RectifiableJordan.angleLift_endpoint_increment_cases
#print axioms RectifiableJordan.integer_deck_displacement_cases

end Isoperimetric
