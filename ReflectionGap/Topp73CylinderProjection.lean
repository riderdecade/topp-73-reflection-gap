import Mathlib
import ReflectionGap.Topp73JordanOrientation

/-! The elementary covering-space geometry used by the translation argument.
This file does not assert a connected-open-set packing theorem. -/

noncomputable section

namespace NearPerfectCongruentTiles

/-- Quotient the horizontal coordinate modulo integer translation, retaining
the vertical coordinate. -/
def cylinderProjection (z : ℝ × ℝ) : ℝ × Circle :=
  (z.2, Circle.exp (2 * Real.pi * z.1))

theorem continuous_cylinderProjection : Continuous cylinderProjection := by
  unfold cylinderProjection
  exact continuous_snd.prodMk
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst))

theorem cylinderProjection_eq_iff (u v : ℝ × ℝ) :
    cylinderProjection u = cylinderProjection v ↔
      u.2 = v.2 ∧ ∃ n : ℤ, u.1 = v.1 + n := by
  constructor
  · intro h
    have hy : u.2 = v.2 := congrArg Prod.fst h
    have hangle : Circle.exp (2 * Real.pi * u.1) =
        Circle.exp (2 * Real.pi * v.1) := congrArg Prod.snd h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hangle
    refine ⟨hy, n, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hpi)
    calc
      (2 * Real.pi) * u.1 = (2 * Real.pi) * v.1 + (n : ℝ) * (2 * Real.pi) := hn
      _ = (2 * Real.pi) * (v.1 + n) := by ring
  · rintro ⟨hy, n, hn⟩
    apply Prod.ext hy
    apply Circle.exp_eq_exp.mpr
    refine ⟨n, ?_⟩
    rw [hn]
    ring

theorem cylinderProjection_ne_zero_step {u v : ℝ × ℝ}
    (h : cylinderProjection u = cylinderProjection v)
    (hneq : u ≠ v) :
    ∃ n : ℤ, n ≠ 0 ∧ u.1 = v.1 + n := by
  obtain ⟨hy, n, hn⟩ := cylinderProjection_eq_iff u v |>.mp h
  refine ⟨n, ?_, hn⟩
  intro hz
  apply hneq
  apply Prod.ext
  · simpa [hz] using hn
  · exact hy

/-- The cylinder identified with the punctured plane using logarithmic radius.
The fixed linear isometry keeps the target exactly Isoperimetric's plane. -/
def cylinderToPlane (z : ℝ × Circle) : Isoperimetric.Plane :=
  JordanCurve.Arcs.complexLIE ((Real.exp z.1 : ℂ) * (z.2 : ℂ))

private theorem complexLIE_coord_zero (z : ℂ) :
    (JordanCurve.Arcs.complexLIE z) 0 = z.re := by
  simp [JordanCurve.Arcs.complexLIE, Complex.isometryOfOrthonormal_apply,
    EuclideanSpace.basisFun_apply]

private theorem complexLIE_coord_one (z : ℂ) :
    (JordanCurve.Arcs.complexLIE z) 1 = z.im := by
  simp [JordanCurve.Arcs.complexLIE, Complex.isometryOfOrthonormal_apply,
    EuclideanSpace.basisFun_apply]

private theorem circle_exp_re (θ : ℝ) :
    ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  calc
    _ = (Complex.cos (θ : ℂ)).re := by simp [Circle.coe_exp, Complex.exp_mul_I]
    _ = Real.cos θ := (congrArg Complex.re (Complex.ofReal_cos θ)).symm

private theorem circle_exp_im (θ : ℝ) :
    ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  calc
    _ = (Complex.sin (θ : ℂ)).re := by simp [Circle.coe_exp, Complex.exp_mul_I]
    _ = Real.sin θ := (congrArg Complex.re (Complex.ofReal_sin θ)).symm

theorem cylinderToPlane_coord_zero (z : ℝ × Circle) :
    (cylinderToPlane z) 0 = Real.exp z.1 * (z.2 : ℂ).re := by
  rw [cylinderToPlane, complexLIE_coord_zero]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem cylinderToPlane_coord_one (z : ℝ × Circle) :
    (cylinderToPlane z) 1 = Real.exp z.1 * (z.2 : ℂ).im := by
  rw [cylinderToPlane, complexLIE_coord_one]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem cylinderToPlane_norm (z : ℝ × Circle) :
    ‖cylinderToPlane z‖ = Real.exp z.1 := by
  simp [cylinderToPlane, JordanCurve.Arcs.complexLIE.norm_map,
    norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), z.2.norm_coe]

theorem continuous_cylinderToPlane : Continuous cylinderToPlane := by
  unfold cylinderToPlane
  apply JordanCurve.Arcs.complexLIE.continuous.comp
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)

theorem cylinderToPlane_injective : Function.Injective cylinderToPlane := by
  intro u v huv
  have hc : (Real.exp u.1 : ℂ) * (u.2 : ℂ) =
      (Real.exp v.1 : ℂ) * (v.2 : ℂ) :=
    JordanCurve.Arcs.complexLIE.injective huv
  have hn := congrArg norm hc
  have hr : Real.exp u.1 = Real.exp v.1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hn
  have hfirst : u.1 = v.1 := Real.exp_injective hr
  have hsecond : u.2 = v.2 := by
    apply Subtype.ext
    have hexp : (Real.exp u.1 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero u.1)
    exact mul_left_cancel₀ hexp (by simpa [hfirst] using hc)
  exact Prod.ext hfirst hsecond

theorem cylinderToPlane_ne_zero (z : ℝ × Circle) :
    cylinderToPlane z ≠ 0 := by
  intro hz
  have hc : (Real.exp z.1 : ℂ) * (z.2 : ℂ) = 0 :=
    JordanCurve.Arcs.complexLIE.injective (by simpa [cylinderToPlane] using hz)
  exact (mul_ne_zero (by exact_mod_cast (Real.exp_ne_zero z.1)) z.2.coe_ne_zero) hc

def projectedPlanePath (γ : ℝ → ℝ × ℝ) : ℝ → Isoperimetric.Plane :=
  cylinderToPlane ∘ cylinderProjection ∘ γ

def planeProjection : ℝ × ℝ → Isoperimetric.Plane :=
  cylinderToPlane ∘ cylinderProjection

theorem contDiff_planeProjection : ContDiff ℝ 1 planeProjection := by
  apply (contDiff_piLp _).2
  intro i
  fin_cases i
  · have h : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        Real.exp z.2 * Real.cos (2 * Real.pi * z.1)) := by fun_prop
    convert h using 1
    funext z
    change (cylinderToPlane (z.2, Circle.exp (2 * Real.pi * z.1))) 0 =
      Real.exp z.2 * Real.cos (2 * Real.pi * z.1)
    rw [cylinderToPlane_coord_zero, circle_exp_re]
  · have h : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        Real.exp z.2 * Real.sin (2 * Real.pi * z.1)) := by fun_prop
    convert h using 1
    funext z
    change (cylinderToPlane (z.2, Circle.exp (2 * Real.pi * z.1))) 1 =
      Real.exp z.2 * Real.sin (2 * Real.pi * z.1)
    rw [cylinderToPlane_coord_one, circle_exp_im]

theorem projectedPlanePath_coord_zero (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    (projectedPlanePath γ t) 0 =
      Real.exp (γ t).2 * Real.cos (2 * Real.pi * (γ t).1) := by
  simp only [projectedPlanePath, Function.comp_apply, cylinderProjection,
    cylinderToPlane_coord_zero, circle_exp_re]

theorem projectedPlanePath_coord_one (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    (projectedPlanePath γ t) 1 =
      Real.exp (γ t).2 * Real.sin (2 * Real.pi * (γ t).1) := by
  simp only [projectedPlanePath, Function.comp_apply, cylinderProjection,
    cylinderToPlane_coord_one, circle_exp_im]

theorem projectedPlanePath_norm (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    ‖projectedPlanePath γ t‖ = Real.exp (γ t).2 := by
  exact cylinderToPlane_norm (cylinderProjection (γ t))

theorem zero_not_mem_projectedPlanePath_trace (γ : ℝ → ℝ × ℝ) :
    (0 : Isoperimetric.Plane) ∉ Isoperimetric.trace (projectedPlanePath γ) := by
  rintro ⟨t, _, ht⟩
  exact cylinderToPlane_ne_zero (cylinderProjection (γ t))
    (by simpa [projectedPlanePath, Function.comp_def] using ht)

theorem projectedPlanePath_eq_iff (γ : ℝ → ℝ × ℝ) (s t : ℝ) :
    projectedPlanePath γ s = projectedPlanePath γ t ↔
      cylinderProjection (γ s) = cylinderProjection (γ t) := by
  exact cylinderToPlane_injective.eq_iff

theorem projectedPlanePath_continuousOn (γ : ℝ → ℝ × ℝ)
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (projectedPlanePath γ) (Set.Icc (0 : ℝ) 1) := by
  exact (continuous_cylinderToPlane.comp continuous_cylinderProjection).comp_continuousOn hγ

theorem projectedPlanePath_angleLift (γ : ℝ → ℝ × ℝ)
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) :
    MovingSofa.IsCurveAngleLift
      (fun t : Set.Icc (0 : ℝ) 1 ↦ projectedPlanePath γ t) 0
      (fun t : Set.Icc (0 : ℝ) 1 ↦ 2 * Real.pi * (γ t).1) := by
  have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ γ t) :=
    continuousOn_iff_continuous_domRestrict.mp hγ
  refine ⟨continuous_const.mul (continuous_fst.comp hc), ?_⟩
  intro t
  constructor
  · simp only [sub_zero]
    rw [projectedPlanePath_coord_zero, projectedPlanePath_norm]
    exact (mul_div_cancel_left₀ _ (Real.exp_ne_zero _)).symm
  · simp only [sub_zero]
    rw [projectedPlanePath_coord_one, projectedPlanePath_norm]
    exact (mul_div_cancel_left₀ _ (Real.exp_ne_zero _)).symm

theorem projectedPlanePath_boundedVariation_of_lipschitz
    (γ : ℝ → ℝ × ℝ) {K : NNReal}
    (hLip : LipschitzOnWith K (projectedPlanePath γ) (Set.Icc (0 : ℝ) 1)) :
    BoundedVariationOn (projectedPlanePath γ) (Set.Icc (0 : ℝ) 1) := by
  have hlocal := hLip.locallyBoundedVariationOn
  change (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
    BoundedVariationOn (projectedPlanePath γ)
      (Set.Icc (0 : ℝ) 1 ∩ Set.Icc a b)) at hlocal
  simpa only [Set.inter_self] using hlocal 0 1 (by norm_num) (by norm_num)

/-- The smooth cylinder-to-plane map carries any Lipschitz return arc on the
compact unit interval to a rectifiable path. -/
theorem projectedPlanePath_boundedVariation_of_lipschitz_arc
    (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    {K : NNReal} (hLip : LipschitzOnWith K γ (Set.Icc (0 : ℝ) 1)) :
    BoundedVariationOn (projectedPlanePath γ) (Set.Icc (0 : ℝ) 1) := by
  have hcompact : IsCompact (γ '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hγ
  have hlocal : LocallyLipschitzOn (γ '' Set.Icc (0 : ℝ) 1) planeProjection :=
    contDiff_planeProjection.locallyLipschitz.locallyLipschitzOn
  obtain ⟨Kf, hF⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  have hBVγ : BoundedVariationOn γ (Set.Icc (0 : ℝ) 1) := by
    have hlocalγ := hLip.locallyBoundedVariationOn
    change (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      BoundedVariationOn γ (Set.Icc (0 : ℝ) 1 ∩ Set.Icc a b)) at hlocalγ
    simpa only [Set.inter_self] using hlocalγ 0 1 (by norm_num) (by norm_num)
  change BoundedVariationOn (planeProjection ∘ γ) (Set.Icc (0 : ℝ) 1)
  exact hF.comp_boundedVariationOn (Set.mapsTo_image γ _) hBVγ

/-- A shortest repeated-projection subarc is injective before its terminal
endpoint. The later proof must construct the minimum from the tile geometry. -/
theorem projected_arc_injective_of_minimal_collision
    {α : Type*} (f : ℝ → α) {a b : ℝ} (_hab : a < b)
    (hmin : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      s < t → f s = f t → b - a ≤ t - s) :
    Set.InjOn f (Set.Ico a b) := by
  intro s hs t ht hst
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have hbound := hmin s ⟨hs.1, hs.2.le⟩ t ⟨ht.1, ht.2.le⟩ hlt hst
    have : t - s < b - a := by linarith [hs.1, ht.2]
    exact (not_le_of_gt this hbound).elim
  · exact heq
  · have hbound := hmin t ⟨ht.1, ht.2.le⟩ s ⟨hs.1, hs.2.le⟩ hgt hst.symm
    have : s - t < b - a := by linarith [ht.1, hs.2]
    exact (not_le_of_gt this hbound).elim

/-- A shortest return arc in the translation cover becomes a rectifiable
Jordan path in the punctured plane, once rectifiability is established. -/
theorem projectedPlanePath_rectifiableJordan (γ : ℝ → ℝ × ℝ)
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hclosed : cylinderProjection (γ 0) = cylinderProjection (γ 1))
    (hmin : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s < t → cylinderProjection (γ s) = cylinderProjection (γ t) →
      (1 : ℝ) ≤ t - s)
    (hbv : BoundedVariationOn (projectedPlanePath γ) (Set.Icc (0 : ℝ) 1)) :
    Isoperimetric.RectifiableJordan (projectedPlanePath γ) := by
  refine ⟨projectedPlanePath_continuousOn γ hγ, ?_, ?_, hbv⟩
  · exact congrArg cylinderToPlane hclosed
  · intro s hs t ht heq
    have hmin' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        u < v → cylinderProjection (γ u) = cylinderProjection (γ v) →
        (1 : ℝ) - 0 ≤ v - u := by simpa only [sub_zero] using hmin
    exact projected_arc_injective_of_minimal_collision
      (fun u ↦ cylinderProjection (γ u)) (by norm_num) hmin' hs ht
      ((projectedPlanePath_eq_iff γ s t).mp heq)

/-- The geometric contradiction at the heart of the translation argument:
a shortest projected return with rectifiable image cannot move by two or more
integer deck steps. The next layer must construct this path from the tile. -/
theorem projectedPlanePath_integer_displacement_cases (γ : ℝ → ℝ × ℝ)
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hclosed : cylinderProjection (γ 0) = cylinderProjection (γ 1))
    (hmin : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s < t → cylinderProjection (γ s) = cylinderProjection (γ t) →
      (1 : ℝ) ≤ t - s)
    (hbv : BoundedVariationOn (projectedPlanePath γ) (Set.Icc (0 : ℝ) 1))
    (n : ℤ) (hn : (γ 1).1 = (γ 0).1 + n) :
    n = 0 ∨ n = 1 ∨ n = -1 := by
  have hj := projectedPlanePath_rectifiableJordan γ hγ hclosed hmin hbv
  have hθ := projectedPlanePath_angleLift γ hγ
  apply hj.integer_deck_displacement_cases
    (zero_not_mem_projectedPlanePath_trace γ) hθ n
  change 2 * Real.pi * (γ 1).1 - 2 * Real.pi * (γ 0).1 =
    2 * Real.pi * (n : ℝ)
  rw [hn]
  ring

theorem projectedPlanePath_integer_displacement_cases_of_lipschitz_arc
    (γ : ℝ → ℝ × ℝ)
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    {K : NNReal} (hLip : LipschitzOnWith K γ (Set.Icc (0 : ℝ) 1))
    (hclosed : cylinderProjection (γ 0) = cylinderProjection (γ 1))
    (hmin : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s < t → cylinderProjection (γ s) = cylinderProjection (γ t) →
      (1 : ℝ) ≤ t - s)
    (n : ℤ) (hn : (γ 1).1 = (γ 0).1 + n) :
    n = 0 ∨ n = 1 ∨ n = -1 :=
  projectedPlanePath_integer_displacement_cases γ hγ hclosed hmin
    (projectedPlanePath_boundedVariation_of_lipschitz_arc γ hγ hLip) n hn

#print axioms cylinderProjection_eq_iff
#print axioms continuous_cylinderProjection
#print axioms cylinderToPlane_injective
#print axioms cylinderToPlane_ne_zero
#print axioms continuous_cylinderToPlane
#print axioms cylinderToPlane_norm
#print axioms projectedPlanePath_eq_iff
#print axioms projectedPlanePath_angleLift
#print axioms projectedPlanePath_boundedVariation_of_lipschitz
#print axioms projectedPlanePath_boundedVariation_of_lipschitz_arc
#print axioms zero_not_mem_projectedPlanePath_trace
#print axioms projectedPlanePath_continuousOn
#print axioms projectedPlanePath_rectifiableJordan
#print axioms projectedPlanePath_integer_displacement_cases
#print axioms projectedPlanePath_integer_displacement_cases_of_lipschitz_arc
#print axioms cylinderProjection_ne_zero_step
#print axioms projected_arc_injective_of_minimal_collision

end NearPerfectCongruentTiles
