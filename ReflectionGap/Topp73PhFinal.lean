import ReflectionGap.Topp73PhGap

/-! Final statements for TOPP #73, Section 2(10), for the family
`P_h = conv {(-1,0), (1,0), (0,h)}`, `h > √3`.

* Only translations and rotations: uncovered area is bounded below uniformly.
* With reflections allowed, `P_h` is covered exactly by two congruent convex triangles. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles MeasureTheory

/-- Squared Euclidean distance. -/
def sqd (z w : ℝ × ℝ) : ℝ := (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2

/-- Twice the signed area of the triangle `o p q`. -/
def crossP (o p q : ℝ × ℝ) : ℝ := (p.1 - o.1) * (q.2 - o.2) - (p.2 - o.2) * (q.1 - o.1)

/-- A map of the plane preserving Euclidean distance and orientation. -/
def IsDirectIsometry (g : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ z w, sqd (g z) (g w) = sqd z w) ∧ (∀ o p q, crossP (g o) (g p) (g q) = crossP o p q)

theorem piMap_isDirect {q : IsoParams} (hq : q.IsUnit) : IsDirectIsometry (piMap q) := by
  refine ⟨fun z w => piMap_sq_dist q hq z w, fun o p r => ?_⟩
  unfold crossP piMap IsoParams.IsUnit at *
  simp only
  linear_combination ((p.1 - o.1) * (r.2 - o.2) - (p.2 - o.2) * (r.1 - o.1)) * hq

set_option maxHeartbeats 1000000 in
/-- Every orientation-preserving Euclidean isometry of the plane is `piMap q` for a unit `q`. -/
theorem isDirect_eq_piMap {g : ℝ × ℝ → ℝ × ℝ} (hg : IsDirectIsometry g) :
    ∃ q : IsoParams, q.IsUnit ∧ g = piMap q := by
  obtain ⟨hd, hc⟩ := hg
  set t := g (0, 0) with ht
  set e1 := g (1, 0) with he1
  set e2 := g (0, 1) with he2
  have d1 := hd (1, 0) (0, 0)
  have d2 := hd (0, 1) (0, 0)
  have d3 := hd (1, 0) (0, 1)
  have c1 := hc (0, 0) (1, 0) (0, 1)
  simp only [sqd, crossP] at d1 d2 d3 c1
  rw [← he1, ← ht] at d1
  rw [← he2, ← ht] at d2
  rw [← he1, ← he2] at d3
  rw [← he1, ← he2, ← ht] at c1
  set a := e1.1 - t.1 with ha
  set b := e1.2 - t.2 with hb
  set c := e2.1 - t.1 with hcc
  set d := e2.2 - t.2 with hdd
  have hab : a ^ 2 + b ^ 2 = 1 := by nlinarith [d1]
  have hcd : c ^ 2 + d ^ 2 = 1 := by nlinarith [d2]
  have hdot : a * c + b * d = 0 := by nlinarith [d3, hab, hcd]
  have hdet : a * d - b * c = 1 := by nlinarith [c1]
  have hcb : c = -b := by
    have : c * (a ^ 2 + b ^ 2) = -b := by linear_combination a * hdot - b * hdet
    rw [hab] at this; linarith
  have hda : d = a := by
    have : d * (a ^ 2 + b ^ 2) = a := by linear_combination b * hdot + a * hdet
    rw [hab] at this; linarith
  refine ⟨(a, b, t.1, t.2), hab, ?_⟩
  funext z
  have g0 := hd z (0, 0)
  have g1 := hd z (1, 0)
  have g2 := hd z (0, 1)
  simp only [sqd] at g0 g1 g2
  rw [← ht] at g0
  rw [← he1] at g1
  rw [← he2] at g2
  set w1 := (g z).1 - t.1 with hw1
  set w2 := (g z).2 - t.2 with hw2
  have hu : w1 * a + w2 * b = z.1 := by
    have : (g z).1 - e1.1 = w1 - a := by rw [hw1, ha]; ring
    have h2 : (g z).2 - e1.2 = w2 - b := by rw [hw2, hb]; ring
    rw [this, h2] at g1
    nlinarith [g0, g1, hab]
  have hv : w1 * c + w2 * d = z.2 := by
    have : (g z).1 - e2.1 = w1 - c := by rw [hw1, hcc]; ring
    have h2 : (g z).2 - e2.2 = w2 - d := by rw [hw2, hdd]; ring
    rw [this, h2] at g2
    nlinarith [g0, g2, hcd]
  rw [hcb, hda] at hv
  have hv' : w1 * (-b) + w2 * a = z.2 := hv
  have hx : w1 = a * z.1 - b * z.2 := by
    linear_combination a * hu - b * hv' - w1 * hab
  have hy : w2 = b * z.1 + a * z.2 := by
    linear_combination b * hu + a * hv' - w2 * hab
  ext
  · simp only [piMap]; linarith
  · simp only [piMap]; linarith

set_option maxHeartbeats 4000000 in
/-- **TOPP #73, §2(10), proper isometries.**  For every `h > √3` there is `ε_h > 0` such that for
every nonempty connected open `U` and every orientation-preserving Euclidean isometry `g` of
the plane with `U ⊆ P_h`, `gU ⊆ P_h` and `U ∩ gU = ∅`, the uncovered area
`vol P_h − vol (U ∪ gU)` is at least `ε_h`. -/
theorem topp73_reflections_positive_gap {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    ∃ ε > 0, ∀ (g : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)), IsDirectIsometry g → IsOpen U →
      IsConnected U → U ⊆ PH h → g '' U ⊆ PH h → Disjoint U (g '' U) →
      volume.real (U ∪ g '' U) + ε ≤ volume.real (PH h) := by
  obtain ⟨ε, hε, hgap⟩ := ph_uniform_gap hh hh3
  refine ⟨ε, hε, fun g U hg hU hc hUP hgP hdisj => ?_⟩
  obtain ⟨q, hq, rfl⟩ := isDirect_eq_piMap hg
  exact hgap q U hq hU hc hUP hgP hdisj

set_option maxHeartbeats 4000000 in
/-- Version for closed tiles: a tile `K ⊆ P_h` with connected interior and null frontier (as for
polygons), placed by a direct isometry with disjoint interiors, leaves uncovered area at least
`ε_h`. -/
theorem topp73_reflections_positive_gap_tile {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    ∃ ε > 0, ∀ (g : ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)), IsDirectIsometry g →
      IsConnected (interior K) → volume (frontier K) = 0 → K ⊆ PH h → g '' K ⊆ PH h →
      Disjoint (interior K) (interior (g '' K)) →
      volume.real (K ∪ g '' K) + ε ≤ volume.real (PH h) := by
  obtain ⟨ε, hε, hgap⟩ := ph_uniform_gap hh hh3
  refine ⟨ε, hε, fun g K hg hconn hfr hK hgK hdisj => ?_⟩
  obtain ⟨q, hq, rfl⟩ := isDirect_eq_piMap hg
  have hU : IsOpen (interior K) := isOpen_interior
  have hUK : interior K ⊆ PH h := interior_subset.trans hK
  have hgU : piMap q '' interior K ⊆ interior (piMap q '' K) :=
    interior_maximal (Set.image_mono interior_subset) (isOpen_piMap_image q hq hU)
  have hgUP : piMap q '' interior K ⊆ PH h := (Set.image_mono interior_subset).trans hgK
  have hd : Disjoint (interior K) (piMap q '' interior K) :=
    Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp hdisj hx (hgU hx')
  have hmain := hgap q (interior K) hq hU hconn hUK hgUP hd
  -- the tile and its image differ from the open pair by null sets
  have hfin : volume (PH h) < ⊤ := volume_lt_top_of_bounded (bounded_PH hh)
  have hsub : K ∪ piMap q '' K ⊆
      (interior K ∪ piMap q '' interior K) ∪ (frontier K ∪ piMap q '' frontier K) := by
    intro x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · by_cases hi : x ∈ interior K
      · exact Or.inl (Or.inl hi)
      · exact Or.inr (Or.inl ⟨subset_closure hx, hi⟩)
    · by_cases hi : y ∈ interior K
      · exact Or.inl (Or.inr ⟨y, hi, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, ⟨subset_closure hy, hi⟩, rfl⟩)
  have hnull : volume (frontier K ∪ piMap q '' frontier K) = 0 := by
    refine measure_union_null hfr ?_
    rw [volume_piMap_image q hq]; exact hfr
  have hle : volume (K ∪ piMap q '' K) ≤ volume (interior K ∪ piMap q '' interior K) :=
    calc volume (K ∪ piMap q '' K)
        ≤ volume ((interior K ∪ piMap q '' interior K) ∪ (frontier K ∪ piMap q '' frontier K)) :=
          measure_mono hsub
      _ ≤ volume (interior K ∪ piMap q '' interior K) +
          volume (frontier K ∪ piMap q '' frontier K) := measure_union_le _ _
      _ = volume (interior K ∪ piMap q '' interior K) := by rw [hnull, add_zero]
  have hfin2 : volume (interior K ∪ piMap q '' interior K) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.union_subset hUK hgUP)) hfin).ne
  have hreal : volume.real (K ∪ piMap q '' K) ≤ volume.real (interior K ∪ piMap q '' interior K) :=
    ENNReal.toReal_mono hfin2 hle
  linarith

/-- The left and right closed halves of `P_h`, cut along the vertical axis. -/
def halfLeft (h : ℝ) : Set (ℝ × ℝ) := {p | p ∈ PH h ∧ p.1 ≤ 0}
def halfRight (h : ℝ) : Set (ℝ × ℝ) := {p | p ∈ PH h ∧ 0 ≤ p.1}

/-- The reflection across the vertical axis. -/
def refl (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

/-- **TOPP #73, §2(10), with reflections.**  For every `h > 0`, the triangle `P_h` is the union
of two closed convex triangles, exchanged by the reflection across the vertical axis, which is a
distance-preserving map reversing orientation; their intersection lies on the axis, a null set. -/
theorem topp73_reflection_exact_cover {h : ℝ} (hh : 0 < h) :
    halfLeft h ∪ halfRight h = PH h ∧ refl '' halfLeft h = halfRight h ∧
      Convex ℝ (halfLeft h) ∧ Convex ℝ (halfRight h) ∧
      (∀ z w, sqd (refl z) (refl w) = sqd z w) ∧
      (∀ o p q, crossP (refl o) (refl p) (refl q) = -crossP o p q) ∧
      volume (halfLeft h ∩ halfRight h) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
    · intro hp
      rcases le_total p.1 0 with h0 | h0
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr ⟨hp, h0⟩
  · ext p
    constructor
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      refine ⟨⟨hz.1, ?_⟩, by simp [refl]; linarith⟩
      simpa [refl, abs_neg] using hz.2
    · rintro ⟨hp, hp1⟩
      refine ⟨refl p, ⟨⟨hp.1, ?_⟩, by simp [refl]; linarith⟩, ?_⟩
      · simpa [refl, abs_neg] using hp.2
      · ext <;> simp [refl]
  · have hc := convex_PH hh.le
    have hhalf : Convex ℝ {p : ℝ × ℝ | p.1 ≤ 0} :=
      convex_halfSpace_le (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    exact hc.inter hhalf
  · have hc := convex_PH hh.le
    have hhalf : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1} :=
      convex_halfSpace_ge (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    exact hc.inter hhalf
  · intro z w; simp only [sqd, refl]; ring
  · intro o p q; simp only [crossP, refl]; ring
  · have hsub : halfLeft h ∩ halfRight h ⊆ (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Set (ℝ × ℝ)) := by
      rintro p ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply]
      linarith
    refine measure_mono_null hsub ?_
    apply Measure.addHaar_submodule
    rw [Ne, LinearMap.ker_eq_top]
    intro h0
    have : (LinearMap.fst ℝ ℝ ℝ) (1, 0) = (0 : ℝ × ℝ →ₗ[ℝ] ℝ) (1, 0) := by rw [h0]
    simp at this

#print axioms topp73_reflections_positive_gap
#print axioms topp73_reflections_positive_gap_tile
#print axioms topp73_reflection_exact_cover

end Topp73Reflections
