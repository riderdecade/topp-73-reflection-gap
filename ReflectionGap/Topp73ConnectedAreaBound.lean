import Mathlib
import ReflectionGap.Topp73CylinderProjection

/-! Measure-theoretic components of the connected-tile area estimate.
The topological free-translation theorem needed for arbitrary connected open
tiles is a separate dependency and is not assumed here. -/

namespace Topp73Reflections

open MeasureTheory
open NearPerfectCongruentTiles

private def translateSet (S : Set ℝ) (a : ℝ) (n : ℕ) : Set ℝ :=
  (fun x : ℝ => x + (n : ℝ) * a) '' S

private theorem translateSet_eq_preimage (S : Set ℝ) (a : ℝ) (n : ℕ) :
    translateSet S a n =
      (fun x : ℝ => -((n : ℝ) * a) + x) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [translateSet, add_assoc, add_comm, add_left_comm] using hy
  · intro hx
    refine ⟨x - (n : ℝ) * a, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm] using hx
    · simp [sub_eq_add_neg, add_assoc, add_comm]

private theorem translateSet_volume (S : Set ℝ) (a : ℝ) (n : ℕ) :
    volume (translateSet S a n) = volume S := by
  rw [translateSet_eq_preimage]
  exact measure_preimage_add volume (-((n : ℝ) * a)) S

private theorem translateSet_measurable (S : Set ℝ) (hS : MeasurableSet S)
    (a : ℝ) (n : ℕ) : MeasurableSet (translateSet S a n) := by
  rw [translateSet_eq_preimage]
  exact hS.preimage (measurable_const.add measurable_id)

/-- A bounded measurable one-dimensional slice with pairwise disjoint
integer translates by `a>0` has length at most `a`. This is the measure
step of the connected-tile estimate; connectivity is needed separately to
derive pairwise disjointness from only `S ∩ (S+a) = ∅`. -/
theorem slice_length_le_step (S : Set ℝ) (A B a : ℝ)
    (hS : MeasurableSet S) (hAB : A ≤ B) (ha : 0 < a)
    (hbounded : S ⊆ Set.Icc A B)
    (hdisjoint : (Set.univ : Set ℕ).PairwiseDisjoint (translateSet S a)) :
    volume.real S ≤ a := by
  have hfinite : volume S ≠ ⊤ := by
    have h : volume S ≤ volume (Set.Icc A B) := measure_mono hbounded
    rw [Real.volume_Icc] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hpack (N : ℕ) (hN : 0 < N) :
      (N : ℝ) * volume.real S ≤ B + (N : ℝ) * a - A := by
    let pieces : ℕ → Set ℝ := translateSet S a
    have hpieces : ∀ n ∈ Finset.range N, MeasurableSet (pieces n) := by
      intro n _
      exact translateSet_measurable S hS a n
    have hpiecesFinite : ∀ n ∈ Finset.range N, volume (pieces n) ≠ ⊤ := by
      intro n _
      simpa [pieces, translateSet_volume] using hfinite
    have hpackSubset : (⋃ n ∈ Finset.range N, pieces n) ⊆
        Set.Icc A (B + (N : ℝ) * a) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨n, hn, ⟨y, hy, rfl⟩⟩ := hx
      have hy' := hbounded hy
      have hn' : (n : ℝ) ≤ N := by
        exact_mod_cast (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)))
      have hnon : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha.le
      constructor
      · dsimp [pieces, translateSet]
        linarith [hy'.1]
      · dsimp [pieces, translateSet]
        nlinarith [hy'.2]
    have hboundFinite : volume (Set.Icc A (B + (N : ℝ) * a)) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint pieces := by
      intro i hi j hj hij
      exact hdisjoint (Set.mem_univ i) (Set.mem_univ j) hij
    have hsum := (measureReal_biUnion_finset
      (μ := volume) (s := Finset.range N) (f := pieces)
      hd hpieces hpiecesFinite).symm
    have hmeasure := measureReal_mono hpackSubset hboundFinite
    have hinterval : volume.real (Set.Icc A (B + (N : ℝ) * a)) =
        B + (N : ℝ) * a - A := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal]
      nlinarith [hAB, ha.le, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hsum' : (N : ℝ) * volume.real S =
        ∑ n ∈ Finset.range N, volume.real (pieces n) := by
      simp only [pieces, Measure.real, translateSet_volume]
      simp [mul_comm]
    linarith
  by_contra hnot
  have hstrict : a < volume.real S := lt_of_not_ge hnot
  have hdiff : 0 < volume.real S - a := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - A) / (volume.real S - a))
  have hNpos : 0 < N := by
    have hnon : 0 ≤ (B - A) / (volume.real S - a) :=
      div_nonneg (sub_nonneg.mpr hAB) hdiff.le
    exact Nat.pos_of_ne_zero (by intro hz; simp [hz] at hN; linarith)
  have hbig : B - A < (N : ℝ) * (volume.real S - a) :=
    (div_lt_iff₀ hdiff).mp hN
  linarith [hpack N hNpos]

private def horizontalTranslateSet (U : Set (ℝ × ℝ)) (a : ℝ) (n : ℕ) :
    Set (ℝ × ℝ) :=
  (fun x : ℝ × ℝ => x + ((n : ℝ) * a, 0)) '' U

private theorem horizontalTranslateSet_eq_preimage
    (U : Set (ℝ × ℝ)) (a : ℝ) (n : ℕ) :
    horizontalTranslateSet U a n =
      (fun x : ℝ × ℝ => -((n : ℝ) * a, 0) + x) ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [horizontalTranslateSet, Prod.add_def, add_assoc, add_comm,
      add_left_comm] using hy
  · intro hx
    refine ⟨x - ((n : ℝ) * a, 0), ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm] using hx
    · apply Prod.ext <;> simp [Prod.add_def, sub_eq_add_neg, add_assoc,
        add_comm, add_left_comm]

private theorem horizontalTranslateSet_volume
    (U : Set (ℝ × ℝ)) (a : ℝ) (n : ℕ) :
    volume (horizontalTranslateSet U a n) = volume U := by
  rw [horizontalTranslateSet_eq_preimage]
  exact measure_preimage_add volume (-((n : ℝ) * a, 0)) U

private theorem horizontalTranslateSet_measurable
    (U : Set (ℝ × ℝ)) (hU : MeasurableSet U) (a : ℝ) (n : ℕ) :
    MeasurableSet (horizontalTranslateSet U a n) := by
  rw [horizontalTranslateSet_eq_preimage]
  exact hU.preimage (measurable_const.add measurable_id)

/-- Exact planar Lebesgue area bound for a tile whose *all* horizontal
integer translates are disjoint. The missing connected-open free-translation
theorem will supply this premise from disjointness of just `U` and `U+a`. -/
theorem horizontal_area_le_step_mul_height (U : Set (ℝ × ℝ))
    (A B C D a : ℝ) (hU : MeasurableSet U)
    (hAB : A ≤ B) (hCD : C ≤ D) (ha : 0 < a)
    (hbounded : U ⊆ Set.Icc A B ×ˢ Set.Icc C D)
    (hdisjoint : (Set.univ : Set ℕ).PairwiseDisjoint
      (horizontalTranslateSet U a)) :
    volume.real U ≤ a * (D - C) := by
  have hrectVolume (X Y : ℝ) (hXY : X ≤ Y) :
      volume.real (Set.Icc X Y ×ˢ Set.Icc C D) =
        (Y - X) * (D - C) := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hXY),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hCD)]
  have hfinite : volume U ≠ ⊤ := by
    have h : volume U ≤ volume (Set.Icc A B ×ˢ Set.Icc C D) :=
      measure_mono hbounded
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc] at h
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  have hpack (N : ℕ) (hN : 0 < N) :
      (N : ℝ) * volume.real U ≤
        (B + (N : ℝ) * a - A) * (D - C) := by
    let pieces : ℕ → Set (ℝ × ℝ) := horizontalTranslateSet U a
    have hpieces : ∀ n ∈ Finset.range N, MeasurableSet (pieces n) := by
      intro n _
      exact horizontalTranslateSet_measurable U hU a n
    have hpiecesFinite : ∀ n ∈ Finset.range N, volume (pieces n) ≠ ⊤ := by
      intro n _
      simpa [pieces, horizontalTranslateSet_volume] using hfinite
    have hpackSubset : (⋃ n ∈ Finset.range N, pieces n) ⊆
        Set.Icc A (B + (N : ℝ) * a) ×ˢ Set.Icc C D := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨n, hn, ⟨y, hy, rfl⟩⟩ := hx
      have hy' := hbounded hy
      have hn' : (n : ℝ) ≤ N := by
        exact_mod_cast (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)))
      have hnon : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha.le
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp [pieces, horizontalTranslateSet]
        linarith [hy'.1.1]
      · dsimp [pieces, horizontalTranslateSet]
        nlinarith [hy'.1.2]
      · simpa [pieces, horizontalTranslateSet] using hy'.2
    have hboundFinite : volume
        (Set.Icc A (B + (N : ℝ) * a) ×ˢ Set.Icc C D) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint pieces := by
      intro i hi j hj hij
      exact hdisjoint (Set.mem_univ i) (Set.mem_univ j) hij
    have hsum := (measureReal_biUnion_finset
      (μ := volume) (s := Finset.range N) (f := pieces)
      hd hpieces hpiecesFinite).symm
    have hmeasure := measureReal_mono hpackSubset hboundFinite
    have hinterval : volume.real
        (Set.Icc A (B + (N : ℝ) * a) ×ˢ Set.Icc C D) =
          (B + (N : ℝ) * a - A) * (D - C) := by
      apply hrectVolume
      nlinarith [hAB, ha.le, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hsum' : (N : ℝ) * volume.real U =
        ∑ n ∈ Finset.range N, volume.real (pieces n) := by
      simp only [pieces, Measure.real, horizontalTranslateSet_volume]
      simp
    linarith
  by_contra hnot
  have hstrict : a * (D - C) < volume.real U := lt_of_not_ge hnot
  have hdiff : 0 < volume.real U - a * (D - C) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - A) * (D - C) /
    (volume.real U - a * (D - C)))
  have hNpos : 0 < N := by
    have hnon : 0 ≤ (B - A) * (D - C) /
        (volume.real U - a * (D - C)) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hCD))
        hdiff.le
    exact Nat.pos_of_ne_zero (by intro hz; simp [hz] at hN; linarith)
  have hbig : (B - A) * (D - C) <
      (N : ℝ) * (volume.real U - a * (D - C)) :=
    (div_lt_iff₀ hdiff).mp hN
  nlinarith [hpack N hNpos]

/-- From an injective continuous path whose endpoints agree on the cylinder,
choose a nonzero deck collision with the shortest parameter interval. The
gap between the endpoints is bounded below by one because the deck shift is
an integer. This supplies the `hmin` input of the already formalized Jordan
winding theorem, once a Lipschitz simple polygonal arc has been extracted. -/
theorem exists_shortest_nonzero_cylinder_collision
    (γ : ℝ → ℝ × ℝ) (hγ : Continuous γ)
    (hinj : Set.InjOn γ (Set.Icc (0 : ℝ) 1))
    (hclosed : cylinderProjection (γ 0) = cylinderProjection (γ 1))
    (hne : γ 0 ≠ γ 1) :
    ∃ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      s < t ∧ cylinderProjection (γ s) = cylinderProjection (γ t) ∧
      (∀ u ∈ Set.Icc s t, ∀ v ∈ Set.Icc s t,
        u < v → cylinderProjection (γ u) = cylinderProjection (γ v) →
          t - s ≤ v - u) := by
  let C : Set (ℝ × ℝ) := {z |
    z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    z.1 ≤ z.2 ∧ cylinderProjection (γ z.1) = cylinderProjection (γ z.2) ∧
    1 ≤ |(γ z.2).1 - (γ z.1).1|}
  have habs (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u ≠ v)
      (hproj : cylinderProjection (γ u) = cylinderProjection (γ v)) :
      1 ≤ |(γ v).1 - (γ u).1| := by
    have hpoints : γ u ≠ γ v := by
      intro heq
      exact huv (hinj hu hv heq)
    obtain ⟨n, hn0, hn⟩ := cylinderProjection_ne_zero_step hproj hpoints
    have hnabs : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn0
    have hdiff : (γ v).1 - (γ u).1 = -(n : ℝ) := by
      push_cast at hn
      linarith
    rw [hdiff, abs_neg]
    exact hnabs
  have hCclosed : IsClosed C := by
    have hproj1 : Continuous (fun z : ℝ × ℝ => cylinderProjection (γ z.1)) :=
      continuous_cylinderProjection.comp (hγ.comp continuous_fst)
    have hproj2 : Continuous (fun z : ℝ × ℝ => cylinderProjection (γ z.2)) :=
      continuous_cylinderProjection.comp (hγ.comp continuous_snd)
    have hcoord1 : Continuous (fun z : ℝ × ℝ => (γ z.1).1) :=
      continuous_fst.comp (hγ.comp continuous_fst)
    have hcoord2 : Continuous (fun z : ℝ × ℝ => (γ z.2).1) :=
      continuous_fst.comp (hγ.comp continuous_snd)
    have hrect : IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isClosed_Icc.prod isClosed_Icc
    have horder : IsClosed {z : ℝ × ℝ | z.1 ≤ z.2} :=
      isClosed_le continuous_fst continuous_snd
    have hequal : IsClosed {z : ℝ × ℝ |
        cylinderProjection (γ z.1) = cylinderProjection (γ z.2)} :=
      isClosed_eq hproj1 hproj2
    have hgap : IsClosed {z : ℝ × ℝ |
        (1 : ℝ) ≤ |(γ z.2).1 - (γ z.1).1|} := by
      simpa only [Pi.sub_apply] using
        (isClosed_le (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℝ)))
          ((hcoord2.sub hcoord1).abs))
    have h := ((hrect.inter horder).inter hequal).inter hgap
    convert h using 1
    ext z
    simp only [C, Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq]
    tauto
  have hCsubset : C ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hCcompact : IsCompact C :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hCclosed hCsubset
  have hCnonempty : C.Nonempty := by
    refine ⟨(0, 1), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, hclosed,
      habs 0 1 (by norm_num) (by norm_num) (by norm_num) hclosed⟩
  obtain ⟨z, hz, hmin⟩ := hCcompact.exists_isMinOn hCnonempty
    ((continuous_snd.sub continuous_fst).continuousOn)
  refine ⟨z.1, z.2, hz.1, hz.2.1, ?_, hz.2.2.2.1, ?_⟩
  · have hne' : z.1 ≠ z.2 := by
      intro heq
      have hzabs := hz.2.2.2.2
      norm_num [heq] at hzabs
    exact lt_of_le_of_ne hz.2.2.1 hne'
  · intro u hu v hv huv hproj
    have hu0 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hz.1.1 hu.1,
      le_trans hu.2 hz.2.1.2⟩
    have hv0 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hz.1.1 hv.1,
      le_trans hv.2 hz.2.1.2⟩
    have hpair : (u, v) ∈ C :=
      ⟨hu0, hv0, huv.le, hproj,
        habs u v hu0 hv0 (ne_of_lt huv) hproj⟩
    exact hmin hpair

/-- Any injective Lipschitz arc in the plane whose endpoints collide on the
cylinder contains two points separated by exactly one horizontal deck step.
The proof selects the shortest collision and applies the verified Jordan
winding bound to its reparametrized subarc. -/
theorem simple_lipschitz_arc_has_unit_deck_collision
    (γ : ℝ → ℝ × ℝ) (K : NNReal)
    (hLip : LipschitzWith K γ)
    (hinj : Set.InjOn γ (Set.Icc (0 : ℝ) 1))
    (hclosed : cylinderProjection (γ 0) = cylinderProjection (γ 1))
    (hne : γ 0 ≠ γ 1) :
    ∃ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      (γ s).2 = (γ t).2 ∧
        ((γ s).1 = (γ t).1 + 1 ∨ (γ t).1 = (γ s).1 + 1) := by
  obtain ⟨s, t, hs, ht, hst, hproj, hmin⟩ :=
    exists_shortest_nonzero_cylinder_collision γ hLip.continuous hinj hclosed hne
  let δ : ℝ := t - s
  have hδ : 0 < δ := sub_pos.mpr hst
  let φ : ℝ → ℝ := fun u => s + δ * u
  let arc : ℝ → ℝ × ℝ := γ ∘ φ
  have hφLip : LipschitzWith (Real.toNNReal δ) φ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |φ u - φ v| = |δ * (u - v)| := by
        congr 1
        dsimp [φ]
        ring
      _ = δ * |u - v| := by rw [abs_mul, abs_of_pos hδ]
      _ ≤ (Real.toNNReal δ : ℝ) * |u - v| := by rw [Real.coe_toNNReal _ hδ.le]
  have hArcLip : LipschitzOnWith (K * Real.toNNReal δ) arc
      (Set.Icc (0 : ℝ) 1) := by
    exact (hLip.comp hφLip).lipschitzOnWith
  have hArcCont : ContinuousOn arc (Set.Icc (0 : ℝ) 1) :=
    (hLip.continuous.comp hφLip.continuous).continuousOn
  have hφzero : φ 0 = s := by simp [φ]
  have hφone : φ 1 = t := by simp [φ, δ]
  have hArcClosed : cylinderProjection (arc 0) = cylinderProjection (arc 1) := by
    simpa [arc, hφzero, hφone] using hproj
  have hArcMin : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ v ∈ Set.Icc (0 : ℝ) 1, u < v →
      cylinderProjection (arc u) = cylinderProjection (arc v) →
      (1 : ℝ) ≤ v - u := by
    intro u hu v hv huv hproj'
    have hφu : φ u ∈ Set.Icc s t := by
      dsimp [φ, δ]
      constructor <;> nlinarith [hu.1, hu.2, hδ]
    have hφv : φ v ∈ Set.Icc s t := by
      dsimp [φ, δ]
      constructor <;> nlinarith [hv.1, hv.2, hδ]
    have hφlt : φ u < φ v := by
      dsimp [φ]
      nlinarith [hδ, huv]
    have hh := hmin (φ u) hφu (φ v) hφv hφlt hproj'
    have heq : φ v - φ u = δ * (v - u) := by dsimp [φ]; ring
    nlinarith [hh, heq, hδ]
  obtain ⟨hy, n, hn⟩ := (cylinderProjection_eq_iff (γ s) (γ t)).mp hproj
  have hdeck : (arc 1).1 = (arc 0).1 + (-n) := by
    simp only [arc, Function.comp_apply, hφzero, hφone]
    push_cast at hn ⊢
    linarith
  have hcases := projectedPlanePath_integer_displacement_cases_of_lipschitz_arc
    arc hArcCont hArcLip hArcClosed hArcMin (-n) hdeck
  have hn0 : n ≠ 0 := by
    intro hz
    have hsame : γ s = γ t := by
      apply Prod.ext
      · simpa [hz] using hn
      · exact hy
    exact (ne_of_lt hst) (hinj hs ht hsame)
  rcases hcases with hzero | hone | hneg
  · exact False.elim (hn0 (neg_eq_zero.mp hzero))
  · refine ⟨s, t, hs, ht, hy, Or.inr ?_⟩
    have hdeck' : (γ t).1 = (γ s).1 + (-n : ℤ) := by
      have h0 := hdeck
      simp only [arc, Function.comp_apply, hφzero, hφone] at h0
      push_cast
      exact h0
    simpa [hone] using hdeck'
  · refine ⟨s, t, hs, ht, hy, Or.inl ?_⟩
    have : n = 1 := by omega
    simpa [this] using hn

#print axioms slice_length_le_step
#print axioms horizontal_area_le_step_mul_height
#print axioms exists_shortest_nonzero_cylinder_collision
#print axioms simple_lipschitz_arc_has_unit_deck_collision

end Topp73Reflections
