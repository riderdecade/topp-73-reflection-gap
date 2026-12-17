import ReflectionGap.Topp73PhRotationBasics

/-! Vertex arrows for a rotation that covers `P_h` together with its inverse. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles

/-- The three vertices of `P_h`. -/
def IsV (h : ℝ) (v : ℝ × ℝ) : Prop := v = (-1, 0) ∨ v = (1, 0) ∨ v = (0, h)

/-- Two-sided coverage of `P_h` by a placement and its inverse. -/
def Cov (h : ℝ) (q : IsoParams) : Prop :=
  ∀ z ∈ PH h, piMap q z ∈ PH h ∨ piMap (invP q) z ∈ PH h

theorem Cov.invP {h : ℝ} {q : IsoParams} (hq : q.IsUnit) (hcov : Cov h q) : Cov h (invP q) := by
  intro z hz
  rcases hcov z hz with h1 | h1
  · exact Or.inr (by rw [invP_invP hq]; exact h1)
  · exact Or.inl h1

theorem isV_mem {h : ℝ} (hh : 0 < h) {v : ℝ × ℝ} (hv : IsV h v) : v ∈ PH h := by
  rcases hv with rfl | rfl | rfl <;> simp [mem_PH, hh.le]

theorem dd_eq_zero {c z : ℝ × ℝ} (h : dd c z ≤ 0) : z = c := by
  unfold dd at h
  have h1 : z.1 - c.1 = 0 := by nlinarith [sq_nonneg (z.1 - c.1), sq_nonneg (z.2 - c.2)]
  have h2 : z.2 - c.2 = 0 := by nlinarith [sq_nonneg (z.1 - c.1), sq_nonneg (z.2 - c.2)]
  ext <;> linarith

/-- A vertex farthest from the center of a covering rotation has an arrow
to a different vertex of equal distance, given by the rotation or its inverse. -/
theorem arrow_from_max {h : ℝ} (hh : 0 < h) {q : IsoParams} (hq : q.IsUnit) (ha : q.1 ≠ 1)
    {c : ℝ × ℝ}
    (hc : ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2))))
    (hcov : Cov h q) {u : ℝ × ℝ} (hu : IsV h u)
    (hmax : dd c (-1, 0) ≤ dd c u ∧ dd c (1, 0) ≤ dd c u ∧ dd c (0, h) ≤ dd c u) :
    ∃ q' : IsoParams, (q' = q ∨ q' = invP q) ∧ ∃ v, IsV h v ∧ v ≠ u ∧
      piMap q' u = v ∧ dd c v = dd c u := by
  have huP := isV_mem hh hu
  have hnotc : u ≠ c := by
    intro huc
    have h0 : dd c u = 0 := by rw [huc]; simp [dd]
    have hL := dd_eq_zero (show dd c (-1, 0) ≤ 0 by linarith [hmax.1])
    have hR := dd_eq_zero (show dd c (1, 0) ≤ 0 by linarith [hmax.2.1])
    have : ((-1 : ℝ), (0 : ℝ)) = (1, 0) := hL.trans hR.symm
    have := congrArg Prod.fst this
    norm_num at this
  have hcase := hcov u huP
  rcases hcase with h1 | h1
  · -- the placement itself
    have hdd : dd c (piMap q u) = dd c u := dd_piMap hq hc u
    have hv := farthest_point_is_vertex hh c h1 (by rw [hdd]; exact hmax.1)
      (by rw [hdd]; exact hmax.2.1) (by rw [hdd]; exact hmax.2.2)
    refine ⟨q, Or.inl rfl, piMap q u, hv, ?_, rfl, hdd⟩
    intro heq
    exact hnotc (piMap_fixed_eq_center hq ha hc heq)
  · -- the inverse placement
    have hdd : dd c (piMap (invP q) u) = dd c u := by
      rw [← piInv_eq_piMap_invP]; exact dd_piInv hq hc u
    have hv := farthest_point_is_vertex hh c h1 (by rw [hdd]; exact hmax.1)
      (by rw [hdd]; exact hmax.2.1) (by rw [hdd]; exact hmax.2.2)
    refine ⟨invP q, Or.inr rfl, piMap (invP q) u, hv, ?_, rfl, hdd⟩
    intro heq
    rw [← piInv_eq_piMap_invP] at heq
    have : piMap q u = u := by
      have := congrArg (piMap q) heq
      rw [piMap_piInv q hq] at this
      exact this.symm
    exact hnotc (piMap_fixed_eq_center hq ha hc this)

#print axioms isV_mem
#print axioms arrow_from_max

/-- Some vertex is at least as far from `c` as every vertex. -/
theorem exists_max_vertex (h : ℝ) (c : ℝ × ℝ) :
    ∃ u, IsV h u ∧ dd c (-1, 0) ≤ dd c u ∧ dd c (1, 0) ≤ dd c u ∧ dd c (0, h) ≤ dd c u := by
  set dL := dd c (-1, 0)
  set dR := dd c (1, 0)
  set dA := dd c (0, h)
  rcases le_total dR dL with h1 | h1
  · rcases le_total dA dL with h2 | h2
    · exact ⟨(-1, 0), Or.inl rfl, le_rfl, h1, h2⟩
    · exact ⟨(0, h), Or.inr (Or.inr rfl), h2, h1.trans h2, le_rfl⟩
  · rcases le_total dA dR with h2 | h2
    · exact ⟨(1, 0), Or.inr (Or.inl rfl), h1, le_rfl, h2⟩
    · exact ⟨(0, h), Or.inr (Or.inr rfl), h1.trans h2, h2, le_rfl⟩

/-- There is an arrow starting at a base vertex that is farthest from the center. -/
theorem exists_base_arrow {h : ℝ} (hh : 0 < h) {q : IsoParams} (hq : q.IsUnit) (ha : q.1 ≠ 1)
    {c : ℝ × ℝ}
    (hc : ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2))))
    (hcov : Cov h q) :
    ∃ q' : IsoParams, (q' = q ∨ q' = invP q) ∧ ∃ u v, (u = (-1, 0) ∨ u = (1, 0)) ∧
      IsV h v ∧ v ≠ u ∧ piMap q' u = v ∧
      (dd c (-1, 0) ≤ dd c u ∧ dd c (1, 0) ≤ dd c u ∧ dd c (0, h) ≤ dd c u) ∧
      dd c v = dd c u := by
  obtain ⟨u0, hu0, hmax0⟩ := exists_max_vertex h c
  obtain ⟨q0, hq0, v0, hv0, hne0, hmap0, hdd0⟩ := arrow_from_max hh hq ha hc hcov hu0 hmax0
  rcases hu0 with rfl | rfl | rfl
  · exact ⟨q0, hq0, _, v0, Or.inl rfl, hv0, hne0, hmap0, hmax0, hdd0⟩
  · exact ⟨q0, hq0, _, v0, Or.inr rfl, hv0, hne0, hmap0, hmax0, hdd0⟩
  · -- the farthest vertex is the apex; its neighbor is a base vertex that is also farthest
    have hbase : v0 = (-1, 0) ∨ v0 = (1, 0) := by
      rcases hv0 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h1 hne0
    have hmax1 : dd c (-1, 0) ≤ dd c v0 ∧ dd c (1, 0) ≤ dd c v0 ∧ dd c (0, h) ≤ dd c v0 := by
      rw [hdd0]; exact hmax0
    obtain ⟨q1, hq1, v1, hv1, hne1, hmap1, hdd1⟩ := arrow_from_max hh hq ha hc hcov hv0 hmax1
    exact ⟨q1, hq1, v0, v1, hbase, hv1, hne1, hmap1, hmax1, hdd1⟩

#print axioms exists_max_vertex
#print axioms exists_base_arrow

end Topp73Reflections
