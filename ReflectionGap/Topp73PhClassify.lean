import ReflectionGap.Topp73PhWedges

/-! Classification of orientation-preserving placements that cover `P_h`
together with their inverse, for `h² > 3`. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles

/-- A placement swapping two vertices is the half-turn about their midpoint. -/
theorem involution_params {q : IsoParams} (hq : q.IsUnit) {u v : ℝ × ℝ} (huv : u ≠ v)
    (h1 : piMap q u = v) (h2 : piMap q v = u) :
    q = (-1, 0, u.1 + v.1, u.2 + v.2) := by
  obtain ⟨a, b, p, r', rfl⟩ : ∃ a b p r', q = (a, b, p, r') := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
  simp only [IsoParams.IsUnit] at hq
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  have e3 := congrArg Prod.fst h2
  have e4 := congrArg Prod.snd h2
  simp only [piMap] at e1 e2 e3 e4
  have hd : u.1 - v.1 ≠ 0 ∨ u.2 - v.2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact huv (Prod.ext (sub_eq_zero.mp hcon.1) (sub_eq_zero.mp hcon.2))
  have f1 : (a + 1) * (u.1 - v.1) = b * (u.2 - v.2) := by linarith
  have f2 : (a + 1) * (u.2 - v.2) = -(b * (u.1 - v.1)) := by linarith
  have hsum : ((a + 1) ^ 2 + b ^ 2) = 0 := by
    rcases hd with hd | hd
    · have : ((a + 1) ^ 2 + b ^ 2) * (u.1 - v.1) = 0 := by
        linear_combination (a + 1) * f1 + b * f2
      exact (mul_eq_zero.mp this).resolve_right hd
    · have : ((a + 1) ^ 2 + b ^ 2) * (u.2 - v.2) = 0 := by
        linear_combination (a + 1) * f2 - b * f1
      exact (mul_eq_zero.mp this).resolve_right hd
  have ha : a = -1 := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  subst ha hb
  ext
  · rfl
  · rfl
  · simp only; linarith
  · simp only; linarith

theorem mk_not_mem_PH_below {h : ℝ} {x y : ℝ} (hy : y < 0) : (x, y) ∉ PH h :=
  fun hmem => absurd hmem.1 (not_le.mpr hy)

theorem mk_not_mem_PH_wide {h : ℝ} (hh : 0 < h) {x y : ℝ} (hx : 1 < |x|) (hy : 0 ≤ y) :
    (x, y) ∉ PH h := by
  rintro ⟨-, hb⟩
  nlinarith [mul_pos hh (sub_pos.mpr hx)]

/-- A swap of two vertices, one a base vertex, contradicts coverage. -/
theorem involution_contra {h : ℝ} (hh : 0 < h) {q : IsoParams} (hq : q.IsUnit)
    (hcov : Cov h q) {u v : ℝ × ℝ} (hu : u = (-1, 0) ∨ u = (1, 0)) (hv : IsV h v)
    (hne : v ≠ u) (h1 : piMap q u = v) (h2 : piMap q v = u) : False := by
  have hq' := involution_params hq (Ne.symm hne) h1 h2
  have hinv : invP q = q := by
    rw [hq']; simp [invP]
  have hmapw : ∀ w : ℝ × ℝ, piMap q w = (u.1 + v.1 - w.1, u.2 + v.2 - w.2) := by
    intro w; rw [hq']; ext <;> simp [piMap] <;> ring
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact hne rfl
  · -- u = left, v = right, w = apex
    rcases hcov (0, h) (by simp [mem_PH, hh.le]) with hg | hg
    · rw [hmapw] at hg
      exact mk_not_mem_PH_below (by simp; linarith) hg
    · rw [hinv, hmapw] at hg
      exact mk_not_mem_PH_below (by simp; linarith) hg
  · -- u = left, v = apex, w = right
    rcases hcov (1, 0) (by simp [mem_PH, hh.le]) with hg | hg
    · rw [hmapw] at hg
      exact mk_not_mem_PH_wide hh (by norm_num) (by simp; linarith) hg
    · rw [hinv, hmapw] at hg
      exact mk_not_mem_PH_wide hh (by norm_num) (by simp; linarith) hg
  · -- u = right, v = left, w = apex
    rcases hcov (0, h) (by simp [mem_PH, hh.le]) with hg | hg
    · rw [hmapw] at hg
      exact mk_not_mem_PH_below (by simp; linarith) hg
    · rw [hinv, hmapw] at hg
      exact mk_not_mem_PH_below (by simp; linarith) hg
  · exact hne rfl
  · -- u = right, v = apex, w = left
    rcases hcov (-1, 0) (by simp [mem_PH, hh.le]) with hg | hg
    · rw [hmapw] at hg
      exact mk_not_mem_PH_wide hh (by norm_num) (by simp; linarith) hg
    · rw [hinv, hmapw] at hg
      exact mk_not_mem_PH_wide hh (by norm_num) (by simp; linarith) hg

/-- A path `w → u → v` of vertex images forces equal distances `|wu| = |uv|`,
which is impossible at a base vertex. -/
theorem third_vertex_contra {h : ℝ} (hh3 : 3 < h ^ 2) {q : IsoParams} (hq : q.IsUnit)
    {u v w : ℝ × ℝ} (hu : u = (-1, 0) ∨ u = (1, 0)) (hv : IsV h v) (hw : IsV h w)
    (hvu : v ≠ u) (hwu : w ≠ u) (hwv : w ≠ v)
    (h1 : piMap q u = v) (h2 : piMap q w = u) : False := by
  have hd := piMap_sq_dist q hq w u
  rw [h1, h2] at hd
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> simp at hvu hwu hwv hd <;> nlinarith

theorem dd_back {q : IsoParams} (hq : q.IsUnit) {c : ℝ × ℝ}
    (hc : ∀ z : ℝ × ℝ, piMap q z =
      (c.1 + (q.1 * (z.1 - c.1) - q.2.1 * (z.2 - c.2)),
       c.2 + (q.2.1 * (z.1 - c.1) + q.1 * (z.2 - c.2)))) {q' : IsoParams}
    (hq' : q' = q ∨ q' = invP q) (z : ℝ × ℝ) :
    dd c (piMap (invP q') z) = dd c z := by
  rcases hq' with rfl | rfl
  · rw [← piInv_eq_piMap_invP]; exact dd_piInv hq hc z
  · rw [invP_invP hq]; exact dd_piMap hq hc z

/-- No genuine rotation covers `P_h` together with its inverse, for `h² > 3`. -/
theorem classify_rotation {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) {q : IsoParams}
    (hq : q.IsUnit) (ha : q.1 ≠ 1) (hcov : Cov h q) : False := by
  obtain ⟨c, hc⟩ := exists_center hq ha
  obtain ⟨q', hq', u, v, hbase, hv, hvne, hmap, hmax, hdd⟩ := exists_base_arrow hh hq ha hc hcov
  have hq'unit : q'.IsUnit := by
    rcases hq' with rfl | rfl
    · exact hq
    · exact invP_unit hq
  have hcov' : Cov h q' := by
    rcases hq' with rfl | rfl
    · exact hcov
    · exact Cov.invP hq hcov
  have huV : IsV h u := by
    rcases hbase with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  by_cases hψ : piMap (invP q') u ∈ PH h
  · -- the other direction also sends `u` to a farthest vertex
    have hdd' : dd c (piMap (invP q') u) = dd c u := dd_back hq hc hq' u
    have hwV := farthest_point_is_vertex hh c hψ (by rw [hdd']; exact hmax.1)
      (by rw [hdd']; exact hmax.2.1) (by rw [hdd']; exact hmax.2.2)
    have hback : piMap q' (piMap (invP q') u) = u := by
      rw [← piInv_eq_piMap_invP]; exact piMap_piInv q' hq'unit u
    have hwu : piMap (invP q') u ≠ u := by
      intro heq
      rw [heq] at hback
      exact hvne (hmap.symm.trans hback)
    by_cases hwv : piMap (invP q') u = v
    · rw [hwv] at hback
      exact involution_contra hh hq'unit hcov' hbase hv hvne hmap hback
    · exact third_vertex_contra hh3 hq'unit hbase hv hwV hvne hwu hwv hmap hback
  · -- local inclusion at `u`
    have hloc := local_inclusion hcov' hψ
    rcases hbase with rfl | rfl
    · rcases hv with rfl | rfl | rfl
      · exact hvne rfl
      · exact wedge_left_to_right hh hh3 hq'unit hcov' hmap hloc
      · exact wedge_left_to_apex hh hh3 hq'unit hmap hloc
    · rcases hv with rfl | rfl | rfl
      · exact wedge_right_to_left hh hh3 hq'unit hcov' hmap hloc
      · exact hvne rfl
      · exact wedge_right_to_apex hh hh3 hq'unit hmap hloc

#print axioms dd_back
#print axioms classify_rotation

end Topp73Reflections
