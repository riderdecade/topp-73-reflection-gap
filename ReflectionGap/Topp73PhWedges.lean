import ReflectionGap.Topp73PhArrows
import ReflectionGap.Topp73PhAlgebra

/-! Local wedge arguments for a base vertex mapped onto another vertex. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles

/-- If the inverse placement sends `u` outside `P_h`, coverage forces the placement itself
to keep a neighborhood of `u` in `P_h` inside `P_h`. -/
theorem local_inclusion {h : ℝ} {q : IsoParams} (hcov : Cov h q) {u : ℝ × ℝ}
    (hψ : piMap (invP q) u ∉ PH h) :
    ∃ r > 0, ∀ z ∈ PH h, dist z u < r → piMap q z ∈ PH h := by
  have hopen : IsOpen {z : ℝ × ℝ | piMap (invP q) z ∉ PH h} :=
    (isClosed_PH h).isOpen_compl.preimage (continuous_piMap _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen u hψ
  refine ⟨r, hr, fun z hz hd => ?_⟩
  rcases hcov z hz with h1 | h1
  · exact h1
  · exact absurd h1 (hball (Metric.mem_ball.mpr hd))

theorem exists_eps {r : ℝ} (hr : 0 < r) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < r :=
  ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
    lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

theorem sqrt_one_add_sq_gt_two {h : ℝ} (hh3 : 3 < h ^ 2) :
    2 < √(1 + h ^ 2) ∧ √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := by
  have hpos : 0 ≤ 1 + h ^ 2 := by positivity
  have hs := Real.sq_sqrt hpos
  refine ⟨?_, hs⟩
  by_contra hcon
  push_neg at hcon
  nlinarith [Real.sqrt_nonneg (1 + h ^ 2)]

theorem dist_pair_le (x y x0 y0 ε : ℝ) (h1 : |x - x0| ≤ ε) (h2 : |y - y0| ≤ ε) :
    dist ((x, y) : ℝ × ℝ) (x0, y0) ≤ ε := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le h1 h2

/-- A base-left vertex cannot be carried to the apex with a local inclusion. -/
theorem wedge_left_to_apex {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) {q : IsoParams}
    (hq : q.IsUnit) (hmap : piMap q (-1, 0) = (0, h))
    (hloc : ∃ r > 0, ∀ z ∈ PH h, dist z (-1, 0) < r → piMap q z ∈ PH h) : False := by
  obtain ⟨a, b, p, r', rfl⟩ : ∃ a b p r', q = (a, b, p, r') := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
  obtain ⟨hs2, hs⟩ := sqrt_one_add_sq_gt_two hh3
  set s := √(1 + h ^ 2) with hsdef
  have hs0 : 0 < s := by linarith
  simp only [IsoParams.IsUnit] at hq
  have hm1 := congrArg Prod.fst hmap
  have hm2 := congrArg Prod.snd hmap
  simp only [piMap] at hm1 hm2
  have hp : p = a := by linarith
  have hr : r' = h + b := by linarith
  obtain ⟨ρ, hρ, hall⟩ := hloc
  obtain ⟨ε, hε0, hε1, hερ⟩ := exists_eps hρ
  -- first test point
  have hz1 : ((-1 + ε, 0) : ℝ × ℝ) ∈ PH h := by
    refine ⟨le_rfl, ?_⟩
    simp only [abs_zero]
    have : |(-1 + ε : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hd1 : dist ((-1 + ε, 0) : ℝ × ℝ) (-1, 0) < ρ :=
    lt_of_le_of_lt (dist_pair_le _ _ _ _ ε (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by simp; linarith)) hερ
  have hmem1 := hall _ hz1 hd1
  have e1 : piMap (a, b, p, r') (-1 + ε, 0) = (a * ε, h + b * ε) := by
    ext <;> simp [piMap, hp, hr] <;> ring
  rw [e1] at hmem1
  have hc1 : h * |a| + b ≤ 0 := by
    have := hmem1.2
    simp only at this
    rw [abs_mul, abs_of_pos hε0] at this
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hε0 hcon]
  -- second test point
  have hz2 : ((-1 + ε / s, ε * h / s) : ℝ × ℝ) ∈ PH h := by
    refine ⟨by positivity, ?_⟩
    simp only
    have hx : -1 + ε / s ≤ 0 := by
      have : ε / s ≤ 1 := by rw [div_le_one hs0]; linarith
      linarith
    have hx' : |(-1 + ε / s : ℝ)| = 1 - ε / s := by
      rw [abs_of_nonpos hx]; ring
    rw [hx']
    have : h * (1 - ε / s) + ε * h / s = h := by field_simp; ring
    linarith
  have hd2 : dist ((-1 + ε / s, ε * h / s) : ℝ × ℝ) (-1, 0) < ρ := by
    refine lt_of_le_of_lt (dist_pair_le _ _ _ _ ε ?_ ?_) hερ
    · have : 0 ≤ ε / s := by positivity
      rw [show -1 + ε / s - -1 = ε / s by ring, abs_of_nonneg this]
      rw [div_le_iff₀ hs0]; nlinarith
    · have : 0 ≤ ε * h / s := by positivity
      rw [sub_zero, abs_of_nonneg this, div_le_iff₀ hs0]
      have : h ≤ s := by nlinarith
      nlinarith
  have hmem2 := hall _ hz2 hd2
  have e2 : piMap (a, b, p, r') (-1 + ε / s, ε * h / s)
      = (ε * (a - b * h) / s, h + ε * (b + a * h) / s) := by
    ext <;> simp [piMap, hp, hr] <;> ring
  rw [e2] at hmem2
  have hc2 : h * |a - b * h| + (b + a * h) ≤ 0 := by
    have := hmem2.2
    simp only at this
    have habs : |ε * (a - b * h) / s| = ε * |a - b * h| / s := by
      rw [abs_div, abs_mul, abs_of_pos hε0, abs_of_pos hs0]
    rw [habs] at this
    by_contra hcon
    push_neg at hcon
    have h3 : 0 < ε / s * (h * |a - b * h| + (b + a * h)) := mul_pos (by positivity) hcon
    have h4 : h * (ε * |a - b * h| / s) + (h + ε * (b + a * h) / s) =
        h + ε / s * (h * |a - b * h| + (b + a * h)) := by field_simp; ring
    linarith
  exact apex_wedge_contradiction hh hs2 hs hq hc1 hc2

/-- A base-right vertex cannot be carried to the apex with a local inclusion. -/
theorem wedge_right_to_apex {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) {q : IsoParams}
    (hq : q.IsUnit) (hmap : piMap q (1, 0) = (0, h))
    (hloc : ∃ r > 0, ∀ z ∈ PH h, dist z (1, 0) < r → piMap q z ∈ PH h) : False := by
  obtain ⟨a, b, p, r', rfl⟩ : ∃ a b p r', q = (a, b, p, r') := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
  obtain ⟨hs2, hs⟩ := sqrt_one_add_sq_gt_two hh3
  set s := √(1 + h ^ 2) with hsdef
  have hs0 : 0 < s := by linarith
  simp only [IsoParams.IsUnit] at hq
  have hm1 := congrArg Prod.fst hmap
  have hm2 := congrArg Prod.snd hmap
  simp only [piMap] at hm1 hm2
  have hp : p = -a := by linarith
  have hr : r' = h - b := by linarith
  obtain ⟨ρ, hρ, hall⟩ := hloc
  obtain ⟨ε, hε0, hε1, hερ⟩ := exists_eps hρ
  have hz1 : ((1 - ε, 0) : ℝ × ℝ) ∈ PH h := by
    refine ⟨le_rfl, ?_⟩
    simp only [abs_zero]
    have : |(1 - ε : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hd1 : dist ((1 - ε, 0) : ℝ × ℝ) (1, 0) < ρ :=
    lt_of_le_of_lt (dist_pair_le _ _ _ _ ε (by rw [show 1 - ε - 1 = -ε by ring, abs_neg,
      abs_of_nonneg (by linarith)]) (by simp; linarith)) hερ
  have hmem1 := hall _ hz1 hd1
  have e1 : piMap (a, b, p, r') (1 - ε, 0) = (-(a * ε), h - b * ε) := by
    ext <;> simp [piMap, hp, hr] <;> ring
  rw [e1] at hmem1
  have hc1 : h * |a| + (-b) ≤ 0 := by
    have := hmem1.2
    simp only [abs_neg] at this
    rw [abs_mul, abs_of_pos hε0] at this
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hε0 hcon]
  have hz2 : ((1 - ε / s, ε * h / s) : ℝ × ℝ) ∈ PH h := by
    refine ⟨by positivity, ?_⟩
    simp only
    have hx : 0 ≤ 1 - ε / s := by
      have : ε / s ≤ 1 := by rw [div_le_one hs0]; linarith
      linarith
    rw [abs_of_nonneg hx]
    have : h * (1 - ε / s) + ε * h / s = h := by field_simp; ring
    linarith
  have hd2 : dist ((1 - ε / s, ε * h / s) : ℝ × ℝ) (1, 0) < ρ := by
    refine lt_of_le_of_lt (dist_pair_le _ _ _ _ ε ?_ ?_) hερ
    · have : 0 ≤ ε / s := by positivity
      rw [show 1 - ε / s - 1 = -(ε / s) by ring, abs_neg, abs_of_nonneg this]
      rw [div_le_iff₀ hs0]; nlinarith
    · have : 0 ≤ ε * h / s := by positivity
      rw [sub_zero, abs_of_nonneg this, div_le_iff₀ hs0]
      have : h ≤ s := by nlinarith
      nlinarith
  have hmem2 := hall _ hz2 hd2
  have e2 : piMap (a, b, p, r') (1 - ε / s, ε * h / s)
      = (-(ε * (a + b * h) / s), h + ε * (a * h - b) / s) := by
    ext <;> simp [piMap, hp, hr] <;> ring
  rw [e2] at hmem2
  have hc2 : h * |a - (-b) * h| + ((-b) + a * h) ≤ 0 := by
    have := hmem2.2
    simp only [abs_neg] at this
    have habs : |ε * (a + b * h) / s| = ε * |a + b * h| / s := by
      rw [abs_div, abs_mul, abs_of_pos hε0, abs_of_pos hs0]
    rw [habs] at this
    have e3 : a - (-b) * h = a + b * h := by ring
    rw [e3]
    by_contra hcon
    push_neg at hcon
    have h3 : 0 < ε / s * (h * |a + b * h| + ((-b) + a * h)) := mul_pos (by positivity) hcon
    have h4 : h * (ε * |a + b * h| / s) + (h + ε * (a * h - b) / s) =
        h + ε / s * (h * |a + b * h| + ((-b) + a * h)) := by field_simp; ring
    linarith
  exact apex_wedge_contradiction hh hs2 hs (by nlinarith [hq]) hc1 hc2

/-- Left base vertex mapped to the right base vertex, with a local inclusion, contradicts coverage
at the apex. -/
theorem wedge_left_to_right {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) {q : IsoParams}
    (hq : q.IsUnit) (hcov : Cov h q) (hmap : piMap q (-1, 0) = (1, 0))
    (hloc : ∃ r > 0, ∀ z ∈ PH h, dist z (-1, 0) < r → piMap q z ∈ PH h) : False := by
  obtain ⟨a, b, p, r', rfl⟩ : ∃ a b p r', q = (a, b, p, r') := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
  obtain ⟨hs2, hs⟩ := sqrt_one_add_sq_gt_two hh3
  set s := √(1 + h ^ 2) with hsdef
  have hs0 : 0 < s := by linarith
  have hq' := hq
  simp only [IsoParams.IsUnit] at hq'
  have hm1 := congrArg Prod.fst hmap
  have hm2 := congrArg Prod.snd hmap
  simp only [piMap] at hm1 hm2
  have hp : p = 1 + a := by linarith
  have hr : r' = b := by linarith
  obtain ⟨ρ, hρ, hall⟩ := hloc
  obtain ⟨ε, hε0, hε1, hερ⟩ := exists_eps hρ
  have hz1 : ((-1 + ε, 0) : ℝ × ℝ) ∈ PH h := by
    refine ⟨le_rfl, ?_⟩
    simp only [abs_zero]
    have : |(-1 + ε : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hd1 : dist ((-1 + ε, 0) : ℝ × ℝ) (-1, 0) < ρ :=
    lt_of_le_of_lt (dist_pair_le _ _ _ _ ε (by rw [show -1 + ε - -1 = ε by ring,
      abs_of_nonneg (by linarith)]) (by simp; linarith)) hερ
  have hmem1 := hall _ hz1 hd1
  have e1 : piMap (a, b, p, r') (-1 + ε, 0) = (1 + a * ε, b * ε) := by
    ext <;> simp [piMap, hp, hr] <;> ring
  rw [e1] at hmem1
  have hb0 : 0 ≤ b := by
    have := hmem1.1
    simp only at this
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hε0 (neg_pos.mpr hcon)]
  have ha1 : |a| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg b]
  have hpos : 0 ≤ 1 + a * ε := by
    have := (abs_le.mp ha1).1
    nlinarith
  have hloc2 : h * a + b ≤ 0 := by
    have := hmem1.2
    simp only at this
    rw [abs_of_nonneg hpos] at this
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hε0 hcon]
  rcases hcov (0, h) (by simp [mem_PH, hh.le]) with hg | hg
  · have e : piMap (a, b, p, r') (0, h) = (1 + a - b * h, b + a * h) := by
      ext <;> simp [piMap, hp, hr] <;> ring
    rw [e] at hg
    exact base_pair_gA_not_mem hh hs2 hs hq' hb0 hloc2 hg
  · have e : piMap (invP (a, b, p, r')) (0, h) = (b * h - a - 1, b + a * h) := by
      simp only [invP, piMap, hp, hr]
      ext
      · simp only; linear_combination (-1 : ℝ) * hq'
      · simp only; ring
    rw [e] at hg
    exact base_pair_hA_not_mem hh hs2 hs hq' hb0 hloc2 hg

/-- Right base vertex mapped to the left base vertex, with a local inclusion, contradicts
coverage at the apex. -/
theorem wedge_right_to_left {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) {q : IsoParams}
    (hq : q.IsUnit) (hcov : Cov h q) (hmap : piMap q (1, 0) = (-1, 0))
    (hloc : ∃ r > 0, ∀ z ∈ PH h, dist z (1, 0) < r → piMap q z ∈ PH h) : False := by
  obtain ⟨a, b, p, r', rfl⟩ : ∃ a b p r', q = (a, b, p, r') := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
  obtain ⟨hs2, hs⟩ := sqrt_one_add_sq_gt_two hh3
  set s := √(1 + h ^ 2) with hsdef
  have hs0 : 0 < s := by linarith
  have hq' := hq
  simp only [IsoParams.IsUnit] at hq'
  have hm1 := congrArg Prod.fst hmap
  have hm2 := congrArg Prod.snd hmap
  simp only [piMap] at hm1 hm2
  have hp : p = -1 - a := by linarith
  have hr : r' = -b := by linarith
  obtain ⟨ρ, hρ, hall⟩ := hloc
  obtain ⟨ε, hε0, hε1, hερ⟩ := exists_eps hρ
  have hz1 : ((1 - ε, 0) : ℝ × ℝ) ∈ PH h := by
    refine ⟨le_rfl, ?_⟩
    simp only [abs_zero]
    have : |(1 - ε : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hd1 : dist ((1 - ε, 0) : ℝ × ℝ) (1, 0) < ρ :=
    lt_of_le_of_lt (dist_pair_le _ _ _ _ ε (by rw [show 1 - ε - 1 = -ε by ring, abs_neg,
      abs_of_nonneg (by linarith)]) (by simp; linarith)) hερ
  have hmem1 := hall _ hz1 hd1
  have e1 : piMap (a, b, p, r') (1 - ε, 0) = (-1 - a * ε, -(b * ε)) := by
    ext <;> simp [piMap, hp, hr] <;> ring
  rw [e1] at hmem1
  have hb0 : 0 ≤ -b := by
    have := hmem1.1
    simp only at this
    by_contra hcon
    push_neg at hcon
    have hbpos : 0 < b := by linarith
    nlinarith [mul_pos hε0 hbpos]
  have ha1 : |a| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg b]
  have hpos : 0 ≤ 1 + a * ε := by
    have := (abs_le.mp ha1).1
    nlinarith
  have hloc2 : h * a + (-b) ≤ 0 := by
    have := hmem1.2
    simp only at this
    have e : |-1 - a * ε| = 1 + a * ε := by
      rw [show -1 - a * ε = -(1 + a * ε) by ring, abs_neg, abs_of_nonneg hpos]
    rw [e] at this
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hε0 hcon]
  have hq'' : a ^ 2 + (-b) ^ 2 = 1 := by nlinarith [hq']
  rcases hcov (0, h) (by simp [mem_PH, hh.le]) with hg | hg
  · have e : piMap (a, b, p, r') (0, h) = (-b * h - 1 - a, (-b) + a * h) := by
      ext <;> simp [piMap, hp, hr] <;> ring
    rw [e] at hg
    have e2 : -b * h - 1 - a = (-b) * h - a - 1 := by ring
    rw [e2] at hg
    exact base_pair_hA_not_mem hh hs2 hs hq'' hb0 hloc2 hg
  · have e : piMap (invP (a, b, p, r')) (0, h) = (1 + a - (-b) * h, (-b) + a * h) := by
      simp only [invP, piMap, hp, hr]
      ext
      · simp only; linear_combination hq'
      · simp only; ring
    rw [e] at hg
    exact base_pair_gA_not_mem hh hs2 hs hq'' hb0 hloc2 hg

#print axioms local_inclusion
#print axioms wedge_left_to_apex
#print axioms wedge_right_to_apex
#print axioms wedge_left_to_right
#print axioms wedge_right_to_left

end Topp73Reflections
