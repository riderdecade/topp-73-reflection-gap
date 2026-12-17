import ReflectionGap.Topp73ProperIso

/-! Compactness step shared by the two TOPP #73 near-perfect-packing results
for proper isometries.  From a classification hypothesis (a placement that
covers the container together with its inverse placement is the identity) it
derives a uniform positive uncovered area. -/

namespace NearPerfectCongruentTiles

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

theorem continuous_piMap_pair : Continuous fun pr : IsoParams × (ℝ × ℝ) => piMap pr.1 pr.2 := by
  unfold piMap; fun_prop

theorem continuous_piInv_pair : Continuous fun pr : IsoParams × (ℝ × ℝ) => piInv pr.1 pr.2 := by
  unfold piInv; fun_prop

theorem continuous_piMap (q : IsoParams) : Continuous (piMap q) := by
  unfold piMap; fun_prop

theorem continuous_piInv (q : IsoParams) : Continuous (piInv q) := by
  unfold piInv; fun_prop

theorem piMap_image_eq_preimage (q : IsoParams) (hq : q.IsUnit) (U : Set (ℝ × ℝ)) :
    piMap q '' U = piInv q ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    show piInv q (piMap q w) ∈ U
    rw [piInv_piMap q hq]; exact hw
  · intro hz
    exact ⟨piInv q z, hz, piMap_piInv q hq z⟩

theorem isOpen_piMap_image (q : IsoParams) (hq : q.IsUnit) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsOpen (piMap q '' U) := by
  rw [piMap_image_eq_preimage q hq]
  exact hU.preimage (continuous_piInv q)

theorem piMap_eq_rot_add (q : IsoParams) (z : ℝ × ℝ) :
    piMap q z = rotMap q.1 (-q.2.1) z + (q.2.2.1, q.2.2.2) := by
  rw [rotMap_apply]
  ext <;> simp [piMap] <;> ring

theorem volume_piMap_image (q : IsoParams) (hq : q.IsUnit) (S : Set (ℝ × ℝ)) :
    volume (piMap q '' S) = volume S := by
  have h1 : piMap q '' S = (fun z => z + (q.2.2.1, q.2.2.2)) '' (rotMap q.1 (-q.2.1) '' S) := by
    rw [Set.image_image]
    exact Set.image_congr (fun z _ => piMap_eq_rot_add q z)
  rw [h1, Set.image_add_right]
  rw [measure_preimage_add_right volume (-(q.2.2.1, q.2.2.2)) _]
  exact volume_image_rotMap q.1 (-q.2.1) (by
    have := hq; unfold IsoParams.IsUnit at this; nlinarith) S

theorem volume_lt_top_of_bounded {T : Set (ℝ × ℝ)} {R : ℝ}
    (hTbd : ∀ z ∈ T, |z.1| ≤ R ∧ |z.2| ≤ R) : volume T < ⊤ := by
  have hsub : T ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro z hz
    exact ⟨abs_le.mp (hTbd z hz).1, abs_le.mp (hTbd z hz).2⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem volume_real_pos_of_interior {T : Set (ℝ × ℝ)} (hfin : volume T < ⊤)
    (hTint : (interior T).Nonempty) : 0 < volume.real T := by
  have h1 : 0 < volume (interior T) := isOpen_interior.measure_pos volume hTint
  have h2 : 0 < volume T := lt_of_lt_of_le h1 (measure_mono interior_subset)
  exact ENNReal.toReal_pos h2.ne' hfin.ne

theorem volume_real_inter_ball_pos {T : Set (ℝ × ℝ)} (hfin : volume T < ⊤)
    (hTconv : Convex ℝ T) (hTint : (interior T).Nonempty)
    {x : ℝ × ℝ} (hx : x ∈ T) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < volume.real (T ∩ Metric.ball x ρ) := by
  have hcl : x ∈ closure (interior T) := by
    rw [hTconv.closure_interior_eq_closure_of_nonempty_interior hTint]
    exact subset_closure hx
  obtain ⟨b, hbint, hb⟩ := Metric.mem_closure_iff.mp hcl ρ hρ
  have hV : IsOpen (interior T ∩ Metric.ball x ρ) := isOpen_interior.inter Metric.isOpen_ball
  have hVne : (interior T ∩ Metric.ball x ρ).Nonempty :=
    ⟨b, hbint, by rw [Metric.mem_ball, dist_comm]; exact hb⟩
  have h1 : 0 < volume (interior T ∩ Metric.ball x ρ) := hV.measure_pos volume hVne
  have h2 : 0 < volume (T ∩ Metric.ball x ρ) :=
    lt_of_lt_of_le h1 (measure_mono (inter_subset_inter_left _ interior_subset))
  exact ENNReal.toReal_pos h2.ne' (lt_of_le_of_lt (measure_mono inter_subset_left) hfin).ne

theorem disp_sqrt_le (q : IsoParams) {R : ℝ} {z : ℝ × ℝ} (hz1 : |z.1| ≤ R) (hz2 : |z.2| ≤ R) :
    √(((piMap q z).1 - z.1) ^ 2 + ((piMap q z).2 - z.2) ^ 2)
      ≤ 2 * (|q.1 - 1| + |q.2.1|) * R + |q.2.2.1| + |q.2.2.2| := by
  set u : ℝ := (piMap q z).1 - z.1 with hu
  set v : ℝ := (piMap q z).2 - z.2 with hv
  have hu' : |u| ≤ (|q.1 - 1| + |q.2.1|) * R + |q.2.2.1| := by
    have : u = (q.1 - 1) * z.1 + (-q.2.1) * z.2 + q.2.2.1 := by simp [hu, piMap]; ring
    rw [this]
    calc |(q.1 - 1) * z.1 + (-q.2.1) * z.2 + q.2.2.1|
        ≤ |(q.1 - 1) * z.1 + (-q.2.1) * z.2| + |q.2.2.1| := abs_add_le _ _
      _ ≤ |(q.1 - 1) * z.1| + |(-q.2.1) * z.2| + |q.2.2.1| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|q.1 - 1| + |q.2.1|) * R + |q.2.2.1| := by
          rw [abs_mul, abs_mul, abs_neg]
          nlinarith [abs_nonneg (q.1 - 1), abs_nonneg q.2.1, abs_nonneg z.1, abs_nonneg z.2]
  have hv' : |v| ≤ (|q.1 - 1| + |q.2.1|) * R + |q.2.2.2| := by
    have : v = q.2.1 * z.1 + (q.1 - 1) * z.2 + q.2.2.2 := by simp [hv, piMap]; ring
    rw [this]
    calc |q.2.1 * z.1 + (q.1 - 1) * z.2 + q.2.2.2|
        ≤ |q.2.1 * z.1 + (q.1 - 1) * z.2| + |q.2.2.2| := abs_add_le _ _
      _ ≤ |q.2.1 * z.1| + |(q.1 - 1) * z.2| + |q.2.2.2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|q.1 - 1| + |q.2.1|) * R + |q.2.2.2| := by
          rw [abs_mul, abs_mul]
          nlinarith [abs_nonneg (q.1 - 1), abs_nonneg q.2.1, abs_nonneg z.1, abs_nonneg z.2]
  have hR : 0 ≤ R := (abs_nonneg _).trans hz1
  rw [Real.sqrt_le_iff]
  constructor
  · have := abs_nonneg (q.1 - 1)
    have := abs_nonneg q.2.1
    have := abs_nonneg q.2.2.1
    have := abs_nonneg q.2.2.2
    nlinarith [mul_nonneg (add_nonneg (abs_nonneg (q.1 - 1)) (abs_nonneg q.2.1)) hR]
  · have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have h2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    nlinarith [abs_nonneg u, abs_nonneg v]

set_option maxHeartbeats 4000000 in
/-- Uniform positive uncovered area from a classification hypothesis: a proper
placement that covers the container together with its inverse is the identity. -/
theorem uniform_gap_of_classification
    {T : Set (ℝ × ℝ)} (hTclosed : IsClosed T) (hTconv : Convex ℝ T)
    (hTint : (interior T).Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hTbd : ∀ z ∈ T, |z.1| ≤ R ∧ |z.2| ≤ R)
    (hclass : ∀ q : IsoParams, q.IsUnit →
      (∀ z ∈ T, piMap q z ∈ T ∨ piInv q z ∈ T) → q = (1, 0, 0, 0)) :
    ∃ ε > 0, ∀ (q : IsoParams) (U : Set (ℝ × ℝ)), q.IsUnit → IsOpen U → IsConnected U →
      U ⊆ T → piMap q '' U ⊆ T → Disjoint U (piMap q '' U) →
      volume.real (U ∪ piMap q '' U) + ε ≤ volume.real T := by
  classical
  have hfin := volume_lt_top_of_bounded hTbd
  have hTvol := volume_real_pos_of_interior hfin hTint
  by_contra hcon
  have hseq : ∀ n : ℕ, ∃ (q : IsoParams) (U : Set (ℝ × ℝ)), q.IsUnit ∧ IsOpen U ∧
      IsConnected U ∧ U ⊆ T ∧ piMap q '' U ⊆ T ∧ Disjoint U (piMap q '' U) ∧
      volume.real T < volume.real (U ∪ piMap q '' U) + 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro q U hq hU hc hUT hgT hdisj
    by_contra hlt
    exact hn ⟨q, U, hq, hU, hc, hUT, hgT, hdisj, not_le.mp hlt⟩
  choose q U hq hU hc hUT hgT hdisj hvol using hseq
  -- boundedness of the placements
  have hqbd : ∀ n, q n ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ
      Icc (-(4 * R)) (4 * R) ×ˢ Icc (-(4 * R)) (4 * R) := by
    intro n
    have h1 := hq n
    unfold IsoParams.IsUnit at h1
    obtain ⟨z, hz⟩ := (hc n).nonempty
    have hza := hTbd z (hUT n hz)
    have hga := hTbd _ (hgT n ⟨z, hz, rfl⟩)
    have ha : |(q n).1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (q n).2.1, sq_nonneg ((q n).1 + 1), sq_nonneg ((q n).1 - 1)]
    have hb : |(q n).2.1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (q n).1, sq_nonneg ((q n).2.1 + 1), sq_nonneg ((q n).2.1 - 1)]
    have e1 : |(q n).1 * z.1| ≤ R := by
      rw [abs_mul]; nlinarith [abs_nonneg z.1, abs_nonneg (q n).1]
    have e2 : |(q n).2.1 * z.2| ≤ R := by
      rw [abs_mul]; nlinarith [abs_nonneg z.2, abs_nonneg (q n).2.1]
    have e3 : |(q n).1 * z.2| ≤ R := by
      rw [abs_mul]; nlinarith [abs_nonneg z.2, abs_nonneg (q n).1]
    have e4 : |(q n).2.1 * z.1| ≤ R := by
      rw [abs_mul]; nlinarith [abs_nonneg z.1, abs_nonneg (q n).2.1]
    have hp : (q n).2.2.1 = (piMap (q n) z).1 - (q n).1 * z.1 + (q n).2.1 * z.2 := by
      simp [piMap]; ring
    have hr : (q n).2.2.2 = (piMap (q n) z).2 - (q n).2.1 * z.1 - (q n).1 * z.2 := by
      simp [piMap]; ring
    have ep := abs_le.mp e1; have eq' := abs_le.mp e2
    have er := abs_le.mp e3; have es := abs_le.mp e4
    have gp := abs_le.mp hga.1; have gq := abs_le.mp hga.2
    refine ⟨abs_le.mp ha, abs_le.mp hb, ?_, ?_⟩
    · rw [hp]; constructor <;> linarith [ep.1, ep.2, eq'.1, eq'.2, gp.1, gp.2]
    · rw [hr]; constructor <;> linarith [er.1, er.2, es.1, es.2, gq.1, gq.2]
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ
      Icc (-(4 * R)) (4 * R) ×ˢ Icc (-(4 * R)) (4 * R)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨qs, hqs, φ, hφ, hlim⟩ := hK.tendsto_subseq hqbd
  have hunit : IsoParams.IsUnit qs := by
    have hc1 : Continuous fun q : IsoParams => q.1 ^ 2 + q.2.1 ^ 2 := by fun_prop
    have h1 := (hc1.tendsto qs).comp hlim
    have h2 : Tendsto (fun n => (q (φ n)).1 ^ 2 + (q (φ n)).2.1 ^ 2) atTop (𝓝 1) :=
      tendsto_const_nhds.congr (fun n => (hq (φ n)).symm)
    exact tendsto_nhds_unique h1 h2
  -- the limit placement covers the container with its inverse
  have hcover : ∀ z ∈ T, piMap qs z ∈ T ∨ piInv qs z ∈ T := by
    intro x hx
    by_contra hno
    push_neg at hno
    obtain ⟨h1, h2⟩ := hno
    have hW : IsOpen {pr : IsoParams × (ℝ × ℝ) | piMap pr.1 pr.2 ∉ T ∧ piInv pr.1 pr.2 ∉ T} :=
      (hTclosed.isOpen_compl.preimage continuous_piMap_pair).inter
        (hTclosed.isOpen_compl.preimage continuous_piInv_pair)
    obtain ⟨u, v, hu, hv, hqu, hxv, huv⟩ := isOpen_prod_iff.mp hW qs x ⟨h1, h2⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hv x hxv
    have hm : 0 < volume.real (T ∩ Metric.ball x ρ) :=
      volume_real_inter_ball_pos hfin hTconv hTint hx hρ
    have hev1 : ∀ᶠ n in atTop, q (φ n) ∈ u := hlim.eventually (hu.mem_nhds hqu)
    have hev2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < volume.real (T ∩ Metric.ball x ρ) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds hm)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hBm : MeasurableSet (Metric.ball x ρ) := Metric.isOpen_ball.measurableSet
    have hsub : U (φ n) ∪ piMap (q (φ n)) '' U (φ n) ⊆ T \ Metric.ball x ρ := by
      rintro z (hz | ⟨w, hw, rfl⟩)
      · refine ⟨hUT _ hz, fun hzB => ?_⟩
        have hmem := huv (show (q (φ n), z) ∈ u ×ˢ v from ⟨hn1, hball hzB⟩)
        exact hmem.1 (hgT (φ n) ⟨z, hz, rfl⟩)
      · refine ⟨hgT (φ n) ⟨w, hw, rfl⟩, fun hzB => ?_⟩
        have hmem := huv (show (q (φ n), piMap (q (φ n)) w) ∈ u ×ˢ v from ⟨hn1, hball hzB⟩)
        apply hmem.2
        rw [piInv_piMap _ (hq (φ n))]
        exact hUT _ hw
    have hdiffle : volume (U (φ n) ∪ piMap (q (φ n)) '' U (φ n)) ≤ volume (T \ Metric.ball x ρ) :=
      measure_mono hsub
    have hTfin : ∀ S : Set (ℝ × ℝ), S ⊆ T → volume S ≠ ⊤ := fun S hS =>
      (lt_of_le_of_lt (measure_mono hS) hfin).ne
    have hreal : volume.real (U (φ n) ∪ piMap (q (φ n)) '' U (φ n))
        ≤ volume.real (T \ Metric.ball x ρ) :=
      ENNReal.toReal_mono (hTfin _ diff_subset) hdiffle
    have hsplit : volume (T ∩ Metric.ball x ρ) + volume (T \ Metric.ball x ρ) = volume T :=
      measure_inter_add_diff T hBm
    have hsplit' : volume.real (T ∩ Metric.ball x ρ) + volume.real (T \ Metric.ball x ρ)
        = volume.real T := by
      unfold Measure.real
      rw [← ENNReal.toReal_add (hTfin _ inter_subset_left) (hTfin _ diff_subset), hsplit]
    have := hvol (φ n)
    linarith
  have hid : qs = (1, 0, 0, 0) := hclass qs hunit hcover
  subst hid
  -- the placements converge to the identity, so the displacement tends to zero
  have ha : Tendsto (fun n => (q (φ n)).1) atTop (𝓝 1) := (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (fun n => (q (φ n)).2.1) atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hp : Tendsto (fun n => (q (φ n)).2.2.1) atTop (𝓝 0) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hr : Tendsto (fun n => (q (φ n)).2.2.2) atTop (𝓝 0) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hδ : Tendsto (fun n => 2 * (|(q (φ n)).1 - 1| + |(q (φ n)).2.1|) * R
      + |(q (φ n)).2.2.1| + |(q (φ n)).2.2.2|) atTop (𝓝 0) := by
    have h1 := ((ha.sub_const 1).abs).add hb.abs
    have h2 := (h1.const_mul 2).mul_const R
    have h3 := (h2.add hp.abs).add hr.abs
    simpa using h3
  have hbound : Tendsto (fun n => π * (2 * (|(q (φ n)).1 - 1| + |(q (φ n)).2.1|) * R
      + |(q (φ n)).2.2.1| + |(q (φ n)).2.2.2|) * (4 * R)) atTop (𝓝 0) := by
    simpa using (hδ.const_mul π).mul_const (4 * R)
  have hev3 : ∀ᶠ n in atTop, π * (2 * (|(q (φ n)).1 - 1| + |(q (φ n)).2.1|) * R
      + |(q (φ n)).2.2.1| + |(q (φ n)).2.2.2|) * (4 * R) < volume.real T / 2 :=
    hbound.eventually (gt_mem_nhds (by linarith))
  have hev4 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < volume.real T / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (by linarith))
  obtain ⟨n, hn3, hn4⟩ := (hev3.and hev4).exists
  -- area of the pair for this index
  set m := φ n with hm
  have hne : q m ≠ (1, 0, 0, 0) := by
    intro h
    obtain ⟨z, hz⟩ := (hc m).nonempty
    have : piMap (q m) z = z := by rw [h]; ext <;> simp [piMap]
    exact Set.disjoint_left.mp (hdisj m) hz ⟨z, hz, this⟩
  have hdiamU : ∀ z ∈ U m, ∀ w ∈ U m, √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤ 4 * R := by
    intro z hz w hw
    have hz' := hTbd z (hUT m hz)
    have hw' := hTbd w (hUT m hw)
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · have h1 := abs_le.mp hz'.1; have h2 := abs_le.mp hz'.2
      have h3 := abs_le.mp hw'.1; have h4 := abs_le.mp hw'.2
      nlinarith [sq_nonneg (z.1 - w.1), sq_nonneg (z.2 - w.2)]
  have hdispU : ∀ z ∈ U m,
      √(((piMap (q m) z).1 - z.1) ^ 2 + ((piMap (q m) z).2 - z.2) ^ 2)
        ≤ 2 * (|(q m).1 - 1| + |(q m).2.1|) * R + |(q m).2.2.1| + |(q m).2.2.2| := by
    intro z hz
    have hz' := hTbd z (hUT m hz)
    exact disp_sqrt_le (q m) hz'.1 hz'.2
  have harea := proper_iso_area_le (hU m) (hc m) (hq m) hne (by linarith : 0 ≤ 4 * R)
    hdiamU hdispU (fun z hz hmem => Set.disjoint_left.mp (hdisj m) hmem ⟨z, hz, rfl⟩)
  have hUfin : volume (U m) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (hUT m)) hfin).ne
  have hgfin : volume (piMap (q m) '' U m) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hgT m)) hfin).ne
  have hgmeas : MeasurableSet (piMap (q m) '' U m) :=
    (isOpen_piMap_image (q m) (hq m) (hU m)).measurableSet
  have hvolpair : volume.real (U m ∪ piMap (q m) '' U m) = 2 * volume.real (U m) := by
    unfold Measure.real
    rw [measure_union (hdisj m) hgmeas, ENNReal.toReal_add hUfin hgfin,
      volume_piMap_image (q m) (hq m)]
    ring
  have hmain := hvol m
  rw [hvolpair] at hmain
  have hδm : 2 * (|(q m).1 - 1| + |(q m).2.1|) * R + |(q m).2.2.1| + |(q m).2.2.2| ≥ 0 :=
    (Real.sqrt_nonneg _).trans (hdispU _ (hc m).nonempty.choose_spec)
  have hfinal : 2 * volume.real (U m) ≤ π * (2 * (|(q m).1 - 1| + |(q m).2.1|) * R
      + |(q m).2.2.1| + |(q m).2.2.2|) * (4 * R) := by nlinarith [harea]
  linarith

#print axioms uniform_gap_of_classification

end NearPerfectCongruentTiles
