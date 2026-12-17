import ReflectionGap.Topp73PolygonalReachability

/-! Injective Lipschitz arcs inside an open connected planar set.

A polygonal chain with the fewest segments between two distinct points is
injective: a repeated point would give a chain with fewer segments.  This
module proves that statement for the chain produced by polygonal
reachability, with an explicit Lipschitz parametrization. -/

namespace NearPerfectCongruentTiles

open Set

/-- `a 0, …, a m` are the vertices of a chain of `m` straight segments in `U`. -/
def IsSegChain (U : Set CoverPlane) (a : ℕ → CoverPlane) (m : ℕ) : Prop :=
  ∀ i < m, segment ℝ (a i) (a (i + 1)) ⊆ U

theorem exists_segChain {U : Set CoverPlane} {p q : CoverPlane}
    (h : Relation.ReflTransGen (segmentStep U) p q) :
    ∃ (m : ℕ) (a : ℕ → CoverPlane), a 0 = p ∧ a m = q ∧ IsSegChain U a m := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => p, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail b c _ hs ih =>
    obtain ⟨m, a, h0, hm, hc⟩ := ih
    refine ⟨m + 1, fun i => if i ≤ m then a i else c, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases him : i < m
      · have h1 : i ≤ m := him.le
        have h2 : i + 1 ≤ m := him
        simp only [h1, h2, if_true]
        exact hc i him
      · have : i = m := by omega
        subst this
        simp only [le_refl, if_true, Nat.not_succ_le_self, if_false]
        rw [hm]
        exact hs.2.2

/-- Deleting the vertex `a (k+1)` from a chain. -/
theorem segChain_delete {U : Set CoverPlane} {a : ℕ → CoverPlane} {m k : ℕ}
    (hc : IsSegChain U a m) (hk : k < m)
    (hseg : k + 2 ≤ m → segment ℝ (a k) (a (k + 2)) ⊆ U)
    (hend : k + 1 = m → a k = a m) :
    ∃ b : ℕ → CoverPlane, b 0 = a 0 ∧ b (m - 1) = a m ∧ IsSegChain U b (m - 1) := by
  refine ⟨fun n => if n ≤ k then a n else a (n + 1), ?_, ?_, ?_⟩
  · simp
  · by_cases h : m - 1 ≤ k
    · have hkm : k + 1 = m := by omega
      have hm1 : m - 1 = k := by omega
      show (if m - 1 ≤ k then a (m - 1) else a (m - 1 + 1)) = a m
      rw [if_pos h, hm1]
      exact hend hkm
    · have : m - 1 + 1 = m := by omega
      simp only [h, if_false, this]
  · intro n hn
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := by omega
      simp only [h0, h1, if_true]
      exact hc n (by omega)
    · by_cases h2 : n = k
      · subst h2
        have h3 : ¬ (n + 1 ≤ n) := by omega
        simp only [le_refl, if_true, h3, if_false]
        have : n + 1 + 1 = n + 2 := by omega
        rw [this]
        exact hseg (by omega)
      · have h3 : ¬ (n ≤ k) := by omega
        simp only [h3, h1, if_false]
        exact hc (n + 1) (by omega)

/-- Splicing out the vertices strictly between segments `i` and `j = i+1+r`. -/
theorem segChain_splice {U : Set CoverPlane} {a : ℕ → CoverPlane} {m i r : ℕ}
    (hc : IsSegChain U a m) (hr : 1 ≤ r) (hj : i + 1 + r < m)
    {z : CoverPlane} (hzi : z ∈ segment ℝ (a i) (a (i + 1)))
    (hzj : z ∈ segment ℝ (a (i + 1 + r)) (a (i + 1 + r + 1))) :
    ∃ b : ℕ → CoverPlane, b 0 = a 0 ∧ b (m - r) = a m ∧ IsSegChain U b (m - r) := by
  refine ⟨fun n => if n ≤ i then a n else if n = i + 1 then z else a (n + r), ?_, ?_, ?_⟩
  · simp
  · have h1 : ¬ (m - r ≤ i) := by omega
    have h2 : ¬ (m - r = i + 1) := by omega
    simp only [h1, h2, if_false]
    have : m - r + r = m := by omega
    rw [this]
  · intro n hn
    have hci := hc i (by omega)
    have hcj := hc (i + 1 + r) hj
    by_cases h1 : n + 1 ≤ i
    · have h0 : n ≤ i := by omega
      have h2 : ¬ (n + 1 = i + 1) := by omega
      simp only [h0, h1, if_true]
      exact hc n (by omega)
    · by_cases h2 : n = i
      · subst h2
        have h3 : ¬ (n + 1 ≤ n) := by omega
        simp only [le_refl, if_true, h3, if_false]
        exact (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hzi).trans hci)
      · by_cases h3 : n = i + 1
        · subst h3
          have h4 : ¬ (i + 1 ≤ i) := by omega
          have h5 : ¬ (i + 1 + 1 ≤ i) := by omega
          have h6 : ¬ (i + 1 + 1 = i + 1) := by omega
          simp only [h4, h5, h6, if_false, if_true]
          have : i + 1 + 1 + r = i + 1 + r + 1 := by omega
          rw [this]
          exact (((convex_segment _ _).segment_subset hzj (right_mem_segment ℝ _ _)).trans hcj)
        · have h4 : ¬ (n ≤ i) := by omega
          have h5 : ¬ (n + 1 ≤ i) := by omega
          have h6 : ¬ (n + 1 = i + 1) := by omega
          simp only [h4, h5, h3, h6, if_false]
          have : n + 1 + r = n + r + 1 := by omega
          rw [this]
          exact hc (n + r) (by omega)

/-- Piecewise-linear parametrization of a chain on `[0, m]`. -/
noncomputable def chainPath (a : ℕ → CoverPlane) (m : ℕ) (t : ℝ) : CoverPlane :=
  a 0 + ∑ i ∈ Finset.range m, (max 0 (min 1 (t - i))) • (a (i + 1) - a i)

theorem chainPath_eq_of_mem {a : ℕ → CoverPlane} {m k : ℕ} (hk : k < m) {t : ℝ}
    (h1 : (k : ℝ) ≤ t) (h2 : t ≤ k + 1) :
    chainPath a m t = a k + (t - k) • (a (k + 1) - a k) := by
  have hpart : ∀ n, n ≤ k →
      ∑ i ∈ Finset.range n, (max 0 (min 1 (t - i))) • (a (i + 1) - a i) = a n - a 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hc : max 0 (min 1 (t - (n : ℝ))) = 1 := by
        have h3 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
        have h4 : (1 : ℝ) ≤ t - n := by linarith
        rw [min_eq_left h4, max_eq_right (by norm_num)]
      rw [hc, one_smul]
      abel
  have htail : ∀ n, k + 1 ≤ n →
      ∑ i ∈ Finset.range n, (max 0 (min 1 (t - i))) • (a (i + 1) - a i) =
        ∑ i ∈ Finset.range (k + 1), (max 0 (min 1 (t - i))) • (a (i + 1) - a i) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Finset.sum_range_succ, ih]
      have hc : max 0 (min 1 (t - (n : ℝ))) = 0 := by
        have h3 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
        have h4 : t - (n : ℝ) ≤ 0 := by linarith
        exact max_eq_left ((min_le_right _ _).trans h4)
      rw [hc, zero_smul, add_zero]
  unfold chainPath
  rw [htail m (by omega), Finset.sum_range_succ, hpart k le_rfl]
  have hc : max 0 (min 1 (t - (k : ℝ))) = t - k := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hc]
  abel

theorem chainPath_zero (a : ℕ → CoverPlane) (m : ℕ) : chainPath a m 0 = a 0 := by
  unfold chainPath
  have h : ∀ i ∈ Finset.range m,
      max 0 (min 1 ((0 : ℝ) - i)) • (a (i + 1) - a i) = 0 := by
    intro i _
    have hc : max 0 (min 1 ((0 : ℝ) - i)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by simp))
    rw [hc, zero_smul]
  rw [Finset.sum_eq_zero h, add_zero]

theorem chainPath_end (a : ℕ → CoverPlane) (k : ℕ) :
    chainPath a (k + 1) ((k + 1 : ℕ) : ℝ) = a (k + 1) := by
  rw [chainPath_eq_of_mem (Nat.lt_succ_self k) (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  have : ((k : ℝ) + 1 - k) = 1 := by ring
  rw [this, one_smul]
  abel

theorem clamp_abs_sub_le (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  have key : ∀ x y : ℝ, x ≤ y → max 0 (min 1 x) ≤ max 0 (min 1 y) ∧
      max 0 (min 1 y) - max 0 (min 1 x) ≤ y - x := by
    intro x y h
    refine ⟨max_le_max le_rfl (min_le_min le_rfl h), ?_⟩
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := key x y h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := key y x h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem chainPath_lipschitz (a : ℕ → CoverPlane) (m : ℕ) :
    ∃ K : NNReal, LipschitzWith K (chainPath a m) := by
  refine ⟨∑ i ∈ Finset.range m, ‖a (i + 1) - a i‖₊, LipschitzWith.of_dist_le_mul fun t t' => ?_⟩
  rw [dist_eq_norm, Real.dist_eq]
  have hsub : chainPath a m t - chainPath a m t' =
      ∑ i ∈ Finset.range m, (max 0 (min 1 (t - i)) - max 0 (min 1 (t' - i))) •
        (a (i + 1) - a i) := by
    unfold chainPath
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hsub]
  calc ‖∑ i ∈ Finset.range m, (max 0 (min 1 (t - i)) - max 0 (min 1 (t' - i))) •
          (a (i + 1) - a i)‖
      ≤ ∑ i ∈ Finset.range m, ‖(max 0 (min 1 (t - i)) - max 0 (min 1 (t' - i))) •
          (a (i + 1) - a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range m, |t - t'| * ‖a (i + 1) - a i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have := clamp_abs_sub_le (t - i) (t' - i)
        simpa using this
    _ = ((∑ i ∈ Finset.range m, ‖a (i + 1) - a i‖₊ : NNReal) : ℝ) * |t - t'| := by
        rw [NNReal.coe_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [coe_nnnorm, mul_comm]

/-- A point of the form `x + s (y - x)` with `0 ≤ s ≤ 1` lies on the segment. -/
theorem add_smul_sub_mem_segment (x y : CoverPlane) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    x + s • (y - x) ∈ segment ℝ x y :=
  ⟨1 - s, s, by linarith, h0, by ring, by module⟩

theorem index_spec {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ m) :
    min ⌊t⌋₊ (m - 1) < m ∧ ((min ⌊t⌋₊ (m - 1) : ℕ) : ℝ) ≤ t ∧
      t ≤ ((min ⌊t⌋₊ (m - 1) : ℕ) : ℝ) + 1 := by
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hfl2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  by_cases h : ⌊t⌋₊ ≤ m - 1
  · rw [min_eq_left h]
    exact ⟨by omega, hfl, hfl2.le⟩
  · rw [min_eq_right (by omega)]
    have hm' : m - 1 ≤ ⌊t⌋₊ := by omega
    have hc : ((m - 1 : ℕ) : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hm'
    have hc2 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub hm]; push_cast; ring
    exact ⟨by omega, hc.trans hfl, by rw [hc2]; exact h1⟩

/-- In a chain with the fewest possible segments, the parametrization has no
repeated point. -/
theorem chainPath_no_collision {U : Set CoverPlane} {a : ℕ → CoverPlane} {m : ℕ}
    (hc : IsSegChain U a m)
    (hmin : ∀ (b : ℕ → CoverPlane) (m' : ℕ), m' < m → b 0 = a 0 → b m' = a m →
      ¬ IsSegChain U b m')
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hvm : v ≤ m)
    (heq0 : chainPath a m u = chainPath a m v) : False := by
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    simp at hvm
    linarith
  obtain ⟨hi1, hi2, hi3⟩ := index_spec hm hu0 (huv.le.trans hvm)
  obtain ⟨hj1, hj2, hj3⟩ := index_spec hm (hu0.trans huv.le) hvm
  have hij : min ⌊u⌋₊ (m - 1) ≤ min ⌊v⌋₊ (m - 1) :=
    min_le_min (Nat.floor_mono huv.le) le_rfl
  generalize min ⌊u⌋₊ (m - 1) = i at hi1 hi2 hi3 hij
  generalize min ⌊v⌋₊ (m - 1) = j at hj1 hj2 hj3 hij
  have hzu := chainPath_eq_of_mem (a := a) hi1 hi2 hi3
  have hzv := chainPath_eq_of_mem (a := a) hj1 hj2 hj3
  have hzi : chainPath a m u ∈ segment ℝ (a i) (a (i + 1)) := by
    rw [hzu]
    exact add_smul_sub_mem_segment _ _ (by linarith) (by linarith)
  have hzj : chainPath a m u ∈ segment ℝ (a j) (a (j + 1)) := by
    rw [heq0, hzv]
    exact add_smul_sub_mem_segment _ _ (by linarith) (by linarith)
  have heq1 := heq0
  rw [hzu, hzv] at heq1
  rcases Nat.lt_or_ge (i + 1) j with hlt | hge
  · obtain ⟨r, rfl⟩ : ∃ r, j = i + 1 + r := ⟨j - i - 1, by omega⟩
    obtain ⟨b, hb0, hbm, hb⟩ := segChain_splice hc (by omega : 1 ≤ r) (by omega) hzi hzj
    exact hmin b (m - r) (by omega) hb0 hbm hb
  · rcases (show i = j ∨ j = i + 1 by omega) with hji | hji
    · subst hji
      have hd : a (i + 1) - a i = 0 := by
        have h1 : (v - u) • (a (i + 1) - a i) = 0 := by
          linear_combination (norm := module) (-1 : ℝ) • heq1
        rcases smul_eq_zero.mp h1 with h | h
        · exfalso; linarith
        · exact h
      have h2 : a (i + 1) = a i := sub_eq_zero.mp hd
      obtain ⟨b, hb0, hbm, hb⟩ := segChain_delete hc hi1
        (fun h => by rw [← h2]; exact hc (i + 1) (by omega))
        (fun h => by rw [← h]; exact h2.symm)
      exact hmin b (m - 1) (by omega) hb0 hbm hb
    · subst hji
      push_cast at heq1 hj2 hj3
      have E : (u - (i + 1)) • (a (i + 1) - a i) =
          (v - (i + 1)) • (a (i + 1 + 1) - a (i + 1)) := by
        linear_combination (norm := module) heq1
      have hα : u - (i + 1) ≤ 0 := by linarith
      have hβ : 0 ≤ v - (i + 1) := by linarith
      have hS0 := hc i hi1
      have hS1 := hc (i + 1) hj1
      have hseg2 : segment ℝ (a i) (a (i + 1 + 1)) ⊆ U := by
        have hαβ : u - (i + 1) < v - (i + 1) := by linarith
        generalize u - (i + 1) = α at E hα hαβ
        generalize v - (i + 1) = β at E hβ hαβ
        rcases hβ.eq_or_lt with hβ0 | hβpos
        · have hαneg : α < 0 := by linarith
          rw [← hβ0, zero_smul] at E
          have hd : a (i + 1) - a i = 0 := (smul_eq_zero.mp E).resolve_left hαneg.ne
          have h2 : a (i + 1) = a i := sub_eq_zero.mp hd
          rw [← h2]
          exact hS1
        · rcases hα.eq_or_lt with hα0 | hαneg
          · rw [hα0, zero_smul] at E
            have he : a (i + 1 + 1) - a (i + 1) = 0 :=
              (smul_eq_zero.mp E.symm).resolve_left hβpos.ne'
            have h2 : a (i + 1 + 1) = a (i + 1) := sub_eq_zero.mp he
            rw [h2]
            exact hS0
          · have hβne := hβpos.ne'
            have hαne := hαneg.ne
            by_cases hcase : -α ≤ β
            · have he : a (i + 1 + 1) - a (i + 1) = (α / β) • (a (i + 1) - a i) := by
                rw [div_eq_inv_mul, mul_smul, E, smul_smul, inv_mul_cancel₀ hβne, one_smul]
              have hlo : -1 ≤ α / β := by
                rw [le_div_iff₀ hβpos]; linarith
              have hhi : α / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg hα hβ
              have hmem : a (i + 1 + 1) ∈ segment ℝ (a i) (a (i + 1)) := by
                have h3 : a (i + 1 + 1) = a i + (1 + α / β) • (a (i + 1) - a i) := by
                  linear_combination (norm := module) he
                rw [h3]
                exact add_smul_sub_mem_segment _ _ (by linarith) (by linarith)
              exact ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hmem).trans hS0
            · push_neg at hcase
              have hd : a (i + 1) - a i = (β / α) • (a (i + 1 + 1) - a (i + 1)) := by
                rw [div_eq_inv_mul, mul_smul, ← E, smul_smul, inv_mul_cancel₀ hαne, one_smul]
              have hmem : a i ∈ segment ℝ (a (i + 1)) (a (i + 1 + 1)) := by
                have h3 : a i = a (i + 1) + (β / (-α)) • (a (i + 1 + 1) - a (i + 1)) := by
                  rw [div_neg]
                  linear_combination (norm := module) (-1 : ℝ) • hd
                rw [h3]
                refine add_smul_sub_mem_segment _ _ (div_nonneg hβ (by linarith)) ?_
                rw [div_le_one (by linarith)]
                linarith
              have hmem2 : a (i + 1 + 1) ∈ segment ℝ (a (i + 1)) (a (i + 1 + 1)) :=
                right_mem_segment ℝ _ _
              exact ((convex_segment _ _).segment_subset hmem hmem2).trans hS1
      obtain ⟨b, hb0, hbm, hb⟩ := segChain_delete hc hi1 (fun _ => hseg2)
        (fun h => by omega)
      exact hmin b (m - 1) (by omega) hb0 hbm hb

/-- Two distinct points of an open connected planar set are joined by an
injective Lipschitz arc whose image on `[0,1]` stays in the set. -/
theorem exists_injective_lipschitz_arc
    {U : Set CoverPlane} (hU : IsOpen U) (hconn : IsConnected U)
    {p q : CoverPlane} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    ∃ (γ : ℝ → CoverPlane) (K : NNReal), LipschitzWith K γ ∧
      Set.InjOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = p ∧ γ 1 = q ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := by
  classical
  letI : Std.Symm (segmentStep U) := segmentStep_symmetric U
  have hreach : Relation.ReflTransGen (segmentStep U) p q := by
    simpa only [polygonallyReachable, Relation.EqvGen.eqvGen_eq_reflTransGen] using
      polygonallyReachable_of_open_connected hU hconn hp hq
  have hex : ∃ m : ℕ, ∃ a : ℕ → CoverPlane, a 0 = p ∧ a m = q ∧ IsSegChain U a m := by
    obtain ⟨m, a, h0, hm, hc⟩ := exists_segChain hreach
    exact ⟨m, a, h0, hm, hc⟩
  obtain ⟨a, ha0, ham, hc⟩ := Nat.find_spec hex
  set m := Nat.find hex with hmdef
  have hmin : ∀ (b : ℕ → CoverPlane) (m' : ℕ), m' < m → b 0 = a 0 → b m' = a m →
      ¬ IsSegChain U b m' := by
    intro b m' hm' hb0 hbm hb
    exact Nat.find_min hex hm' ⟨b, by rw [hb0, ha0], by rw [hbm, ham], hb⟩
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply hpq
      rw [← ha0, ← ham, h]
    · exact ⟨m - 1, by omega⟩
  have hm1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  obtain ⟨K, hK⟩ := chainPath_lipschitz a m
  have hinj : Set.InjOn (chainPath a m) (Set.Icc (0 : ℝ) m) := by
    intro u hu v hv huv
    rcases lt_trichotomy u v with h | h | h
    · exact (chainPath_no_collision hc hmin hu.1 h hv.2 huv).elim
    · exact h
    · exact (chainPath_no_collision hc hmin hv.1 h hu.2 huv.symm).elim
  refine ⟨fun t => chainPath a m (m * t), K * (m : NNReal), ?_, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun t t' => ?_
    have h1 := hK.dist_le_mul (m * t) (m * t')
    have h2 : dist ((m : ℝ) * t) (m * t') = m * dist t t' := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hmpos]
    rw [h2] at h1
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  · intro t ht t' ht' h
    have h1 : (m : ℝ) * t = m * t' := hinj
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩ h
    exact mul_left_cancel₀ hmpos.ne' h1
  · simp [chainPath_zero, ha0]
  · have h := chainPath_end a k
    rw [← hk] at h
    show chainPath a m ((m : ℝ) * 1) = q
    rw [mul_one, h, ham]
  · intro t ht
    have h0 : 0 ≤ (m : ℝ) * t := by nlinarith [ht.1]
    have h1 : (m : ℝ) * t ≤ m := by nlinarith [ht.2]
    obtain ⟨hi1, hi2, hi3⟩ := index_spec (by omega : 1 ≤ m) h0 h1
    simp only
    rw [chainPath_eq_of_mem (a := a) hi1 hi2 hi3]
    exact hc _ hi1 (add_smul_sub_mem_segment _ _ (by linarith) (by linarith))

#print axioms exists_segChain
#print axioms segChain_delete
#print axioms segChain_splice
#print axioms chainPath_eq_of_mem
#print axioms chainPath_lipschitz
#print axioms chainPath_no_collision
#print axioms exists_injective_lipschitz_arc

end NearPerfectCongruentTiles
