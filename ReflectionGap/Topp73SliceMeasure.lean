import Mathlib

/-! A measurable subset of the line whose nonzero integer translates by `a`
are all disjoint from it has measure at most `a`.  No boundedness is
assumed: the set is cut into half-open strips of width `a`, which are
translated disjointly into `[0, a)`. -/

namespace NearPerfectCongruentTiles

open MeasureTheory Set

theorem measure_le_of_disjoint_int_translates
    {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ} (ha : 0 < a)
    (hdisj : ∀ x ∈ S, ∀ k : ℤ, k ≠ 0 → x + k * a ∉ S) :
    volume S ≤ ENNReal.ofReal a := by
  let P : ℤ → Set ℝ := fun k => S ∩ Ico (k * a) ((k + 1) * a)
  have hPmeas : ∀ k, MeasurableSet (P k) := fun k => hS.inter measurableSet_Ico
  have hPdisj : Pairwise (Function.onFun Disjoint P) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, hxj⟩ ⟨_, hxk⟩
    have h1 : (j : ℝ) < k ∨ (k : ℝ) < j := by
      rcases lt_or_gt_of_ne hjk with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rcases h1 with h | h
    · have : ((j : ℝ) + 1) ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast h))
      nlinarith [hxj.2, hxk.1]
    · have : ((k : ℝ) + 1) ≤ j := by exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast h))
      nlinarith [hxk.2, hxj.1]
  have hcover : S = ⋃ k : ℤ, P k := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨⌊x / a⌋, hx, ?_, ?_⟩
      · have := Int.floor_le (x / a)
        rwa [le_div_iff₀ ha] at this
      · have := Int.lt_floor_add_one (x / a)
        rwa [div_lt_iff₀ ha] at this
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact hk.1
  -- Translate each strip back into `[0, a)`.
  let T : ℤ → Set ℝ := fun k => (fun x => x + k * a) ⁻¹' (P k)
  have hTmeas : ∀ k, MeasurableSet (T k) := fun k =>
    (hPmeas k).preimage (measurable_id.add_const _)
  have hTvol : ∀ k, volume (T k) = volume (P k) := fun k =>
    measure_preimage_add_right volume _ _
  have hTsub : ∀ k, T k ⊆ Ico 0 a := by
    intro k x hx
    have h := hx.2
    constructor <;> nlinarith [h.1, h.2]
  have hTdisj : Pairwise (Function.onFun Disjoint T) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro x hxj hxk
    have hj := hxj.1
    have hk := hxk.1
    have := hdisj (x + j * a) hj (k - j) (sub_ne_zero.mpr (Ne.symm hjk))
    apply this
    have : x + j * a + ((k - j : ℤ) : ℝ) * a = x + k * a := by push_cast; ring
    rw [this]
    exact hk
  calc volume S = volume (⋃ k : ℤ, P k) := by rw [← hcover]
    _ = ∑' k, volume (P k) := measure_iUnion hPdisj hPmeas
    _ = ∑' k, volume (T k) := by simp only [hTvol]
    _ = volume (⋃ k : ℤ, T k) := (measure_iUnion hTdisj hTmeas).symm
    _ ≤ volume (Ico (0 : ℝ) a) := measure_mono (iUnion_subset hTsub)
    _ = ENNReal.ofReal a := by simp

#print axioms measure_le_of_disjoint_int_translates

end NearPerfectCongruentTiles
