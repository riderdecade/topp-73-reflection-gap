import ReflectionGap.Topp73PhClassify

/-! Uniform positive uncovered area for orientation-preserving placements in `P_h`. -/

namespace Topp73Reflections

open NearPerfectCongruentTiles MeasureTheory

/-- Every orientation-preserving placement of `P_h` covering it together with its inverse
is the identity, for `h² > 3`. -/
theorem classify_all {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) {q : IsoParams}
    (hq : q.IsUnit) (hcov : Cov h q) : q = (1, 0, 0, 0) := by
  by_cases ha : q.1 = 1
  · obtain ⟨a, b, p, r, rfl⟩ : ∃ a b p r, q = (a, b, p, r) := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
    simp only [IsoParams.IsUnit] at hq
    simp only at ha
    subst ha
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb
    by_contra hne
    have ht : ((p, r) : RealPoint) ≠ (0, 0) := by
      intro h0
      apply hne
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp at h1 h2
      simp [h1, h2]
    obtain ⟨z, hz, hf, hg⟩ := realTriangleH_nonzero_translation_fails_coverage h hh (p, r) ht
    rcases hcov z hz with h1 | h1
    · apply hf
      have : piMap (1, 0, p, r) z = realTranslate z (p, r) := by
        ext <;> simp [piMap, realTranslate]
      rw [← this]; exact h1
    · apply hg
      have : piMap (invP (1, 0, p, r)) z = realTranslate z (-(p, r).1, -(p, r).2) := by
        ext <;> simp [piMap, invP, realTranslate] <;> ring
      rw [← this]; exact h1
  · exact (classify_rotation hh hh3 hq ha hcov).elim

set_option maxHeartbeats 4000000 in
/-- **Positive uncovered area for orientation-preserving placements.**  For every `h > √3`
there is `ε > 0` such that every nonempty connected open `U ⊆ P_h` and every
orientation-preserving Euclidean isometry `g` with `gU ⊆ P_h` and `U ∩ gU = ∅` leave
uncovered area at least `ε`. -/
theorem ph_uniform_gap {h : ℝ} (hh : 0 < h) (hh3 : 3 < h ^ 2) :
    ∃ ε > 0, ∀ (q : IsoParams) (U : Set (ℝ × ℝ)), q.IsUnit → IsOpen U → IsConnected U →
      U ⊆ PH h → piMap q '' U ⊆ PH h → Disjoint U (piMap q '' U) →
      volume.real (U ∪ piMap q '' U) + ε ≤ volume.real (PH h) := by
  refine uniform_gap_of_classification (isClosed_PH h) (convex_PH hh.le) (interior_PH_nonempty hh)
    (le_trans zero_le_one (le_max_left 1 h)) (bounded_PH hh) ?_
  intro q hq hcov
  refine classify_all hh hh3 hq ?_
  intro z hz
  rcases hcov z hz with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by rw [← piInv_eq_piMap_invP]; exact h1)

#print axioms classify_all
#print axioms ph_uniform_gap

end Topp73Reflections
