import ReflectionGap.Topp73CylinderProjection

/-! Finite straight-segment reachability inside a connected open planar set.
The equivalence closure records a finite chain; a later module will extract a
Lipschitz parametrization and remove self-intersections. -/

namespace NearPerfectCongruentTiles

abbrev CoverPlane := ℝ × ℝ

def segmentStep (U : Set CoverPlane) (p q : CoverPlane) : Prop :=
  p ∈ U ∧ q ∈ U ∧ segment ℝ p q ⊆ U

def polygonallyReachable (U : Set CoverPlane) (p q : CoverPlane) : Prop :=
  Relation.EqvGen (segmentStep U) p q

private theorem segmentStep_of_ball {U : Set CoverPlane} {p q : CoverPlane}
    {ε : ℝ} (hε : 0 < ε) (hp : p ∈ U)
    (hball : Metric.ball p ε ⊆ U) (hq : q ∈ Metric.ball p ε) :
    segmentStep U p q := by
  refine ⟨hp, hball hq, ?_⟩
  exact ((convex_ball p ε).segment_subset (Metric.mem_ball_self hε) hq).trans hball

theorem polygonallyReachable_of_open_connected
    {U : Set CoverPlane} (hU : IsOpen U) (hconn : IsConnected U)
    {p q : CoverPlane} (hp : p ∈ U) (hq : q ∈ U) :
    polygonallyReachable U p q := by
  let R : Set CoverPlane := {z | z ∈ U ∧ polygonallyReachable U p z}
  let S : Set CoverPlane := U \ R
  have hRopen : IsOpen R := Metric.isOpen_iff.mpr (by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy.1
    refine ⟨ε, hε, ?_⟩
    intro z hz
    refine ⟨hball hz, ?_⟩
    exact Relation.EqvGen.trans p y z hy.2
      (Relation.EqvGen.rel y z (segmentStep_of_ball hε hy.1 hball hz)))
  have hSopen : IsOpen S := Metric.isOpen_iff.mpr (by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy.1
    refine ⟨ε, hε, ?_⟩
    intro z hz
    refine ⟨hball hz, ?_⟩
    intro hzR
    apply hy.2
    refine ⟨hy.1, ?_⟩
    exact Relation.EqvGen.trans p z y hzR.2
      (Relation.EqvGen.symm y z
        (Relation.EqvGen.rel y z (segmentStep_of_ball hε hy.1 hball hz))))
  have hdisj : Disjoint R S := by
    rw [Set.disjoint_left]
    intro z hzR hzS
    exact hzS.2 hzR
  have hcover : U ⊆ R ∪ S := by
    intro z hz
    by_cases hR : z ∈ R
    · exact Or.inl hR
    · exact Or.inr ⟨hz, hR⟩
  have hnonempty : (U ∩ R).Nonempty :=
    ⟨p, hp, hp, Relation.EqvGen.refl p⟩
  have hsubset := hconn.isPreconnected.subset_left_of_subset_union
    hRopen hSopen hdisj hcover hnonempty
  exact (hsubset hq).2

theorem segmentStep_symmetric (U : Set CoverPlane) : Std.Symm (segmentStep U) := by
  constructor
  intro p q h
  refine ⟨h.2.1, h.1, ?_⟩
  simpa only [segment_symm] using h.2.2

/-- The connectivity proof yields an actual finite ordered chain of segment
steps, rather than only an abstract path-connectedness statement. -/
theorem exists_finite_polygonal_chain
    {U : Set CoverPlane} (hU : IsOpen U) (hconn : IsConnected U)
    {p q : CoverPlane} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ l : List CoverPlane, List.IsChain (segmentStep U) (p :: l) ∧
      (p :: l).getLast (List.cons_ne_nil _ _) = q := by
  letI : Std.Symm (segmentStep U) := segmentStep_symmetric U
  have h : Relation.ReflTransGen (segmentStep U) p q := by
    simpa only [polygonallyReachable, Relation.EqvGen.eqvGen_eq_reflTransGen] using
      polygonallyReachable_of_open_connected hU hconn hp hq
  exact List.exists_isChain_cons_of_relationReflTransGen h

private theorem joinedIn_of_finite_polygonal_chain (U : Set CoverPlane)
    (p : CoverPlane) (l : List CoverPlane) (hp : p ∈ U)
    (hl : List.IsChain (segmentStep U) (p :: l)) :
    JoinedIn U p ((p :: l).getLast (List.cons_ne_nil _ _)) := by
  induction l generalizing p with
  | nil => simpa using JoinedIn.refl hp
  | cons q l ih =>
    have hstep : segmentStep U p q := hl.rel_head
    have htail : List.IsChain (segmentStep U) (q :: l) := hl.tail
    have hpath : JoinedIn U p q := JoinedIn.of_segment_subset hstep.2.2
    simpa using hpath.trans (ih q hstep.2.1 htail)

theorem exists_polygonal_path_inside
    {U : Set CoverPlane} (hU : IsOpen U) (hconn : IsConnected U)
    {p q : CoverPlane} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ γ : Path p q, ∀ t, γ t ∈ U := by
  obtain ⟨l, hl, hend⟩ := exists_finite_polygonal_chain hU hconn hp hq
  have hpath := joinedIn_of_finite_polygonal_chain U p l hp hl
  rw [hend] at hpath
  exact hpath

#print axioms polygonallyReachable_of_open_connected
#print axioms exists_finite_polygonal_chain
#print axioms exists_polygonal_path_inside

end NearPerfectCongruentTiles
