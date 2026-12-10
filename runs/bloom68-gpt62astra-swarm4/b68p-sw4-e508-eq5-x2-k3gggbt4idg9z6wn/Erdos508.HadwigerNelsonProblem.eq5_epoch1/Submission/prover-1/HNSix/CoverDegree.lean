import Submission.HNSix.FinishDefs
import Submission.HNSix.GridRawMesh
import Submission.HNSix.Jung

/-! Reduction of the geometric five-cover hypotheses to the finite degree interface. -/

namespace HNSix.Degree
open Set Metric Blocks

variable {F : H → Set ℂ} {W : ℂ → H → H → Prop}

/-- All actual strong-face points on a domain, including points on its boundary. -/
def marksOn (B : Set ℂ) (F : H → Set ℂ) (W : ℂ → H → H → Prop) : Set B :=
  {x | IsMark F W x.val}

/-- For each missing hue, the points charged to it are `1`-separated. Every strong
face is missing a hue because it has just three labels out of five. -/
theorem finite_marksOn {B : Set ℂ} [CompactSpace B] (sep : FaceSep F W) :
    (marksOn B F W).Finite := by
  let C (i : H) : Set B := {x | ∃ t, GoodFace F W x.val t ∧ i ∉ t}
  have fin (i : H) : (C i).Finite := by
    have tb : TotallyBounded (C i) := isCompact_univ.totallyBounded.subset (subset_univ _)
    obtain ⟨s, hs, hf, hnet⟩ := finite_approx_of_totallyBounded tb 1 zero_lt_one
    apply hf.subset
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hnet hx)
    rcases eq_or_ne x y with rfl | hne
    · exact hy
    obtain ⟨t, ht, hit⟩ := hx
    obtain ⟨u, hu, hiu⟩ := hs hy
    exact False.elim ((not_lt_of_ge (sep _ _ (Subtype.val_injective.ne hne)
      _ _ ht hu ⟨i, hit, hiu⟩)) (mem_ball.mp hxy))
  apply (finite_iUnion fin).subset
  rintro x ⟨t, ht⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < (Finset.univ : Finset H).card by simp [ht.1, H])
  exact mem_iUnion.mpr ⟨i, t, ht, hi⟩

/-- A triple with no designated weak pair in any of the three forward orientations
is itself a good face: symmetry tests the reverse orientations. -/
theorem strongMarked_marksOn (B : Set ℂ) (symm : ∀ x a b, W x a b → W x b a) :
    StrongMarked (restrictHue B F) (fun x => {e | W x.val e.1 e.2}) (marksOn B F W) := by
  intro x a b c hab hac hbc ha hb hc
  by_cases wab : W x.val a b
  · exact Or.inr (Or.inl wab)
  by_cases wac : W x.val a c
  · exact Or.inr (Or.inr (Or.inl wac))
  by_cases wbc : W x.val b c
  · exact Or.inr (Or.inr (Or.inr wbc))
  change x.val ∈ F a at ha
  change x.val ∈ F b at hb
  change x.val ∈ F c at hc
  refine Or.inl ⟨{a,b,c}, ?_, ?_, ?_⟩
  · simp [hab, hac, hbc]
  · simp [ha, hb, hc]
  · simp [wab, wac, wbc, mt (symm _ _ _) wab, mt (symm _ _ _) wac, mt (symm _ _ _) wbc]

private theorem cluster_representatives {G : H → Set Grid.Domain} {M : Set Grid.Domain}
    (c : CoverBlocks G M (fun x => {e | W x.val e.1 e.2}) 1 0.001) :
    ∃ p : (Σ i, c.q i) → ℂ, ∀ v, ∀ z ∈ Grid.liftCluster (hueCluster c.q) v,
      dist (p v) z ≤ 0.578 := by
  have small (v : Σ i, c.q i) : ∀ a ∈ Grid.liftCluster (hueCluster c.q) v,
      ∀ b ∈ Grid.liftCluster (hueCluster c.q) v, dist a b ≤ 1 + 0.001 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (dist_le_diam_of_mem (c.compact v).isBounded ha hb).trans (c.small v).le
  choose p hp using fun v => Jung.enclosing (small v)
  refine ⟨p, fun v z hz => ?_⟩
  rw [dist_comm]
  exact (mem_closedBall.mp (hp v hz)).trans (Jung.radius_lt_578 (η := 0.001) (by norm_num)).le

/-- Unlike the approximate diameter bound used for Jung, marked points in a single
cluster lie in the same restricted component. This gives the uninflated bound `1`. -/
private theorem marked_cluster_dist
    (c : CoverBlocks (restrictHue Grid.Domain F) (marksOn Grid.Domain F W)
      (fun x => {e | W x.val e.1 e.2}) 1 0.001)
    (component : ∀ i, ∀ x ∈ F i, ∀ y ∈ connectedComponentIn (F i) x, dist x y ≤ 1) :
    ∀ v, ∀ x ∈ Grid.liftCluster (hueCluster c.q) v, ∀ y ∈ Grid.liftCluster (hueCluster c.q) v,
      IsMark F W x → IsMark F W y → dist x y ≤ 1 := by
  rintro v _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hmx hmy
  have hxF := hueCluster_subset c.q v hx
  have hcomp := c.marked v x hmx y hmy hx hy
  exact (dist_le_diam_of_mem isBounded_of_compactSpace (mem_connectedComponentIn hxF) hcomp).trans
    (component_diam_restrict Grid.Domain (component v.1) x hxF)

/-- Reduce a closed five-cover to the degree contradiction `finish` (e.g.
`fun m D => finish_impossible m D`). `weakLocal` is local total disconnectedness
of designated pair contacts. `component` bounds point distances in the ambient
hue components, `localFill` fills the strong graph at each point, and `sep`
separates good faces with a common missing hue. Only symmetry of `W` is needed:
`GoodFace` and the strong graph already exclude diagonal tests.

The mesh and the finish data share the *same* finite cluster labels and the
same globally chosen representative of each cluster. -/
theorem no_cover_of_finish
    (finish : ∀ {I : Type} [Fintype I] {K : I → Set ℂ} {hue : I → H} {p : I → ℂ},
      RawMesh I K hue p W → FinishData K hue p F W → False)
    (closed : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (weakLocal : WeakLocal F (fun x => {e | W x e.1 e.2}))
    (symm : ∀ x a b, W x a b → W x b a)
    (component : ∀ i, ∀ x ∈ F i, ∀ y ∈ connectedComponentIn (F i) x, dist x y ≤ 1)
    (localFill : ∀ x, Fills (fun a b => x ∈ F a ∧ x ∈ F b ∧ a ≠ b ∧ ¬W x a b))
    (sep : FaceSep F W) : False := by
  obtain ⟨c⟩ := prepare_on_domain Grid.Domain (square_compact _ _) closed weakLocal
    (finite_marksOn (B := Grid.Domain) sep) (strongMarked_marksOn Grid.Domain symm)
    (η := 0.001) (by norm_num) component
  let _ := clusterFintype c
  obtain ⟨p, hp⟩ := cluster_representatives c
  let m := rawMeshOfCoverBlocks c (fun x => cover x.val) p hp
  exact finish m {
    clusterHue := by
      rintro v _ ⟨x, hx, rfl⟩
      exact hueCluster_subset c.q v hx
    uniqueHue := by
      rintro _ v w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩ e
      have h : y = x := Subtype.val_injective hyx
      exact hueCluster_hue_inj c.q hx (h ▸ hy) e
    near := hp
    sameCluster := marked_cluster_dist c component
    localFill := localFill
    sep := sep }

end HNSix.Degree
