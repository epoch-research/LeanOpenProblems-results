import Submission.Proof.ContextBasic
import Submission.Proof.MaskBalls

/-! Original WHOLE-context selected two-layer patches.
All cells, star orders, patch edges and charges are defined from the ORIGINAL
J,H. No current contexts/ranks or independent sector budgets are substituted.
The cap-R bound is 2R^2 physical-edge congestion and 2R^3 weighted incidence.
- only local clique-components are needed, not a global H-component size bound.
- no H-distance assumption is needed for these upper bounds or ball containment.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option Elab.async false
open Cleanup MaskCleanup ActualContext Finset
namespace Mask28.Patch
universe v
noncomputable section
open scoped Classical
variable {α : Type v} [Fintype α]

/-- Each original whole star occurs exactly once, not once per member of D. -/
def stars (J H : SimpleGraph α) : Finset (α × Finset α) :=
  univ.biUnion (fun x => (parts J H x).image (fun D => (x,D)))

@[simp] theorem mem_stars (J H : SimpleGraph α) (s : α × Finset α) :
    s ∈ stars J H ↔ s.2 ∈ parts J H s.1 := by
  rcases s with ⟨x,D⟩
  simp [stars]

/-- U = union_{y in D} D_y(x), the actual whole reverse row sets. -/
def rows (J H : SimpleGraph α) (s : α × Finset α) : Finset α :=
  s.2.biUnion (fun y => cell J H y s.1)

/-- z v is selected iff y in D, z in D_y(x), v in D_z(y) for some y.
Local clustering makes D_z(y) independent of the witnessing y in S_z;
using the union formulation avoids any arbitrary choice of a label. -/
def arcs (J H : SimpleGraph α) (s : α × Finset α) : Finset (α × α) :=
  univ.filter (fun p => ∃ y ∈ s.2, p.1 ∈ cell J H y s.1 ∧ p.2 ∈ cell J H p.1 y)

@[simp] theorem mem_arcs (J H : SimpleGraph α) (s : α × Finset α) (u v : α) :
    (u,v) ∈ arcs J H s ↔ ∃ y ∈ s.2, u ∈ cell J H y s.1 ∧ v ∈ cell J H u y := by
  simp only [arcs, mem_filter, mem_univ, true_and]

/-- All exterior physical columns remain shared, never privately cloned. -/
def cols (J H : SimpleGraph α) (s : α × Finset α) : Finset α :=
  (arcs J H s).image Prod.snd

/-- Unordered existing physical edges, deduplicated. -/
def edges (J H : SimpleGraph α) (s : α × Finset α) : Finset (Sym2 α) :=
  (arcs J H s).image (fun p => s(p.1,p.2))

theorem arc_adj (J H : SimpleGraph α) (s : α × Finset α) {u v : α}
    (h : (u,v) ∈ arcs J H s) : J.Adj u v := by
  obtain ⟨y,_,_,hv⟩ := (mem_arcs J H s u v).mp h
  exact ((mem_cell J H u y v).mp hv).1

@[simp] theorem mem_edges (J H : SimpleGraph α) (s : α × Finset α) (u v : α) :
    s(u,v) ∈ edges J H s ↔ (u,v) ∈ arcs J H s ∨ (v,u) ∈ arcs J H s := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact mem_image.mpr ⟨(u,v),h,rfl⟩
    · exact mem_image.mpr ⟨(v,u),h,Sym2.eq_swap⟩

theorem edges_subset (J H : SimpleGraph α) (s : α × Finset α) :
    edges J H s ⊆ J.edgeFinset := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact SimpleGraph.mem_edgeFinset.mpr (arc_adj J H s hp)

/-- The selected patch, not the completed block on U x W. -/
def graph (J H : SimpleGraph α) (s : α × Finset α) : SimpleGraph α where
  Adj u v := (u,v) ∈ arcs J H s ∨ (v,u) ∈ arcs J H s
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro u h; exact (arc_adj J H s (h.elim id id)).ne rfl⟩

theorem graph_le (J H : SimpleGraph α) (s : α × Finset α) : graph J H s ≤ J := by
  intro u v h
  rcases h with h | h
  · exact arc_adj J H s h
  · exact (arc_adj J H s h).symm

/-- With no deleted selected edge, every old patch edge survives unchanged. -/
theorem graph_le_delete_of_not_hit (J H : SimpleGraph α) (s : α × Finset α)
    (C : Finset (Sym2 α)) (h : ¬ ((edges J H s) ∩ C).Nonempty) :
    graph J H s ≤ J.deleteEdges C := by
  intro u v huv
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨graph_le J H s huv,?_⟩
  intro he
  exact h ⟨s(u,v),mem_inter.mpr ⟨(mem_edges J H s u v).mpr huv,he⟩⟩

theorem related_ball_one (H : SimpleGraph α) {x y : α} (h : Related H x y) :
    y ∈ closedHBall H 1 x := by
  rcases h with rfl | h
  · exact closedHBall_self H 1 x
  · exact (mem_closedHBall H 1 x y).mpr ⟨.cons h .nil,by simp⟩

theorem two_related_ball_two (H : SimpleGraph α) {x y z : α}
    (hxy : Related H x y) (hyz : Related H y z) : z ∈ closedHBall H 2 x := by
  obtain ⟨p,hp⟩ := (mem_closedHBall H 1 x y).mp (related_ball_one H hxy)
  obtain ⟨q,hq⟩ := (mem_closedHBall H 1 y z).mp (related_ball_one H hyz)
  exact (mem_closedHBall H 2 x z).mpr ⟨p.append q, by simp only [SimpleGraph.Walk.length_append]; omega⟩

theorem rows_ball_one (J H : SimpleGraph α) (s : α × Finset α) :
    rows J H s ⊆ closedHBall H 1 s.1 := by
  intro u hu
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp hu
  exact related_ball_one H ((mem_cell J H y s.1 u).mp hy).2

theorem rows_ball_two (J H : SimpleGraph α) (s : α × Finset α) :
    rows J H s ⊆ closedHBall H 2 s.1 := by
  intro u hu
  obtain ⟨p,hp⟩ := (mem_closedHBall H 1 s.1 u).mp (rows_ball_one J H s hu)
  exact (mem_closedHBall H 2 s.1 u).mpr ⟨p,by omega⟩

theorem cols_ball_two (J H : SimpleGraph α) (hcl : LocallyClustered J H)
    (s : α × Finset α) (hs : s ∈ stars J H) (y0 : α) (hy0 : y0 ∈ s.2) :
    cols J H s ⊆ closedHBall H 2 y0 := by
  intro v hv
  obtain ⟨⟨u,w⟩,harc,he⟩ := mem_image.mp hv
  change w = v at he
  subst w
  obtain ⟨y,hy,_,hvy⟩ := (mem_arcs J H s u v).mp harc
  have hpart := (mem_stars J H s).mp hs
  have hcell := part_eq_cell hcl hpart hy0
  rw [hcell] at hy
  exact two_related_ball_two H ((mem_cell J H s.1 y0 y).mp hy).2
    ((mem_cell J H u y v).mp hvy).2

/-- Every row has ONE whole forward context, independent of which original
column y witnesses its membership in the row union. -/
theorem row_context_independent (J H : SimpleGraph α) (hcl : LocallyClustered J H)
    (s : α × Finset α) (hs : s ∈ stars J H) {u y z : α}
    (hy : y ∈ s.2) (hz : z ∈ s.2)
    (hu : u ∈ cell J H y s.1) (hu' : u ∈ cell J H z s.1) :
    cell J H u y = cell J H u z := by
  have hpart := (mem_stars J H s).mp hs
  have he := part_eq_cell hcl hpart hy
  rw [he] at hz
  have hyz := ((mem_cell J H s.1 y z).mp hz).2
  have huy := ((mem_cell J H y s.1 u).mp hu).1.symm
  have huz := ((mem_cell J H z s.1 u).mp hu').1.symm
  exact cell_eq_of_mem hcl huy ((mem_cell J H u y z).mpr ⟨huz,hyz⟩)

/-- All stars with u as row endpoint of uv are covered by actual pairs (y,x).
There is no factor |D| here: (x,D_x(y)) is one original star. -/
def chargeStars (J H : SimpleGraph α) (u v : α) : Finset (α × Finset α) :=
  (cell J H u v).biUnion (fun y => (cell J H y u).image (fun x => (x,cell J H x y)))

theorem arc_charge (J H : SimpleGraph α) (hcl : LocallyClustered J H)
    (s : α × Finset α) (hs : s ∈ stars J H) {u v : α}
    (ha : (u,v) ∈ arcs J H s) : s ∈ chargeStars J H u v := by
  obtain ⟨y,hy,hu,hv⟩ := (mem_arcs J H s u v).mp ha
  have hpart := (mem_stars J H s).mp hs
  have hxy := (SimpleGraph.mem_neighborFinset J s.1 y).mp (parts_subset_neighbors hpart hy)
  have huy := (mem_cell J H y s.1 u).mp hu
  have hvy := (mem_cell J H u y v).mp hv
  apply mem_biUnion.mpr
  refine ⟨y,(mem_cell J H u v y).mpr ⟨huy.1.symm, related_symm hvy.2⟩,?_⟩
  apply mem_image.mpr
  refine ⟨s.1,(mem_cell J H y u s.1).mpr ⟨hxy.symm, related_symm huy.2⟩,?_⟩
  exact Prod.ext rfl (part_eq_cell hcl hpart hy).symm

theorem cell_rank (J H : SimpleGraph α) (R : ℕ) (hr : RankBound J H R)
    {u v : α} (h : J.Adj u v) : (cell J H u v).card ≤ R :=
  hr u (cell J H u v) ((mem_parts J H u _).mpr ⟨v,h,rfl⟩)

theorem chargeStars_card (J H : SimpleGraph α) (R : ℕ) (hr : RankBound J H R)
    {u v : α} (h : J.Adj u v) : (chargeStars J H u v).card ≤ R^2 := by
  calc
    _ ≤ ∑ y ∈ cell J H u v, ((cell J H y u).image (fun x => (x,cell J H x y))).card := card_biUnion_le
    _ ≤ ∑ _y ∈ cell J H u v, R := by
      apply sum_le_sum
      intro y hy
      exact card_image_le.trans (cell_rank J H R hr ((mem_cell J H u v y).mp hy).1.symm)
    _ = (cell J H u v).card * R := by simp
    _ ≤ R*R := Nat.mul_le_mul_right R (cell_rank J H R hr h)
    _ = R^2 := (pow_two R).symm

/-- One ORIGINAL unordered physical edge, BOTH endpoint orientations. -/
theorem edge_congestion (J H : SimpleGraph α) (hcl : LocallyClustered J H)
    (R : ℕ) (hr : RankBound J H R) (e : Sym2 α) :
    ((stars J H).filter (fun s => e ∈ edges J H s)).card ≤ 2*R^2 := by
  obtain ⟨u,v⟩ := e
  by_cases huv : J.Adj u v
  · have hc : (stars J H).filter (fun s => s(u,v) ∈ edges J H s) ⊆
        chargeStars J H u v ∪ chargeStars J H v u := by
      intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      rcases (mem_edges J H s u v).mp he with he | he
      · exact mem_union_left _ (arc_charge J H hcl s hs he)
      · exact mem_union_right _ (arc_charge J H hcl s hs he)
    calc
      _ ≤ (chargeStars J H u v ∪ chargeStars J H v u).card := card_le_card hc
      _ ≤ (chargeStars J H u v).card + (chargeStars J H v u).card := card_union_le _ _
      _ ≤ R^2 + R^2 := Nat.add_le_add (chargeStars_card J H R hr huv) (chargeStars_card J H R hr huv.symm)
      _ = 2*R^2 := (two_mul _).symm
  · have he : (stars J H).filter (fun s => s(u,v) ∈ edges J H s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact huv (SimpleGraph.mem_edgeFinset.mp (edges_subset J H s (mem_filter.mp hs).2))
    rw [he, card_empty]
    exact Nat.zero_le _

/-- Original stars hit by the actual physical union cut, including intersection cuts. -/
def hitStars (J H : SimpleGraph α) (C : Finset (Sym2 α)) : Finset (α × Finset α) :=
  (stars J H).filter (fun s => ((edges J H s) ∩ C).Nonempty)

theorem hitStars_card (J H : SimpleGraph α) (hcl : LocallyClustered J H)
    (R : ℕ) (hr : RankBound J H R) (C : Finset (Sym2 α)) :
    (hitStars J H C).card ≤ (2*R^2)*C.card := by
  have hc : hitStars J H C ⊆ C.biUnion
      (fun e => (stars J H).filter (fun s => e ∈ edges J H s)) := by
    intro s hs
    obtain ⟨hs,e,he⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨e,(mem_inter.mp he).2,mem_filter.mpr ⟨hs,(mem_inter.mp he).1⟩⟩
  calc
    _ ≤ (C.biUnion (fun e => (stars J H).filter (fun s => e ∈ edges J H s))).card := card_le_card hc
    _ ≤ ∑ e ∈ C, ((stars J H).filter (fun s => e ∈ edges J H s)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ C, 2*R^2 := sum_le_sum (fun e _ => edge_congestion J H hcl R hr e)
    _ = (2*R^2)*C.card := by simp [Nat.mul_comm]

/-- Original per-star incidence weights |D|, not post-cut ranks. -/
theorem hitStars_incidence (J H : SimpleGraph α) (hcl : LocallyClustered J H)
    (R : ℕ) (hr : RankBound J H R) (C : Finset (Sym2 α)) :
    (∑ s ∈ hitStars J H C, s.2.card) ≤ (2*R^3)*C.card := by
  calc
    _ ≤ ∑ _s ∈ hitStars J H C, R := by
      apply sum_le_sum
      intro s hs
      exact hr s.1 s.2 ((mem_stars J H s).mp (mem_filter.mp hs).1)
    _ = R*(hitStars J H C).card := by simp [Nat.mul_comm]
    _ ≤ R*((2*R^2)*C.card) := Nat.mul_le_mul_left R (hitStars_card J H hcl R hr C)
    _ = (2*R^3)*C.card := by ring

end
end Mask28.Patch
