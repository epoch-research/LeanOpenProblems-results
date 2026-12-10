import Submission.Frame
import Submission.WedgeBill

/-! End-to-end exterior-neighbor cleanup. `wedge_cleanup` is the basic linear
cost bound. `wedge_cleanup_accounted` also returns the physical wedge pairing,
the actual spoke endpoints, and the stronger load bound by *removed* degree. -/
namespace EG
namespace Wedge

/-- Certificate useful when the remaining body will itself need more spokes.
`paired` is an exact edge-set equality, including across different groups. -/
structure Cleanup (B R : ES) (F : Finset VS) (X Z : VS) (B' U : ES) : Prop where
  body : B' ⊆ B
  reserve : U ⊆ R
  price : cost ((B \ B') ∪ U) ≤ 4 * X.card
  load : ∀ x ∈ X, deg U x ≤ deg (B \ B') x
  spokes : Spokes X Z U
  thin : ∀ g ∈ F, ∀ w ∉ X, (Thin.nb B' w g).card ≤ 1
  paired : ∃ T : Finset Fork, bodies T = B \ B' ∧ (T : Set Fork).PairwiseDisjoint Fork.body ∧
    ∀ a ∈ T, ∃ g ∈ F, a.Good B X g

private lemma nbMono {A B : ES} (h : A ⊆ B) (w : ℕ) (g : VS) : Thin.nb A w g ⊆ Thin.nb B w g :=
  Finset.monotone_filter_right _ (fun _ _ he ↦ h he)

/-- Keep `X` fixed throughout: a not-yet-processed terminal is never an exterior
center. Previously spent spokes at shared middles have disjoint terminal labels. -/
private lemma groups {B R : ES} {X Z : VS} {D : ℕ} (offZ : Disjoint X Z)
    (clear : Disjoint (verts B) Z) (sep : Disjoint B R) (cap : ∀ x ∈ X, deg B x ≤ D)
    (F : Finset VS) (dis : (F : Set VS).PairwiseDisjoint id) (loc : ∀ g ∈ F, g ⊆ X)
    (big : ∀ g ∈ F, D < g.card)
    (common : ∀ g ∈ F, ∀ x ∈ g, ∀ y ∈ g, x ≠ y → 10*(D+1) ≤ (Lift.common R Z x y).card) :
    ∃ T : Finset Fork, ∃ U : ES, (∀ a ∈ T, ∃ g ∈ F, a.Good B X g) ∧
      (T : Set Fork).PairwiseDisjoint Fork.body ∧ Bill B R (F.biUnion id) X Z (bodies T) U (4*(F.biUnion id).card) ∧
      ∀ g ∈ F, ∀ w ∉ X, (Thin.nb (B \ bodies T) w g).card ≤ 1 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simpa using Bill.empty B R ∅ X Z, by simp⟩
  | @insert g F fresh ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at dis
    obtain ⟨T,U,goodT,disT,old,thinT⟩ := ih dis.1 (fun _ h ↦ loc _ (Finset.mem_insert_of_mem h))
      (fun _ h ↦ big _ (Finset.mem_insert_of_mem h)) (fun _ h ↦ common _ (Finset.mem_insert_of_mem h))
    have memG : g ∈ insert g F := Finset.mem_insert_self ..
    have hg := loc g memG
    have residual : B \ bodies T ⊆ B := Finset.sdiff_subset
    obtain ⟨V,H,goodV,disV,cur,thinV⟩ := oneGroup hg offZ (clear.mono_left (verts_mono residual))
      (sep.mono_left residual) (fun x hx ↦ (deg_mono residual x).trans (cap x (hg hx))) (big g memG) (common g memG)
    have gd : Disjoint g (F.biUnion id) := (Finset.disjoint_biUnion_right ..).mpr
      (fun k hk ↦ dis.2 k hk (fun eq ↦ fresh (eq ▸ hk)))
    have sepK : Disjoint (bodies V) (bodies T) := Finset.sdiff_disjoint.mono_left cur.body
    have sepU := cur.spokes.disjoint old.spokes gd (offZ.mono_left hg)
    have gsub : g ⊆ (insert g F).biUnion id := Finset.subset_biUnion_of_mem id memG
    have fsub : F.biUnion id ⊆ (insert g F).biUnion id := Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert ..)
    have sum := (cur.mono residual gsub).add (old.mono Finset.Subset.rfl fsub) sep sepK sepU
    have size : 4*((insert g F).biUnion id).card = 4*g.card + 4*(F.biUnion id).card := by
      simp only [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint gd, Nat.mul_add]
    have cover : bodies (V ∪ T) = bodies V ∪ bodies T := Finset.union_biUnion
    have rest : B \ bodies (V ∪ T) = (B \ bodies T) \ bodies V := by rw [cover]; ext; simp; tauto
    refine ⟨V ∪ T,H ∪ U,?_,?_, by rwa [cover, size],?_⟩
    · intro a ha; rcases Finset.mem_union.mp ha with ha | ha
      · exact ⟨g,memG,(goodV _ ha).mono residual⟩
      · obtain ⟨k,hk,good⟩ := goodT a ha; exact ⟨k,Finset.mem_insert_of_mem hk,good⟩
    · intro a ha b hb ne
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact disV ha hb ne
      · exact sepK.mono (Finset.subset_biUnion_of_mem Fork.body ha) (Finset.subset_biUnion_of_mem Fork.body hb)
      · exact sepK.symm.mono (Finset.subset_biUnion_of_mem Fork.body ha) (Finset.subset_biUnion_of_mem Fork.body hb)
      · exact disT ha hb ne
    · intro k hk w hw; rw [rest]; rcases Finset.mem_insert.mp hk with rfl | hk
      · exact thinV w hw
      · exact (Finset.card_le_card (nbMono Finset.sdiff_subset w k)).trans (thinT k hk w hw)

end Wedge

/-- Accounted cleanup with constant four. No ambient finiteness/validity
hypothesis is needed here: each selected physical wedge has three distinct sites. -/
theorem wedge_cleanup_accounted {B R : ES} {F : Finset VS} {X Z : VS} {D : ℕ}
    (dis : (F : Set VS).PairwiseDisjoint id) (union : X = F.biUnion id)
    (offZ : Disjoint X Z) (clear : Disjoint (verts B) Z) (sep : Disjoint B R)
    (cap : ∀ x ∈ X, deg B x ≤ D) (big : ∀ g ∈ F, 100*(D+1)^2 ≤ g.card)
    (common : ∀ g ∈ F, ∀ x ∈ g, ∀ y ∈ g, x ≠ y → 10*(D+1) ≤ (Lift.common R Z x y).card) :
    ∃ B' U, Wedge.Cleanup B R F X Z B' U := by
  subst X
  obtain ⟨T,U,good,apart,bill,thin⟩ := Wedge.groups offZ clear sep cap F dis
    (fun _ h ↦ Finset.subset_biUnion_of_mem id h) (fun g hg ↦ by nlinarith only [big g hg, Nat.zero_le (D^2)]) common
  have removed := Finset.sdiff_sdiff_eq_self bill.body
  exact ⟨B \ Wedge.bodies T,U,Finset.sdiff_subset,bill.reserve,by rw [removed]; exact bill.price,
    by rw [removed]; exact bill.load, bill.spokes, thin, T, removed.symm, apart, good⟩

/-- End-to-end wedge cleanup on a valid body. `U` pays for all the deleted pairs
in at most `4 * X.card` pieces, and no exterior center still has two neighbors
in the same group. See `wedge_cleanup_accounted` for the incidence witnesses. -/
theorem wedge_cleanup {S X Z : VS} {B R : ES} {F : Finset VS} {D : ℕ}
    (_valid : Valid S B) (dis : (F : Set VS).PairwiseDisjoint id) (union : X = F.biUnion id)
    (offZ : Disjoint X Z) (clear : Disjoint (verts B) Z) (sep : Disjoint B R)
    (cap : ∀ x ∈ X, deg B x ≤ D) (big : ∀ g ∈ F, 100*(D+1)^2 ≤ g.card)
    (common : ∀ g ∈ F, ∀ x ∈ g, ∀ y ∈ g, x ≠ y → 10*(D+1) ≤ (Lift.common R Z x y).card) :
    ∃ B' ⊆ B, ∃ U ⊆ R, cost ((B \ B') ∪ U) ≤ 4*X.card ∧
      (∀ x ∈ X, deg U x ≤ D) ∧ ∀ g ∈ F, ∀ w ∉ X, (Thin.nb B' w g).card ≤ 1 := by
  obtain ⟨B',U,h⟩ := wedge_cleanup_accounted dis union offZ clear sep cap big common
  exact ⟨B',h.body,U,h.reserve,h.price,fun x hx ↦
    (h.load x hx).trans ((deg_mono Finset.sdiff_subset x).trans (cap x hx)),h.thin⟩

/-- The `Frame` interface supplies every cleanup input directly. -/
theorem Grouped.wedge_cleanup {S : VS} {E : ES} {q A : ℝ} {W : Window S E q} (G : Grouped W A) :
    ∃ B' U, Wedge.Cleanup G.body G.reserve G.groups (G.groups.biUnion id) G.Z B' U :=
  wedge_cleanup_accounted G.disjoint_groups rfl (Finset.disjoint_left.mpr fun _ hx ↦ (Finset.mem_sdiff.mp (G.locations hx)).2)
    G.cleared G.separated G.bounded G.big G.compatible

end EG
