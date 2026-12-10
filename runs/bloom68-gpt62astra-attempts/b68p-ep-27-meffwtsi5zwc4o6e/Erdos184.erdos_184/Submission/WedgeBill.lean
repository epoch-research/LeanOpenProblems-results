import Submission.WedgeRows
import Submission.WedgeCycle

/-! Collect the paid chunks. An account compares reserve degree to the degree
of the *already spent* body, so each subsequent chunk still has fresh links. -/
namespace EG.Wedge

structure Bill (B R : ES) (G X Z : VS) (K U : ES) (n : ℕ) : Prop where
  body : K ⊆ B
  reserve : U ⊆ R
  spokes : Spokes G Z U
  load : ∀ x ∈ X, deg U x ≤ deg K x
  price : cost (K ∪ U) ≤ n

namespace Bill

lemma empty (B R : ES) (G X Z : VS) : Bill B R G X Z ∅ ∅ 0 :=
  ⟨by simp, by simp, by simp [Spokes], by simp, by simp⟩

lemma mono {B A R K U : ES} {G H X Z : VS} {n : ℕ} (h : Bill B R G X Z K U n)
    (sb : B ⊆ A) (sg : G ⊆ H) : Bill A R H X Z K U n :=
  { h with body := h.body.trans sb, spokes := h.spokes.mono sg }

lemma add {B R K L U V : ES} {G X Z : VS} {n m : ℕ}
    (h : Bill B R G X Z K U n) (k : Bill B R G X Z L V m)
    (sep : Disjoint B R) (bodyDis : Disjoint K L) (spokeDis : Disjoint U V) :
    Bill B R G X Z (K ∪ L) (U ∪ V) (n+m) := by
  refine ⟨Finset.union_subset h.body k.body, Finset.union_subset h.reserve k.reserve,
    h.spokes.union k.spokes, ?_, ?_⟩
  · intro x hx; rw [Lift.deg_add bodyDis, Lift.deg_add spokeDis]
    exact Nat.add_le_add (h.load _ hx) (k.load _ hx)
  · have hd : Disjoint (K ∪ U) (L ∪ V) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨bodyDis, sep.mono h.body k.reserve⟩, sep.symm.mono h.reserve k.body, spokeDis⟩
    rw [show K ∪ L ∪ (U ∪ V) = K ∪ U ∪ (L ∪ V) by ac_rfl]
    exact (cost_union hd).trans (Nat.add_le_add h.price k.price)

end Bill

private lemma rowApart {T : Finset Fork} {f : Fork → ℕ}
    (apart : (T : Set Fork).PairwiseDisjoint Fork.body) {i j : ℕ} (ne : i ≠ j) :
    Disjoint (bodies (row T f i)) (bodies (row T f j)) := by
  apply (Finset.disjoint_biUnion_left ..).mpr; intro a ha
  apply (Finset.disjoint_biUnion_right ..).mpr; intro b hb
  obtain ⟨ha, ai⟩ := Finset.mem_filter.mp ha; obtain ⟨hb, bj⟩ := Finset.mem_filter.mp hb
  exact apart ha hb (fun eq ↦ ne (ai.symm.trans ((congrArg f eq).trans bj)))

private lemma payRows {B R : ES} {g X Z : VS} {D : ℕ} (hg : g ⊆ X) (offZ : Disjoint X Z)
    (clear : Disjoint (verts B) Z) (sep : Disjoint B R) (cap : ∀ x ∈ g, deg B x ≤ D)
    (common : ∀ x ∈ g, ∀ y ∈ g, x ≠ y → 10*(D+1) ≤ (Lift.common R Z x y).card)
    {T : Finset Fork} (good : ∀ a ∈ T, a.Good B X g) (apart : (T : Set Fork).PairwiseDisjoint Fork.body)
    {f : Fork → ℕ} (rows : ∀ i, (row T f i).card ≤ D+1 ∧ (↑(row T f i) : Set Fork).PairwiseDisjoint Fork.sites)
    (J : Finset ℕ) : ∃ U, Bill B R g X Z (J.biUnion fun i ↦ bodies (row T f i)) U J.card := by
  induction J using Finset.induction_on with
  | empty => exact ⟨∅, by simpa using Bill.empty B R g X Z⟩
  | @insert i J fresh ih =>
    obtain ⟨V, old⟩ := ih
    have allowed := canLink (fun x hx ↦ (old.load x (hg hx)).trans ((deg_mono old.body x).trans (cap x hx))) common
    have goodRow (a) (ha : a ∈ row T f i) := good a (Finset.mem_filter.mp ha).1
    obtain ⟨U,hU,sp,load,price⟩ := chunk hg offZ clear sep allowed _ goodRow (rows i).2 (rows i).1
    have cur : Bill B R g X Z (bodies (row T f i)) U 1 :=
      ⟨Finset.biUnion_subset.mpr (fun a ha ↦ (goodRow a ha).sub), hU.trans Finset.sdiff_subset, sp, load, price⟩
    have hd : Disjoint (bodies (row T f i)) (J.biUnion fun j ↦ bodies (row T f j)) :=
      (Finset.disjoint_biUnion_right ..).mpr fun j hj ↦ rowApart apart (fun eq ↦ fresh (eq ▸ hj))
    have sum := cur.add old sep hd (Finset.sdiff_disjoint.mono_left hU)
    exact ⟨_, by simpa only [Finset.biUnion_insert, Finset.card_insert_of_notMem fresh, Nat.add_comm 1] using sum⟩

/-- One group, retaining the physical wedges and their pairwise disjointness. -/
lemma oneGroup {B R : ES} {X Z g : VS} {D : ℕ} (hg : g ⊆ X) (offZ : Disjoint X Z)
    (clear : Disjoint (verts B) Z) (sep : Disjoint B R) (cap : ∀ x ∈ g, deg B x ≤ D)
    (big : D < g.card) (common : ∀ x ∈ g, ∀ y ∈ g, x ≠ y → 10*(D+1) ≤ (Lift.common R Z x y).card) :
    ∃ T : Finset Fork, ∃ U : ES, (∀ a ∈ T, a.Good B X g) ∧ (T : Set Fork).PairwiseDisjoint Fork.body ∧
      Bill B R g X Z (bodies T) U (4*g.card) ∧ ∀ w ∉ X, (Thin.nb (B \ bodies T) w g).card ≤ 1 := by
  obtain ⟨T, good, apart, thin⟩ := pairUp B X g
  obtain ⟨f, hf, rows⟩ := colorRows hg cap T good apart
  obtain ⟨U,bill⟩ := payRows hg offZ clear sep cap common good apart rows (Finset.range (g.card+2*D+1))
  have cov : (Finset.range (g.card+2*D+1)).biUnion (row T f) = T :=
    Finset.biUnion_filter_eq_of_maps_to fun a ha ↦ Finset.mem_range.mpr (hf a ha)
  have eqn := congrArg bodies cov
  simp only [bodies, Finset.biUnion_biUnion] at eqn
  rw [eqn, Finset.card_range] at bill
  exact ⟨T,U,good,apart,{ bill with price := bill.price.trans (by omega) },thin⟩

end EG.Wedge
