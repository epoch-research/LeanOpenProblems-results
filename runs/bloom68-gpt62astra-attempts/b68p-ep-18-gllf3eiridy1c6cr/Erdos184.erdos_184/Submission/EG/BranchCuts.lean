import Submission.EG.BufferPotential
import Submission.EG.BufferCuts
import Submission.EG.ScreenStars
import Submission.EG.RobustTools

/-! # Splitting and routing estimates for branch sets

A split increases the sum of the truncated degree deficits by at most twice the
number of crossing edges. Unlike the boundary exceptions, these edges are not
removed from the physical graph. -/
namespace EG.Branch
open Finset

theorem nbr_sub {E F : Ed} {S T : Vs} (he : E ⊆ F) (hs : S ⊆ T) (x : ℕ) :
    nbr E S x ⊆ nbr F T x := fun _ hy =>
  mem_filter.mpr ⟨hs (mem_filter.mp hy).1,he (mem_filter.mp hy).2⟩

theorem cross_swap (E : Ed) (S T : Vs) : cross E S T = cross E T S := by
  ext e
  induction e using Sym2.inductionOn with | _ x y => simp only [adj_cross]; tauto

theorem nbr_card_split (E : Ed) (x : ℕ) {S T P : Vs} (hd : Disjoint S T) (hu : S ∪ T = P) :
    (nbr E S x).card + (nbr E T x).card = (nbr E P x).card := by
  subst P
  rw [nbr, nbr, nbr, filter_union, card_union_of_disjoint]
  exact hd.mono (filter_subset ..) (filter_subset ..)

/-- The half-order formulation includes all nontrivial cuts up to reversal. -/
def CutWidth (P : Vs) (E : Ed) (h : ℕ) : Prop :=
  ∀ S ⊆ P, 0 < S.card → 2*S.card ≤ P.card → h*S.card ≤ (cross E S (P \ S)).card

noncomputable def deficit (E : Ed) (P : Vs) (t : ℕ) : ℕ :=
  ∑ x ∈ P, (2*t - (nbr E P x).card)

private theorem deficit_side (E : Ed) {S T P : Vs} (t : ℕ) (hd : Disjoint S T) (hu : S ∪ T = P) :
    deficit E S t ≤ (∑ x ∈ S, (2*t - (nbr E P x).card)) + (cross E S T).card := by
  rw [Screen.card_cross_eq_sum E hd, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by have := nbr_card_split E x hd hu; omega

theorem deficit_split (E : Ed) {S T P : Vs} (t : ℕ) (hd : Disjoint S T) (hu : S ∪ T = P) :
    deficit E S t + deficit E T t ≤ deficit E P t + 2*(cross E S T).card := by
  have hs := deficit_side E t hd hu
  have ht := deficit_side E t hd.symm ((union_comm ..).trans hu)
  rw [cross_swap E T S] at ht
  have he : deficit E P t = (∑ x ∈ S, (2*t - (nbr E P x).card)) +
      ∑ x ∈ T, (2*t - (nbr E P x).card) := by
    unfold deficit; conv_lhs => arg 1; rw [← hu]
    rw [sum_union hd]
  omega

theorem deficit_small (E : Ed) {P : Vs} {t : ℕ} (hp : P.card ≤ t) : t*P.card ≤ deficit E P t := by
  calc
    _ = ∑ _x ∈ P, t := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun x _ => by
      have := (card_le_card (show nbr E P x ⊆ P from filter_subset ..)).trans hp
      omega

theorem deficit_good (E : Ed) {P G : Vs} {t : ℕ} (hG : G ⊆ P)
    (hl : ∀ x ∈ G, 2*t ≤ (nbr E P x).card) : deficit E P t ≤ 2*t*(P \ G).card := by
  rw [deficit, ← sum_sdiff hG]
  have hz : (∑ x ∈ G, (2*t - (nbr E P x).card)) = 0 :=
    sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le (hl x hx)
  rw [hz, Nat.add_zero]
  calc
    _ ≤ ∑ _x ∈ P \ G, 2*t := sum_le_sum fun _ _ => Nat.sub_le ..
    _ = _ := by simp [Nat.mul_comm]

/-- Positive cut width inside a graph made only of own-color edges forces a
whole part to have one color (including when the part is a singleton). -/
theorem CutWidth.same_color {K : Type*} {P : Vs} {E : Ed} {h : ℕ} (hw : CutWidth P E h)
    (hh : 0 < h) (c : ℕ → K) (he : ∀ x y, s(x,y) ∈ E → c x = c y) :
    ∀ x ∈ P, ∀ y ∈ P, c x = c y := by
  classical
  intro x hx y hy
  by_contra hne
  let S := P.filter fun z => c z = c x
  let T := P \ S
  have hS : S ⊆ P := filter_subset ..
  have hT : T ⊆ P := sdiff_subset
  have hs : 0 < S.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have ht : 0 < T.card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => hne (mem_filter.mp h).2.symm⟩⟩
  have hc := card_sdiff_add_card_eq_card hS
  change T.card + S.card = P.card at hc
  have hz : cross E S T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e hm
    obtain ⟨hed,a,ha,b,hb,rfl⟩ := mem_filter.mp hm
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hT hb,(he a b hed).symm.trans (mem_filter.mp ha).2⟩)
  by_cases hhalf : 2*S.card ≤ P.card
  · have h := hw S hS hs hhalf
    change _ ≤ (cross E S T).card at h
    rw [hz,card_empty] at h; exact (Nat.mul_pos hh hs).not_ge h
  · have h := hw T hT ht (by omega)
    rw [show P \ T = S from Finset.sdiff_sdiff_eq_self hS, cross_swap, hz,card_empty] at h
    exact (Nat.mul_pos hh ht).not_ge h

/-- At most `w*b` edges per forbidden vertex can be lost. Group routing may
use all the edges of `J` inside the group, not just the selector edges. -/
theorem CutWidth.robust_inside {P : Vs} {E J : Ed} {w b : ℕ} (hw : CutWidth P E (2*w))
    (hE : E ⊆ J) (hc : ∀ z ∈ P, (nbr E P z).card ≤ w*b) : Robust P (inside J P) b w := by
  intro S hS hs hhalf Z hZ hz
  let T := P \ (S ∪ Z)
  have hT : T ⊆ P := sdiff_subset
  have hd : Disjoint Z S := disjoint_left.mpr fun _ hm => (mem_sdiff.mp (hZ hm)).2
  have hcut := hw S hS hs hhalf
  have hsub : cross E S (P \ S) ⊆ cross E S T ∪ cross E Z S := by
    intro e he
    obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp he
    by_cases h : y ∈ Z
    · exact mem_union_right _ (adj_cross.mpr ⟨he,.inr ⟨h,hx⟩⟩)
    · exact mem_union_left _ (adj_cross.mpr ⟨he,.inl ⟨hx,mem_sdiff.mpr
        ⟨(mem_sdiff.mp hy).1,fun hm => (mem_union.mp hm).elim (mem_sdiff.mp hy).2 h⟩⟩⟩)
  have hbad : (cross E Z S).card ≤ w*(b*Z.card) := calc
    _ = _ := Screen.card_cross_eq_sum E hd
    _ ≤ ∑ _z ∈ Z, w*b := sum_le_sum fun z hm =>
      (card_le_card (nbr_sub Subset.rfl hS z)).trans (hc z (mem_sdiff.mp (hZ hm)).1)
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]
  have h := hcut.trans ((card_le_card hsub).trans (card_union_le ..))
  have hb := hbad.trans (Nat.mul_le_mul_left w hz.le)
  rw [Buffer.cross_induced hS hT]
  exact (show w*S.card ≤ (cross E S T).card by rw [Nat.mul_assoc] at h; omega).trans
    (card_le_card (cross_mono hE Subset.rfl Subset.rfl))

end EG.Branch
