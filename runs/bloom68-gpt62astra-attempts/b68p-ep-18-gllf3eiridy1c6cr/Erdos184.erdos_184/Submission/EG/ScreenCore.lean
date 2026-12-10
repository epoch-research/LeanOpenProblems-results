import Submission.EG.ScreenStars
import Submission.EG.RobustTools

/-! # Robustness after adjoining private fans

For a test with many hub vertices, count surviving private fan ends. Otherwise
use the original robust graph, reversing the cut if the core part of the test
exceeds half the original order.
-/

namespace EG.Screen
open Finset

/-- A private end is spoiled only if it lies in the core part of the test or
in the forbidden set. Count the rest on the cut, not merely as incidences. -/
private theorem fan_cut {Q Y W : Vs} {T : Ed} {t : ℕ} (f : ℕ → Vs)
    (hd : Disjoint Q Y) (hW : W ⊆ Y) (hf : ∀ y ∈ Y, f y ⊆ nbr T Q y)
    (hc : ∀ y ∈ Y, (f y).card = t) (hp : (Y : Set ℕ).PairwiseDisjoint f) (S Z : Vs) :
    t*W.card ≤ (cross T W (Q \ (S ∪ Z))).card + (S ∩ Q).card + Z.card := by
  let P := W.biUnion f
  let B := (S ∩ Q) ∪ Z
  let C := Q \ (S ∪ Z)
  have hP : P.card = t*W.card := calc
    _ = ∑ y ∈ W, (f y).card := card_biUnion (fun i hi j hj h => hp (hW hi) (hW hj) h)
    _ = ∑ _y ∈ W, t := sum_congr rfl fun y hy => hc y (hW hy)
    _ = _ := by simp [Nat.mul_comm]
  have hsub : P \ B ⊆ W.biUnion (nbr T C) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    obtain ⟨hxQ,he⟩ := mem_filter.mp (hf y (hW hy) hxy)
    refine mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxQ,?_⟩,he⟩⟩
    intro h
    rcases mem_union.mp h with hs | hz
    · exact hn (mem_union_left _ (mem_inter.mpr ⟨hs,hxQ⟩))
    · exact hn (mem_union_right _ hz)
  have hcut : (P \ B).card ≤ (cross T W C).card := calc
    _ ≤ (W.biUnion (nbr T C)).card := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ = _ := (card_cross_eq_sum T (hd.symm.mono hW sdiff_subset)).symm
  calc
    _ = P.card := hP.symm
    _ ≤ (P \ B).card + B.card := card_le_card_sdiff_add_card
    _ ≤ (cross T W C).card + ((S ∩ Q).card + Z.card) := Nat.add_le_add hcut (card_union_le ..)
    _ = _ := (Nat.add_assoc ..).symm

/-- The core union need not have disjoint vertex support from the outside
problem. Only the protected edges, including the fans, occur in this proof. -/
theorem robust_with_fans {Q Y : Vs} {K T : Ed} {b s width : ℕ} (hd : Disjoint Q Y)
    (hY : 10000*Y.card ≤ Q.card) (hr : Robust Q K b width)
    (hb : 0 < b) (hs : 0 < s) (hw : 2*s ≤ width) (f : ℕ → Vs)
    (hf : ∀ y ∈ Y, f y ⊆ nbr T Q y) (hc : ∀ y ∈ Y, (f y).card = 10*s)
    (hp : (Y : Set ℕ).PairwiseDisjoint f) : Robust (Q ∪ Y) (K ∪ T) (8*b) s := by
  intro S hS hk hhalf Z hZ hz
  let U := S ∩ Q
  let W := S ∩ Y
  let F := Z ∩ Q
  let C := Q \ (S ∪ Z)
  let O := (Q ∪ Y) \ (S ∪ Z)
  have parts : U ∪ W = S := (inter_union_distrib_left S Q Y).symm.trans (inter_eq_left.mpr hS)
  have hkparts : S.card = U.card + W.card := (congrArg card parts.symm).trans
    (card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right))
  have hhalf' := hhalf.trans (card_union_le Q Y)
  have hCO : C ⊆ O := Finset.sdiff_subset_sdiff_left _ subset_union_left
  rw [Nat.mul_assoc] at hz
  have hzle := Nat.le_mul_of_pos_left Z.card hb
  have hFle : b*F.card ≤ b*Z.card := Nat.mul_le_mul_left _ (card_le_card inter_subset_left)
  have pay {k : ℕ} (h : S.card ≤ 2*k) : s*S.card ≤ width*k := calc
    _ ≤ s*(2*k) := Nat.mul_le_mul_left _ h
    _ = (2*s)*k := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hw
  by_cases hm : U.card ≤ W.card
  · -- At least half of S consists of hubs.
    have hfan : 10*(s*W.card) ≤ (cross T W C).card + U.card + Z.card := by
      simpa only [Nat.mul_assoc] using fan_cut (W := W) f hd inter_subset_right hf hc hp S Z
    have hscale : s*S.card ≤ 2*(s*W.card) := by
      simpa only [Nat.mul_left_comm s 2] using
        Nat.mul_le_mul_left s (show S.card ≤ 2*W.card by omega)
    have := Nat.le_mul_of_pos_left W.card hs
    apply le_trans (show s*S.card ≤ (cross T W C).card by omega)
    exact card_le_card (cross_mono subset_union_right inter_subset_left hCO)
  by_cases hsmall : 2*U.card ≤ Q.card
  · -- Use the test on S ∩ Q in its original direction.
    have hF : F ⊆ Q \ U := by
      intro z hz
      obtain ⟨hzZ,hzQ⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨hzQ,fun hu => (mem_sdiff.mp (hZ hzZ)).2 (mem_inter.mp hu).1⟩
    have heq : Q \ (U ∪ F) = C := by
      ext; simp only [U,F,C,mem_sdiff,mem_union,mem_inter]; tauto
    have h := hr U inter_subset_right (by omega) hsmall F hF (by omega)
    rw [heq] at h
    exact (pay (by omega : S.card ≤ 2*U.card)).trans (h.trans
      (card_le_card (cross_mono subset_union_left inter_subset_left hCO)))
  · -- Reverse the test: C = Q \ (S ∪ Z) is small enough, but still at least |S|/2.
    have hCU : C ⊆ Q \ U := by
      intro x hx
      obtain ⟨hxQ,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hxQ,fun hu => hn (mem_union_left _ (mem_inter.mp hu).1)⟩
    have hupper : C.card + U.card ≤ Q.card :=
      (Nat.add_le_add_right (card_le_card hCU) _).trans_eq (card_sdiff_add_card_eq_card inter_subset_right)
    have hlow : Q.card ≤ C.card + (S.card + Z.card) :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le S Z) C.card)
    have hlarge : S.card ≤ 2*C.card := by omega
    have hF : F ⊆ Q \ C := by
      intro z hz
      obtain ⟨hzZ,hzQ⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨hzQ,fun h => (mem_sdiff.mp h).2 (mem_union_right _ hzZ)⟩
    have hrev : Q \ (C ∪ F) ⊆ S := by
      intro x hx
      obtain ⟨hxQ,hn⟩ := mem_sdiff.mp hx
      by_contra hxs
      by_cases hxz : x ∈ Z
      · exact hn (mem_union_right _ (mem_inter.mpr ⟨hxz,hxQ⟩))
      · exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hxQ,fun h => (mem_union.mp h).elim hxs hxz⟩))
    have h := hr C sdiff_subset (by omega) (by omega) F hF (by omega)
    have hflip : cross (K ∪ T) O S = cross (K ∪ T) S O := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y => rw [adj_cross,adj_cross]; tauto
    exact (pay hlarge).trans (h.trans ((card_le_card (cross_mono subset_union_left hCO hrev)).trans_eq
      (congrArg card hflip)))

end EG.Screen
