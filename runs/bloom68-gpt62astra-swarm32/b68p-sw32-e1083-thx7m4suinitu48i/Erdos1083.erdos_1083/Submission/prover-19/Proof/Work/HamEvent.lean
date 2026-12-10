import Submission.Proof.Work.HamModel

/-!
# Events in a row of the pencil sweep

The wall mask compares the majority sign of the last color with the reference
sign, subject to balance of the fixed colors. Its jump at a wall depends on
whether the extra label belongs to the last color, is the reference, or belongs
to one of the fixed colors. We sum these contributions in `ZMod 2`.
-/

namespace HamCut

open Finset

variable {α γ : Type*}

/-- Reversing all signs preserves both fixed-color balance and the disagreement
between the last-color majority and the reference. -/
theorem wallMask_neg (A : γ → Finset α) (B : Finset α) (r : α) (s : α → ℤ) :
    wallMask A B r (-s) = wallMask A B r s := by
  simp [wallMask, Bl, Opp, imb, Finset.sum_neg_distrib]

private lemma bit_pair (C P Q : Prop) :
    bit (C ∧ P) + bit (C ∧ Q) = bit (C ∧ ((P ∧ ¬Q) ∨ (¬P ∧ Q))) := by
  classical
  by_cases hc : C <;> by_cases hp : P <;> by_cases hq : Q <;>
    simp [bit, hc, hp, hq, CharTwo.add_self_eq_zero]

/-- On a set of nonzero signs, imbalance has the parity of cardinality. -/
private lemma imb_parity (T : Finset α) (s : α → ℤ) (h : ∀ x ∈ T, s x = -1 ∨ s x = 1) :
    imb T s % 2 = (T.card : ℤ) % 2 := by
  have he (x : α) (hx : x ∈ T) : s x ≡ 1 [ZMOD 2] := by
    rcases h x hx with h' | h' <;> norm_num [Int.ModEq, h']
  simpa [imb, Int.ModEq] using Int.ModEq.sum he

private lemma imb_erase_zero [DecidableEq α] {T : Finset α} {s : α → ℤ} {z : α}
    (hz : z ∈ T) (h0 : s z = 0) : imb (T.erase z) s = imb T s := by
  simpa only [imb, h0, add_zero] using sum_erase_add T s hz

private lemma imb_update_zero [DecidableEq α] {T : Finset α} {s : α → ℤ} {z : α}
    (hz : z ∈ T) (h0 : s z = 0) (k : ℤ) : imb T (Function.update s z k) = k + imb T s := by
  calc
    _ = k + imb (T.erase z) s := by simp only [imb, sum_update_of_mem hz, sdiff_singleton_eq_erase]
    _ = _ := by rw [imb_erase_zero hz h0]

private lemma imb_update_miss [DecidableEq α] {T : Finset α} {z : α} (hz : z ∉ T)
    (s : α → ℤ) (k : ℤ) : imb T (Function.update s z k) = imb T s :=
  sum_update_of_notMem hz s k

private lemma bl_update_miss [DecidableEq α] {A : γ → Finset α} {z : α} (hz : ∀ i, z ∉ A i)
    (s : α → ℤ) (k : ℤ) : Bl A (Function.update s z k) ↔ Bl A s := by
  simp only [Bl, imb_update_miss (hz _)]

private lemma opp_update_miss [DecidableEq α] {B : Finset α} {r z : α}
    (hz : z ∉ B) (hrz : r ≠ z) (s : α → ℤ) (k : ℤ) :
    Opp B r (Function.update s z k) ↔ Opp B r s := by
  simp only [Opp, imb_update_miss hz, Function.update_of_ne hrz]

/-- At a last-color wall, the two majority tests differ precisely at a tie. -/
private lemma jump_last {A : γ → Finset α} {B : Finset α} {r z : α} {s : α → ℤ}
    (hzA : ∀ i, z ∉ A i) (hzB : z ∈ B) (hrz : r ≠ z) (h0 : s z = 0)
    (hr : s r = -1 ∨ s r = 1) (he : imb B s % 2 = 0) :
    jump (wallMask A B r) s z = bit (Bl A s ∧ imb B s = 0) := by
  classical
  simp only [jump, wallMask, bl_update_miss hzA, Opp, imb_update_zero hzB h0,
    Function.update_of_ne hrz, bit_pair]
  have htest : (((-1 + imb B s) * s r < 0 ∧ ¬(1 + imb B s) * s r < 0) ∨
      (¬(-1 + imb B s) * s r < 0 ∧ (1 + imb B s) * s r < 0)) ↔ imb B s = 0 := by
    rcases hr with h | h <;> simp only [h, mul_neg_one, mul_one] <;> omega
  rw [htest]

/-- Moving the reference across a nonzero last-color majority toggles disagreement. -/
private lemma jump_ref {A : γ → Finset α} {B : Finset α} {r : α} {s : α → ℤ}
    (hrA : ∀ i, r ∉ A i) (hrB : r ∉ B) (hne : imb B s ≠ 0) :
    jump (wallMask A B r) s r = bit (Bl A s) := by
  classical
  simp only [jump, wallMask, bl_update_miss hrA, Opp, imb_update_miss hrB,
    Function.update_self, mul_neg_one, mul_one, bit_pair]
  have htest : (-imb B s < 0 ∧ ¬imb B s < 0) ∨ (¬-imb B s < 0 ∧ imb B s < 0) := by omega
  simp only [htest, and_true]

private lemma bl_update_fixed [DecidableEq α] {A : γ → Finset α} {i : γ} {z : α} {s : α → ℤ}
    (hi : z ∈ A i) (hj : ∀ j, j ≠ i → z ∉ A j) (h0 : s z = 0) (k : ℤ) :
    Bl A (Function.update s z k) ↔
      (∀ j, j ≠ i → imb (A j) s = 0) ∧ k + imb (A i) s = 0 := by
  constructor
  · intro h
    exact ⟨fun j hji => (imb_update_miss (hj j hji) s k) ▸ h j,
      (imb_update_zero hi h0 k) ▸ h i⟩
  · rintro ⟨hrest, hi'⟩ j
    rcases eq_or_ne j i with rfl | hji
    · rwa [imb_update_zero hi h0]
    · rw [imb_update_miss (hj j hji)]; exact hrest j hji

/-- Only the selected fixed color changes imbalance; one of its two updates
balances it precisely when its imbalance at the wall is `±1`. -/
private lemma jump_fixed {A : γ → Finset α} {i : γ} {B : Finset α} {r z : α} {s : α → ℤ}
    (hi : z ∈ A i) (hj : ∀ j, j ≠ i → z ∉ A j) (hzB : z ∉ B) (hrz : r ≠ z) (h0 : s z = 0) :
    jump (wallMask A B r) s z = tilt A i B r s := by
  classical
  let C := (∀ j, j ≠ i → imb (A j) s = 0) ∧ Opp B r s
  have hmask (k : ℤ) : wallMask A B r (Function.update s z k) = bit (C ∧ k + imb (A i) s = 0) := by
    rw [wallMask, bl_update_fixed hi hj h0, opp_update_miss hzB hrz]
    exact congrArg bit <| propext (by dsimp only [C]; tauto)
  rw [jump, hmask, hmask, bit_pair]
  have htest : ((-1 + imb (A i) s = 0 ∧ ¬1 + imb (A i) s = 0) ∨
      (¬-1 + imb (A i) s = 0 ∧ 1 + imb (A i) s = 0)) ↔ |imb (A i) s| = 1 := by
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]; omega
  rw [htest, tilt]
  exact congrArg bit <| propext (by dsimp only [C]; tauto)

private lemma jump_elsewhere {A : γ → Finset α} {B : Finset α} {r z : α} (s : α → ℤ)
    (hzA : ∀ i, z ∉ A i) (hzB : z ∉ B) (hrz : r ≠ z) : jump (wallMask A B r) s z = 0 := by
  classical
  simp only [jump, wallMask, bl_update_miss hzA, opp_update_miss hzB hrz, CharTwo.add_self_eq_zero]

/-- Decompose the zero total jump in the row of `p` into last-color events,
the reference event, and the tilts of the fixed colors. The sweep identity is
an explicit hypothesis; only the last color is required to have odd size. -/
theorem row_sum [Fintype α] [Fintype γ] [DecidableEq α] {m : ℕ}
    (v : α → Coeff m) (hv : GenPos v) (hm : m = Fintype.card γ + 1)
    (A : γ → Finset α) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (B : Finset α) (hB : Odd B.card) (hBA : ∀ i, Disjoint B (A i))
    (r : α) (hrB : r ∉ B) (hrA : ∀ i, r ∉ A i) (p : ChoiceFrame A)
    (hsweep : ∑ z ∈ (univ \ labels p), jump (wallMask A B r) (nsign v (insert z (labels p))) z = 0) :
    (∑ z ∈ B, bit (Bl A (nsign v (insert z (labels p))) ∧ imb B (nsign v (insert z (labels p))) = 0)) +
      bit (Bl A (nsign v (insert r (labels p)))) +
      ∑ i, ∑ z ∈ (A i).erase (p i).val, tilt A i B r (nsign v (insert z (labels p))) = 0 := by
  classical
  let S := labels p
  let D (i : γ) := (A i).erase (p i).val
  let X (z : α) := nsign v (insert z S)
  let J (z : α) := jump (wallMask A B r) (X z) z
  change ∑ z ∈ univ \ S, J z = 0 at hsweep
  change (∑ z ∈ B, bit (Bl A (X z) ∧ imb B (X z) = 0)) + bit (Bl A (X r)) +
    ∑ i, ∑ z ∈ D i, tilt A i B r (X z) = 0

  have hmiss {x : α} (hx : ∀ i, x ∉ A i) : x ∉ S := by
    intro h
    obtain ⟨i, rfl⟩ := (mem_labels_iff p).mp h
    exact hx i (p i).property
  have hBA' {x : α} (hx : x ∈ B) (i : γ) : x ∉ A i := disjoint_left.mp (hBA i) hx
  have hrS := hmiss hrA
  have hDS (i : γ) {x : α} (hx : x ∈ D i) : x ∉ S := by
    obtain ⟨hne, hi⟩ := mem_erase.mp hx
    exact fun h => hne ((selected_iff_mem_labels hd p hi).mp h).symm

  -- Away from the row frame, adding one label gives a full frame. Its extra
  -- label has sign zero, and every label outside it has sign `±1`.
  have hcard {z : α} (hz : z ∉ S) : (insert z S).card = m := by
    rw [card_insert_of_notMem hz, show S.card = Fintype.card γ from labels_card hd p, hm]
  have hz0 {z : α} (hz : z ∉ S) : X z z = 0 := (nsign_zeros hv (hcard hz) z).2 (mem_insert_self z S)
  have hpm {z x : α} (hz : z ∉ S) (hxz : x ≠ z) (hx : x ∉ S) : X z x = -1 ∨ X z x = 1 := by
    have hn : X z x ≠ 0 := mt (nsign_zeros hv (hcard hz) x).1 (by simp [hxz, hx])
    have h : X z x = -1 ∨ X z x = 0 ∨ X z x = 1 := sg_cases _
    exact h.imp_right fun hh => hh.resolve_left hn

  have hlast (z : α) (hz : z ∈ B) : J z = bit (Bl A (X z) ∧ imb B (X z) = 0) := by
    have hzs := hmiss (hBA' hz)
    have hrz := (ne_of_mem_of_not_mem hz hrB).symm
    apply jump_last (hBA' hz) hz hrz (hz0 hzs) (hpm hzs hrz hrS)
    have hpar := imb_parity (B.erase z) (X z) fun x hx =>
      hpm hzs (mem_erase.mp hx).1 (hmiss (hBA' (mem_erase.mp hx).2))
    rw [imb_erase_zero hz (hz0 hzs)] at hpar
    have hc := card_erase_add_one hz
    obtain ⟨k, hk⟩ := hB
    omega
  have href : J r = bit (Bl A (X r)) := by
    apply jump_ref hrA hrB
    have hpar := imb_parity B (X r) fun x hx =>
      hpm hrS (ne_of_mem_of_not_mem hx hrB) (hmiss (hBA' hx))
    obtain ⟨k, hk⟩ := hB
    omega
  have hfixed (i : γ) (z : α) (hz : z ∈ D i) : J z = tilt A i B r (X z) := by
    have hi := (mem_erase.mp hz).2
    exact jump_fixed hi (fun j hji => disjoint_left.mp (hd hji.symm) hi)
      (disjoint_left.mp (hBA i).symm hi) (ne_of_mem_of_not_mem hi (hrA i)).symm (hz0 (hDS i hz))

  -- These are disjoint pieces of the complement of `S`, not necessarily a
  -- cover: labels outside all of them have zero jump.
  let U := univ.biUnion D
  have hU (z : α) : z ∈ U ↔ ∃ i, z ∈ D i := by simp [U]
  have hdD : (↑(univ : Finset γ) : Set γ).PairwiseDisjoint D := fun i _ j _ hij =>
    (hd hij).mono (erase_subset _ _) (erase_subset _ _)
  have hdis : Disjoint (insert r B) U := by
    refine disjoint_left.mpr fun z hz hu => ?_
    obtain ⟨i, hi⟩ := (hU z).mp hu
    rcases mem_insert.mp hz with rfl | hb
    · exact hrA i (mem_erase.mp hi).2
    · exact hBA' hb i (mem_erase.mp hi).2
  have hsub : insert r B ∪ U ⊆ univ \ S := by
    intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hz with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact hrS
      · exact hmiss (hBA' h)
    · obtain ⟨i, hi⟩ := (hU z).mp h
      exact hDS i hi
  have htotal : ∑ z ∈ insert r B ∪ U, J z = 0 := by
    refine (sum_subset hsub ?_).trans hsweep
    intro z hz hn
    have hrz : r ≠ z := by rintro rfl; exact hn (mem_union_left U (mem_insert_self r B))
    have hnb : z ∉ B := fun h => hn (mem_union_left U (mem_insert_of_mem h))
    apply jump_elsewhere (X z) _ hnb hrz
    intro i hi
    have hne : z ≠ (p i).val := (ne_of_mem_of_not_mem (labels_mem i) (mem_sdiff.mp hz).2).symm
    exact hn (mem_union_right _ ((hU _).2 ⟨i, mem_erase.mpr ⟨hne, hi⟩⟩))
  rw [sum_union hdis, sum_insert hrB, add_comm (J r), sum_biUnion hdD, sum_congr rfl hlast, href,
    sum_congr rfl (fun i _ => sum_congr rfl (hfixed i))] at htotal
  exact htotal

end HamCut
