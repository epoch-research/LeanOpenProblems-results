import Submission.Proof.Work.HamSweep
import Submission.Proof.Work.HamEvent
import Submission.Proof.Work.HamSwap
import Submission.Proof.Work.HamPerturb
import Submission.Proof.Work.HamPartition

/-! # Discrete homogeneous ham-sandwich theorem via parity of median frames -/

namespace HamCut
open Finset

/-- Replacing any one odd color by a new singleton preserves the parity of the count. -/
theorem odd_swap {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Fin m → Finset α) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (v : α → Coeff m) (hv : GenPos v) (c : Fin m) (hc : Odd (A c).card)
    (r : α) (hr : ∀ i, r ∉ A i) :
    frameCount A v = frameCount (fun i => if i = c then {r} else A i) v := by
  classical
  let J := {i : Fin m // i ≠ c}
  let A₀ := fun j : J => A j.val
  have hd₀ : Pairwise (fun i j => Disjoint (A₀ i) (A₀ j)) := fun _ _ hne =>
    hd (fun h => hne (Subtype.ext h))
  have hm : m = Fintype.card J + 1 := by
    have hcm := c.isLt
    simp [J]
    omega
  apply frameCount_swap A v c r (fun i S => tilt A₀ i (A c) r (nsign v S))
  intro p
  exact row_sum v hv hm A₀ hd₀ _ hc (fun i => hd i.property.symm) r (hr c) (fun i => hr i.val) p
    (pencil_jump_sum v hv (labels p) (by rw [labels_card hd₀ p]; exact hm.symm)
      (wallMask A₀ (A c) r) (wallMask_neg A₀ (A c) r))

/-- In a family consisting of singletons, the only frame balances all classes. -/
theorem count_singletons {m : ℕ} {α : Type*} [Fintype α]
    (q : Fin m → α) (v : α → Coeff m) :
    frameCount (fun i => {q i}) v = 1 := by
  classical
  let A := fun i => ({q i} : Finset α)
  let p₀ : ChoiceFrame A := fun i => ⟨q i, mem_singleton_self _⟩
  have huniq (p : ChoiceFrame A) : p = p₀ := funext fun i => Subtype.ext (mem_singleton.mp (p i).property)
  have hlabels : (labels p₀).card ≤ m := by
    simpa [labels] using (card_image_le (f := fun i => (p₀ i).val) (s := univ))
  have hbal : Bl A (nsign v (labels p₀)) := by
    intro i
    have hnorm := (normal_spec v hlabels).2 _ (labels_mem (p := p₀) i)
    simp [A, imb, nsign, sg, (show dotH (v (q i)) (normal v (labels p₀)) = 0 from hnorm)]
  change frameCount A v = 1
  let : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a=b)
  unfold frameCount
  calc
    _ = bit (Bl A (nsign v (labels p₀))) := by
      apply sum_eq_single p₀
      · exact fun p _ hn => (hn (huniq p)).elim
      · intro hn; exfalso; apply hn; apply @mem_univ
    _ = _ := by simp only [bit, if_pos hbal]

/-- General-position odd families with fresh auxiliary reference vectors admit an odd number
of balancing frames. The label sums need not be full rank themselves. -/
theorem frameCount_eq_one {m : ℕ} {α : Type*} [Fintype α]
    (A : Fin m → Finset α) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ho : ∀ i, Odd (A i).card) (q : Fin m → α) (hq : Function.Injective q)
    (hfresh : ∀ i j, q i ∉ A j) (v : α → Coeff m) (hv : GenPos v) :
    frameCount A v = 1 := by
  classical
  let C (T : Finset (Fin m)) (i : Fin m) := if i ∈ T then {q i} else A i
  have hfun : ∀ T, frameCount A v = frameCount (C T) v := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [C]
    | @insert c T hnot ih =>
      have hdT : Pairwise (fun i j => Disjoint (C T i) (C T j)) := by
        intro i j hij
        dsimp [C]; split_ifs with hi hj hj
        · simpa using fun he => hij (hq he)
        · simpa using hfresh i j
        · simpa using hfresh j i
        · exact hd hij
      have hfT (i) : q c ∉ C T i := by
        dsimp [C]; split_ifs with hi
        · simpa only [mem_singleton] using (show q c ≠ q i from fun he => hnot (hq he ▸ hi))
        · exact hfresh c i
      have hnT : Odd (C T c).card := by simpa [C, hnot] using ho c
      have hswap := odd_swap (C T) hdT v hv c hnT (q c) hfT
      convert! ih.trans hswap using 2
      ext i x
      by_cases hx : i = c <;> simp [C, hx]
  simpa [C] using (hfun univ).trans (by simpa [C] using count_singletons q v)

private lemma sum_sg_eq {α : Type*} (S : Finset α) (g : α → ℝ) :
    ∑ a ∈ S, sg (g a) = ((S.filter (fun a => 0 < g a)).card : ℤ) -
      ((S.filter (fun a => g a < 0)).card : ℤ) := by
  classical
  simp_rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro a _
  rcases lt_trichotomy (g a) 0 with h|h|h
  · simp [sg, h, h.not_gt]
  · simp [sg, h]
  · simp [sg, h, h.not_gt]

private lemma strict_sides_le {α : Type*} (S : Finset α) (g : α → ℝ)
    (h : ∑ a ∈ S, sg (g a) = 0) :
    2 * (S.filter fun a => g a < 0).card ≤ S.card ∧
    2 * (S.filter fun a => 0 < g a).card ≤ S.card := by
  classical
  rw [sum_sg_eq] at h
  suffices (S.filter (fun a => g a < 0)).card + (S.filter (fun a => 0 < g a)).card ≤ S.card by omega
  have hd : Disjoint (S.filter (fun a => g a < 0)) (S.filter (fun a => 0 < g a)) :=
    disjoint_left.mpr fun x hx hx' => not_lt_of_gt (mem_filter.mp hx').2 (mem_filter.mp hx).2
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem genPos_sandwich {m : ℕ} {α : Type*} [Fintype α] (col : α → Fin m)
    (ho : ∀ i : Fin m, Odd (univ.filter fun a => col a = i).card)
    (v : (α ⊕ Fin m) → Coeff m) (hv : GenPos v) :
    ∃ h : Coeff m, h ≠ 0 ∧ Balanced col (v ∘ Sum.inl) h := by
  classical
  let A₀ (i : Fin m) := univ.filter fun a => col a = i
  let e : α ↪ (α ⊕ Fin m) := Function.Embedding.inl
  let A (i) := (A₀ i).map e
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rw [show Disjoint (A i) (A j) ↔ Disjoint (A₀ i) (A₀ j) from disjoint_map e]
    refine disjoint_left.mpr ?_
    intro a h₁ h₂
    exact hij ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfresh (i j) : Sum.inr i ∉ A j := by simp [A, e, Function.Embedding.inl]
  have hone : frameCount A v = 1 := frameCount_eq_one A hd (by simpa [A] using ho)
    Sum.inr Sum.inr_injective hfresh v hv
  have he : ∃ p : ChoiceFrame A, Bl A (nsign v (labels p)) := by
    by_contra! h
    have hzero : frameCount A v = 0 := by unfold frameCount; exact sum_eq_zero (fun p _ => by simp [bit, h p])
    exact zero_ne_one (hzero.symm.trans hone)
  obtain ⟨p,hp⟩ := he
  refine ⟨normal v (labels p), (normal_spec _ (by simp [labels_card hd p])).1, ?_⟩
  intro i
  let g (a : α) := dotH (v (Sum.inl a)) (normal v (labels p))
  have hsg : ∑ a ∈ A₀ i, sg (g a) = 0 := by
    simpa [imb, A, nsign, g, e] using hp i
  simpa only [A₀, g, filter_filter, Function.comp_apply] using strict_sides_le (A₀ i) g hsg

/-- The homogeneous discrete ham-sandwich theorem, with no genericity on the input vectors. -/
theorem sandwich {m : ℕ} {α : Type*} [Fintype α] (col : α → Fin m) (v : α → Coeff m) :
    ∃ h : Coeff m, h ≠ 0 ∧ Balanced col v h :=
  exists_balanced_of_gp col v (fun _ _ cb hodd w hw => genPos_sandwich cb hodd w hw)

theorem sandwichOracle.{u} : Partition.SandwichOracle.{u} := fun _ _ _ col v => sandwich col v
end HamCut
