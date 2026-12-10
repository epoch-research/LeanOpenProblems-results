import Submission.Admission

/-! Global lower count for paths with bounded short segments. -/
namespace Erdos571.Seq
open Finset Function
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {bound : ℕ → ℕ}

noncomputable def extSet (G : SimpleGraph V) (bound : ℕ → ℕ) (l off j : ℕ) : Finset (Word V l) := by
  classical exact (paths G l).filter (fun p => ∃ h : off+j≤l, sub p off j h ∈ heavy G bound j)

theorem le_sum_good_ext (k l : ℕ) :
    (paths G l).card ≤ (good G bound k l).card +
      ∑ i ∈ range (k+1) ×ˢ range (l+1), (extSet G bound l i.2 i.1).card := by
  classical
  let R := range (k+1) ×ˢ range (l+1)
  let S := R.biUnion (fun i => extSet G bound l i.2 i.1)
  have H : paths G l ⊆ good G bound k l ∪ S := by
    intro p hp
    by_cases h : p∈good G bound k l
    · exact mem_union_left _ h
    obtain ⟨j,hj,o,ho,hh⟩ := exists_heavy_of_not_good (mem_paths.mp hp) h
    refine mem_union_right _ (mem_biUnion.mpr ⟨(j,o), ?_, ?_⟩)
    · simp [R]; omega
    · exact mem_filter.mpr ⟨hp,ho,hh⟩
  exact (card_le_card H).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem short_heavy_empty {j : ℕ} (hj : j≤1) (hf : 1 ≤ bound j) : heavy G bound j = ∅ := by
  classical
  refine eq_empty_iff_forall_notMem.mpr (fun p hm => ?_)
  obtain ⟨ha,hc⟩ := mem_heavy.mp hm
  have : (fibers (adm G bound j) (fst p) (lst p)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,hx0,hxL⟩ := mem_fibers.mp hx
    obtain ⟨_,hy0,hyL⟩ := mem_fibers.mp hy
    funext t
    rcases show t = 0 ∨ t = Fin.last j from by
      by_cases hz : t.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by have := t.isLt; simp [Fin.last]; omega)) with rfl|rfl
    · exact hx0.trans hy0.symm
    · exact hxL.trans hyL.symm
  omega

def weight (k : ℕ) := 2 * 2^(k+2) * ((k+1)*(k+3))

theorem mass_bound {k K d n : ℕ} (hd : 2*(k+2) ≤ d)
    (htotal : n * (d-(k+2))^(k+2) ≤ (paths G (k+2)).card)
    (hseg : ∀ (j o : ℕ), o+j≤k+2 → (extSet G bound (k+2) o j).card ≤
      (heavy G bound j).card * (K*d)^((k+2)-j))
    (hsmall : ∀j≤k, weight k * K^(k+2-j)*(heavy G bound j).card ≤ n*d^j) :
    n*d^(k+2) ≤ 2*2^(k+2)*(good G bound k (k+2)).card := by
  classical
  let L := k+2
  let W := 2*2^L
  let N := n*d^L
  let J := range (k+1) ×ˢ range (L+1)
  let B (i : ℕ×ℕ) := (extSet G bound L i.2 i.1).card
  have hcJ : J.card = (k+1)*(L+1) := by simp [J]
  have hcW : weight k = W * J.card := by simp [weight,W,L,hcJ, Nat.add_assoc]
  have hb : ∀ i∈J, W*J.card*B i ≤ N := by
    intro ⟨j,o⟩ hi
    have hj : j ≤ k := by simpa [J] using (mem_product.mp hi).1
    by_cases hh : o+j≤L
    · have hs := hseg j o hh
      have H := Nat.mul_le_mul_right (d^(L-j)) (hsmall j hj)
      have e : j+(L-j)=L := by dsimp [L]; omega
      calc W * J.card * B (j,o) ≤ weight k * ((heavy G bound j).card * (K*d)^(L-j)) := by
             rw [hcW]; exact Nat.mul_le_mul_left _ hs
           _ = weight k * K^(L-j) * (heavy G bound j).card * d^(L-j) := by rw [mul_pow]; ring
           _ ≤ n*d^j*d^(L-j) := H
           _ = N := by rw [mul_assoc, ← pow_add,e]
    · simp [B,extSet,hh]
  have hbad : W * ∑ i∈J, B i ≤ N := by
    have hp : J.card > 0 := by simp [hcJ]
    apply Nat.le_of_mul_le_mul_left (c := J.card) _ hp
    rw [← mul_assoc, mul_comm J.card W, mul_sum]
    calc _ ≤ ∑ _i∈J, N := sum_le_sum hb
         _ = _ := by simp
  have hd2 : d ≤ 2*(d-L) := by dsimp [L]; omega
  have H1 : N ≤ 2^L * (paths G L).card := by
    dsimp [N]
    calc n*d^L ≤ n*(2*(d-L))^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd2 _)
         _ = 2^L*(n*(d-L)^L) := by rw [mul_pow]; ring
         _ ≤ 2^L*(paths G L).card := Nat.mul_le_mul_left _ htotal
  have Htot : (paths G L).card ≤ (good G bound k L).card + ∑ i∈J, B i := le_sum_good_ext k L
  have Hin := Nat.mul_le_mul_left (2^L) Htot
  change N ≤ 2*2^L*(good G bound k L).card
  dsimp only [W] at hbad
  rw [mul_add] at Hin
  rw [Nat.mul_assoc] at hbad ⊢
  omega

theorem max_fiber {l : ℕ} (s : Finset (Word V l)) [Nonempty V] :
    ∃ v w : V, s.card ≤ Fintype.card V * (Fintype.card V * (fibers s v w).card) := by
  classical
  obtain ⟨xy,_,hm⟩ := exists_max_image (univ : Finset (V×V))
    (fun xy => (fibers s xy.1 xy.2).card) univ_nonempty
  refine ⟨xy.1,xy.2,?_⟩
  have hcard := card_le_mul_card_image_of_maps_to (s:=s) (t:=(univ : Finset (V×V)))
    (f:=fun p => (fst p, lst p)) (fun _ _ => mem_univ _) (fibers s xy.1 xy.2).card
      (fun b hb => by simpa [fibers,Prod.ext_iff] using hm b hb)
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hcard

theorem path_dichotomy {k K d : ℕ} [Nonempty V]
    (hK : 1 ≤ K) (hd : 2*(k+2) ≤ d) (hf : ∀j, j≤1 → 1 ≤ bound j)
    (htotal : Fintype.card V * (d-(k+2))^(k+2) ≤ (paths G (k+2)).card)
    (hseg : ∀ j o : ℕ, o+j≤k+2 → (extSet G bound (k+2) o j).card ≤
      (heavy G bound j).card * (K*d)^((k+2)-j)) :
    (∃ j, 2 ≤ j ∧ j ≤ k ∧ Fintype.card V * d^j ≤ weight k * K^(k+2)*(heavy G bound j).card) ∨
    ∃ v w : V, v ≠ w ∧ d^(k+2) ≤ (2*2^(k+2))*Fintype.card V * (fibers (good G bound k (k+2)) v w).card := by
  classical
  by_cases hh : ∃ j, 2 ≤ j ∧ j ≤ k ∧ Fintype.card V * d^j ≤ weight k * K^(k+2)*(heavy G bound j).card
  · exact Or.inl hh
  have hs : ∀j≤k, weight k * K^(k+2-j)*(heavy G bound j).card ≤ Fintype.card V*d^j := by
    intro j hj
    by_cases hm : j≤1
    · simp [short_heavy_empty hm (hf j hm)]
    · have h := lt_of_not_ge (show ¬ Fintype.card V*d^j ≤ weight k * K^(k+2)*(heavy G bound j).card from fun H => hh ⟨j,by omega,hj,H⟩)
      exact le_trans (by gcongr; exact Nat.sub_le _ _) h.le
  have HL := mass_bound hd htotal hseg hs
  obtain ⟨v,w,ht⟩ := max_fiber (good G bound k (k+2))
  have HD : d^(k+2) ≤ (2*2^(k+2))*Fintype.card V*(fibers (good G bound k (k+2)) v w).card := by
    apply Nat.le_of_mul_le_mul_left (c:=Fintype.card V) _ Fintype.card_pos
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using HL.trans (Nat.mul_le_mul_left _ ht)
  have hdPos : 0<d := by omega
  have hp : (fibers (good G bound k (k+2)) v w).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at HD
    exact not_le_of_gt (Nat.pow_pos hdPos) HD
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hg,hv,hw⟩ := mem_fibers.mp hp
  refine Or.inr ⟨v,w,?_,HD⟩
  intro heq
  have hpos := (mem_good.mp hg).1.2 (hv.trans (heq.trans hw.symm))
  have hk : (0 : Fin (k+2+1)) ≠ Fin.last (k+2) := by
    intro hh; have := congrArg Fin.val hh; simp at this
  exact hk hpos

end Erdos571.Seq
