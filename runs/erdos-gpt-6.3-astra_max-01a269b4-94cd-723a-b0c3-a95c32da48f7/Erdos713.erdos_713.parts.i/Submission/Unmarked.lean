import Submission.Peel

/-!
# Saturation for unmarked tracks

Each color has full rank over either incident position. The Markov relations
extend this to the whole track on either side of the step.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {k : ℕ} {w : ℝ}

private lemma unmarked_turn (hm : P.l = 2 ∧ P.r = 2) (i : ℕ) :
    (P.turn i).l = 2 ∧ (P.turn i).r = 2 := by
  rcases P.turn_alt i with e|e <;> rw [e]
  · exact hm
  · exact ⟨hm.2,hm.1⟩

private lemma insert_color_rank {A T : Finset V} {x c : V} (D : IsDim d) (h : A ⊆ T)
    (he : relD d T {c} = relD d {x} {c}) (hx : d {x} = 1) (hc : d {c} = 1)
    (hxc : d {x,c} = 2) : d (insert c A) = d A + 1 := by
  dcalc [D.more h {c},D.add1 c A,he,hx,hc,hxc]

private lemma Track.unmarked_front (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w)
    (hm : P.l = 2 ∧ P.r = 2) : d (r.front k) = k + 1 := by
  induction k with
  | zero => simp [Route.front,H.start,B.p]
  | succ i ih =>
    have S := H.step i (Nat.lt_succ_self i)
    have he := H.left_rel (i:=i) (j:=0) D (v:=r.c i) (.inr rfl)
    have hf : r.front (i+1) = insert (r.c i) (r.front i) := by
      rw [Route.front,Route.front,Route.colors_add,Route.colors_one,Route.shift_c,
        Nat.add_zero,union_singleton,insert_comm]
    have hi := insert_color_rank D (r.left_sub i) he (S.dx.trans (B.turn i).p)
      (S.dc.trans (B.turn i).z) (S.dxc.trans (unmarked_turn hm i).1)
    rw [hf,hi,ih (H.take D (Nat.le_succ i)),Nat.cast_succ]

private lemma Track.unmarked_back (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w)
    (hm : P.l = 2 ∧ P.r = 2) : d (r.back k) = k + 1 := by
  induction k generalizing r L M P with
  | zero => simp [Route.back,H.start,B.p]
  | succ j ih =>
    rw [Nat.add_comm j 1] at H ⊢
    have S := H.step 0 (by omega)
    have he := H.right_rel (i:=0) (j:=j) D (v:=r.c 0) (.inr rfl)
    have hb : r.back (1+j) = insert (r.c 0) ((r.shift 1).back j) := by
      rw [Route.back,Route.back,Route.colors_add,Route.colors_one,Route.shift_p,
        singleton_union,insert_comm]
    have hi := insert_color_rank D ((r.shift 1).right_sub j) he (S.dy.trans B.q)
      (S.dc.trans B.z) (S.dyc.trans hm.2)
    rw [hb,hi,ih (H.drop D) (B.turn 1) (unmarked_turn hm 1),Nat.add_comm 1 j,Nat.cast_succ]

-- Adding two bounds capped at one is enough to pay for the combined length.
private lemma add_excess {i j : ℕ} {x y : ℝ} (hw : 0 ≤ w)
    (hx : min (i*w) 1 ≤ x) (hy : min (j*w) 1 ≤ y) :
    min ((i+j : ℕ)*w) 1 ≤ x+y := by
  have hx' := (le_min (mul_nonneg (Nat.cast_nonneg i) hw) zero_le_one).trans hx
  have hy' := (le_min (mul_nonneg (Nat.cast_nonneg j) hw) zero_le_one).trans hy
  rw [Nat.cast_add,add_mul]
  rw [min_le_iff] at hx hy ⊢
  rcases hx with hx|hx
  · rcases hy with hy|hy
    · exact .inl (add_le_add hx hy)
    · exact .inr (hy.trans (le_add_of_nonneg_left hx'))
  · exact .inr (hx.trans (le_add_of_nonneg_right hy'))

theorem Track.saturates (H : Track G d L M P r k) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (B : Balanced P w) (hm : P.l = 2 ∧ P.r = 2) :
    min (k*w) 1 ≤ r.excess d k := by
  have D := R.toIsDim
  induction k using Nat.strong_induction_on generalizing r L M P with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with e | hk
    · subst k
      simp [r.excess_zero d (H.start.trans B.p)]
    rcases H.pivot R hz hne B.wide hk with ⟨i,hi,hik,h⟩ | ⟨i,hik,h⟩
    · obtain ⟨j,rfl⟩ : ∃ j, k = i+j := ⟨k-i,by omega⟩
      have hL := ih i hik (H.take D hik.le) hz hne B hm
      have hR := ih j (by omega) (H.drop D) (turned_zero hz i) (turned_ne hne i)
        (B.turn i) (unmarked_turn hm i)
      exact (add_excess B.pos.le hL hR).trans (H.point_excess D B h)
    obtain ⟨j,rfl⟩ : ∃ j, k = i+1+j := ⟨k-(i+1),by omega⟩
    have hl := H.take D hik.le
    have hr := H.drop D
    have hb := B.turn (i+1)
    have hm' := unmarked_turn hm (i+1)
    have hp := H.box_excess R hz hne B h
    dsimp only at hp
    -- Peeling leaves a side of full rank, so either peel already gives excess one.
    rcases hp with hsum | ⟨_,_,_,hpeel⟩ | ⟨_,_,_,hpeel⟩
    · have hL := ih i hik hl hz hne B hm
      have hR := ih j (by omega) hr (turned_zero hz (i+1)) (turned_ne hne (i+1)) hb hm'
      have h1 : min ((1 : ℕ)*w) 1 ≤ w := by simp
      have hL' := add_excess B.pos.le hL h1
      rw [add_comm _ w] at hL'
      exact (add_excess B.pos.le hL' hR).trans hsum
    · rw [hr.unmarked_back D hb hm',add_sub_cancel_left] at hpeel
      exact (min_le_right ..).trans hpeel
    · rw [hl.unmarked_front D B hm,add_sub_cancel_left] at hpeel
      exact (min_le_right ..).trans hpeel

end EP713
