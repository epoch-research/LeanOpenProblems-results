import Submission.Tracks

/-!
# Cutting tracks

The rank bound for a string of steps is sharp on a track. Cutting on either
side of a segment therefore gives equality both for the segment and in the
submodular inequality at each cut.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {k i n m : ℕ}

namespace Track

private lemma common_le (D : IsDim d) {A B : Finset V} {x : V}
    (ha : x ∈ A) (hb : x ∈ B) : d (A ∪ B) + d {x} ≤ d A + d B :=
  (add_le_add le_rfl (D.mono (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha,hb⟩)))).trans
    (D.submod A B)

private lemma first_mem (r : Route V) (n : ℕ) : r.p 0 ∈ r.support n :=
  mem_union_left _ (r.p_mem (Nat.zero_le n))

private lemma last_mem (r : Route V) (n : ℕ) : r.p n ∈ r.support n :=
  mem_union_left _ (r.p_mem le_rfl)

private lemma split_le (D : IsDim d) (r : Route V) (m n : ℕ) :
    d (r.support (m+n)) + d {r.p m} ≤ d (r.support m) + d ((r.shift m).support n) := by
  rw [Route.support_add]
  exact common_le D (last_mem r m) (first_mem (r.shift m) n)

private lemma step_support (r : Route V) (i : ℕ) :
    (r.shift i).support 1 = {r.p i, r.p (i+1), r.t i, r.c i} :=
  Route.support_one _

private lemma step_rank {x y t c : V} (S : CellStep G d L M P x y t c) :
    d {x,y,t,c} = (d {x} + d {y})/2 + P.gain := by
  rw [S.rank, S.dx, S.dy, Profile.gain]
  ring

-- Only the local step ranks, not the rank of the whole track, are needed here.
private lemma markov (H : Track G d L M P r k) (D : IsDim d) (h : i+n ≤ k) :
    d ((r.shift i).support n) ≤ (d {r.p i} + d {r.p (i+n)})/2 + n*P.gain := by
  induction n with
  | zero =>
    rw [Route.support_zero, Route.shift_p, Nat.add_zero, Nat.cast_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    have u := split_le D (r.shift i) n 1
    rw [Route.shift_p, Route.shift_shift, step_support] at u
    have e := step_rank (H.step (i+n) (by omega))
    rw [Profile.turn_gain] at e
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [u, e, ih (by omega)]

-- Apply the upper bound to the prefix and suffix outside the segment.
private lemma segment_rank (H : Track G d L M P r k) (D : IsDim d) (h : i+n ≤ k) :
    d ((r.shift i).support n) = (d {r.p i} + d {r.p (i+n)})/2 + n*P.gain := by
  refine le_antisymm (H.markov D h) ?_
  have left := H.markov D (i := 0) (n := i) (by omega)
  rw [Route.shift_zero, Nat.zero_add] at left
  have right := H.markov D (i := i+n) (n := k-(i+n)) (Nat.add_sub_of_le h).le
  rw [Nat.add_sub_of_le h, Nat.cast_sub h, Nat.cast_add] at right
  have cut := split_le D r (i+n) (k-(i+n))
  rw [Nat.add_sub_of_le h] at cut
  linarith only [left, right, cut, split_le D r i n, H.rank]

private lemma carrier_add (L M : V) (i j : ℕ) :
    carrier (carrier L M i) (carrier M L i) j = carrier L M (i+j) := by
  unfold carrier
  split_ifs <;> first | rfl | omega

lemma sub (H : Track G d L M P r k) (D : IsDim d) (h : i+n ≤ k) :
    Track G d (carrier L M i) (carrier M L i) (P.turn i) (r.shift i) n := by
  have pd (j : ℕ) (hj : j ≤ k) : d {r.p j} = (P.turn j).p := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (H.step j hj).dx
    · exact H.finish
  refine ⟨H.neat.sub h, pd i (by omega), ?_, ?_, ?_⟩
  · rw [Profile.turn_turn]
    exact pd _ h
  · intro j hj
    rw [carrier_add, carrier_add, Profile.turn_turn]
    exact H.step (i+j) (by omega)
  · rw [Profile.turn_gain]
    exact H.segment_rank D h

lemma take (H : Track G d L M P r k) (D : IsDim d) (h : n ≤ k) :
    Track G d L M P r n := by
  have ht := H.sub D (i := 0) (n := n) (by omega)
  rw [Route.shift_zero] at ht
  exact ht

lemma drop (H : Track G d L M P r (m+n)) (D : IsDim d) :
    Track G d (carrier L M m) (carrier M L m) (P.turn m) (r.shift m) n := H.sub D le_rfl

lemma split (H : Track G d L M P r (m+n)) (D : IsDim d) :
    d (r.support (m+n)) + d {r.p m} = d (r.support m) + d ((r.shift m).support n) := by
  rw [H.rank, (H.take D (Nat.le_add_right m n)).rank, (H.drop D).rank,
    Profile.turn_gain, Route.shift_p, Route.shift_p, Nat.add_zero, Nat.cast_add]
  ring

-- A cut achieving equality cannot reduce the contribution of a leaf x
-- when the shared position y is retained in the conditioning set.
private lemma lift_leaf (D : IsDim d) {A B : Finset V} {x y : V}
    (ha : y ∈ A) (hb : y ∈ B)
    (cut : d (insert x A ∪ B) + d {y} = d (insert x A) + d B) :
    relD d A {x} ≤ relD d (A ∪ B) {x} := by
  dcalc [cut, common_le D ha hb]

-- Apply at either end, flipping the step for the terminal endpoint.
private lemma endpoint (D : IsDim d) {x y t c : V} {B C T : Finset V}
    (S : CellStep G d L M P x y t c)
    (cut : d ({x,y,t,c} ∪ T) + d {y} = d {x,y,t,c} + d T)
    (hy : y ∈ T) (ht : t ∈ B) (inc : C ∪ B ⊆ {y,t,c} ∪ T) :
    relD d B {x} = P.a ∧ relD d (C ∪ B) {x} = P.a := by
  have local_le : P.a ≤ relD d {y,t,c} {x} := by
    dcalc [S.rank, S.dt, S.dty, S.dtc, D.sm {y} {c} {t}]
  have lo : P.a ≤ relD d (C ∪ B) {x} :=
    (local_le.trans (lift_leaf D (mem_insert_self y {t,c}) hy cut)).trans (D.more inc _)
  have hi : relD d B {x} ≤ P.a :=
    (D.more (singleton_subset_iff.mpr ht) _).trans (by dcalc [S.dt, S.dtx])
  have mid : relD d (C ∪ B) {x} ≤ relD d B {x} := D.more subset_union_right _
  exact ⟨le_antisymm hi (lo.trans mid), le_antisymm (mid.trans hi) lo⟩

lemma front_leaf (H : Track G d L M P r k) (D : IsDim d) (hk : 0 < k) :
    relD d (r.boxes k) {r.p 0} = P.a ∧
    relD d (r.back k ∪ r.boxes k) {r.p 0} = P.a := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 1+n := ⟨k-1, by omega⟩
  have cut := H.split D
  rw [Route.support_add, Route.support_one] at cut
  refine endpoint D (H.step 0 hk) cut (first_mem (r.shift 1) n)
    (Route.mem_boxes.mpr ⟨0, hk, rfl⟩) ?_
  rw [Route.back, insert_union]
  apply insert_subset (mem_union_right _ (last_mem (r.shift 1) n))
  rw [Route.colors_add, Route.colors_one, Route.boxes_add, Route.boxes_one,
    Route.support, Route.body]
  dsub

lemma back_leaf (H : Track G d L M P r k) (D : IsDim d) (hk : 0 < k) :
    relD d (r.boxes k) {r.p k} = (P.turn k).a ∧
    relD d (r.front k ∪ r.boxes k) {r.p k} = (P.turn k).a := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have cut := H.split D
  rw [Route.support_add, step_support] at cut
  rw [Profile.turn_succ]
  refine endpoint D (H.step n (Nat.lt_succ_self n)).flip ?_ (last_mem r n)
    (Route.mem_boxes.mpr ⟨n, Nat.lt_succ_self n, rfl⟩) ?_
  · dcalc [cut]
  · rw [Route.front, insert_union]
    apply insert_subset (mem_union_right _ (first_mem r n))
    rw [Route.colors_add, Route.colors_one, Route.boxes_add, Route.boxes_one,
      Route.shift_c, Route.shift_t, Nat.add_zero, Route.support, Route.body]
    dsub

lemma color_leaf (H : Track G d L M P r k) (D : IsDim d) (hw : P.Wide) :
    ∀ c ∈ r.colors k, 0 < relD d (r.boxes k) {c} := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := Route.mem_colors.mp hc
  obtain ⟨n, rfl⟩ : ∃ n, k = i+1+n := ⟨k-(i+1), by omega⟩
  -- In the central step the color is free over the positions and the box.
  let A : Finset V := {r.p i, r.p (i+1), r.t i}
  have S := H.step i hi
  have pos : 0 < relD d A {r.c i} := by
    unfold A
    dcalc [S.rank, S.dt, S.dtx, S.dty, D.sm {r.p i} {r.p (i+1)} {r.t i}, (hw.turned i).hh]
  -- Attach both neighboring segments, keeping their common positions in A.
  have left := (H.take D (Nat.le_add_right (i+1) n)).split D
  rw [Route.support_add, step_support] at left
  have right := H.split D
  rw [Route.support_add, Route.support_add r i 1, step_support] at right
  have hy : r.p (i+1) ∈ (r.shift (i+1)).support n := first_mem _ _
  refine pos.trans_le ?_
  calc
    _ ≤ relD d (A ∪ r.support i) {r.c i} := by
      apply lift_leaf D (by simp [A]) (last_mem r i)
      unfold A
      dcalc [left]
    _ ≤ relD d (A ∪ r.support i ∪ (r.shift (i+1)).support n) {r.c i} := by
      apply lift_leaf D (mem_union_left _ (by simp [A])) hy
      unfold A
      dcalc [right]
    _ ≤ _ := by
      apply D.more
      rw [Route.boxes_add, Route.boxes_add r i 1, Route.boxes_one, Route.shift_t, Nat.add_zero]
      simp only [A, Route.support, Route.body]
      dsub

end Track
end EP713
