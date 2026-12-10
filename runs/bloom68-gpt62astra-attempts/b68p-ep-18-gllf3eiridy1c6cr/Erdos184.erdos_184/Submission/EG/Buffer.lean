import Submission.EG.BufferSearch
import Submission.EG.Interface

/-! # Paying for a single comparable buffer

The virtual search has not removed any graph edges. We now run `CleanAt` once,
on precisely the edges inside `P ∪ X` other than those inside `Q`, where `X`
collects separators encountered *before* refining the chosen parent `P`.
The exterior of this buffer is controlled at the preceding, lower width. -/

namespace EG.Buffer
open Finset
set_option exponentiation.threshold 2100

private theorem removed_le_child {V P Q X : Vs} {E : Ed} {n i : ℕ}
    (w : Located V E n i P Q X) (hk : 4 ≤ lg n) : X.card ≤ Q.card := by
  have h : i*lg n*gain n ≤ betaDen n := by
    calc
      _ ≤ rounds n*lg n*gain n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w.level.le)
      _ ≤ 4*rounds n*(lg n)^5 := by unfold gain; ring_nf; omega
      _ ≤ _ := separators_small hk
  apply Nat.le_of_mul_le_mul_left (c := betaDen n) _ (by dsimp [betaDen,lg]; positivity)
  calc
    _ ≤ i*lg n*n := w.sep
    _ ≤ i*lg n*(gain n*Q.card) := Nat.mul_le_mul_left _ w.large.le
    _ = (i*lg n*gain n)*Q.card := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ h

private theorem piece_rate : 10000*(ratio+1) ≤ 2^2000 := by
  calc
    _ ≤ 20000*ratio := by have h : 0 < ratio := pow_pos (by decide : 0 < (2:ℕ)) _; omega
    _ ≤ ratio*ratio := Nat.mul_le_mul_right _ (by decide : 20000 ≤ ratio)
    _ = _ := by rw [ratio, ← pow_add]

private theorem boundary_rate {K : ℕ} (h : 4 ≤ K) : 2*K^6 + K^2 ≤ K^8 := by
  have h₂ : K^2 ≤ K^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 3 ≤ K^2 := (show 3 ≤ K by omega).trans (Nat.le_self_pow (by decide) K)
  have hh := Nat.mul_le_mul_left (K^6) h₃
  rw [show 8 = 6+2 by decide,pow_add]; omega

/-- Convert the unpaid search certificate into the `EG.Interface` certificate. -/
theorem buffered_of_located {V P Q X : Vs} {E : Ed} {n i : ℕ} (w : Located V E n i P Q X)
    (hV : V.card = n) (hon : On V E) (hn : 0 < n) (hk : 2^100 ≤ lg n)
    (hbig : 10000*(ratio+1) ≤ lg n) (clean : CleanAt n (cleanWidth n)) :
    Nonempty (Buffered V E n) := by
  classical
  let U := P ∪ X
  let F := inside E U \ inside E Q
  have hQU : Q ⊆ U := w.child.trans subset_union_left
  have hUV : U ⊆ V := union_subset w.parent w.removed
  have hUcost : U.card ≤ (ratio+1)*Q.card := by
    calc
      _ ≤ P.card+X.card := card_union_le ..
      _ ≤ ratio*Q.card + Q.card := Nat.add_le_add w.comparable (removed_le_child w (by omega))
      _ = _ := by rw [Nat.add_one_mul]
  have hFsub : F ⊆ inside E U := sdiff_subset
  have hFE : F ⊆ E := hFsub.trans (filter_subset ..)
  obtain ⟨H,_hH,paid,heap⟩ := clean (hV ▸ card_le_card hUV) ((hon.inside U).mono Subset.rfl hFsub)
  let R := E \ (F \ H)
  have hR : R ⊆ E := sdiff_subset
  have hpaid : E \ R = F \ H := Finset.sdiff_sdiff_eq_self (sdiff_subset.trans hFE)
  have hinside : inside R Q = inside E Q := by
    ext e
    induction e using Sym2.inductionOn with | _ x y =>
      constructor
      · intro h; obtain ⟨he,hx,hy⟩ := adj_inside.mp h; exact adj_inside.mpr ⟨hR he,hx,hy⟩
      · intro h; obtain ⟨he,hx,hy⟩ := adj_inside.mp h
        exact adj_inside.mpr ⟨mem_sdiff.mpr ⟨he,fun h' => (mem_sdiff.mp (mem_sdiff.mp h').1).2 h⟩,hx,hy⟩
  have hq : 2 ≤ Q.card := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (gain n) (show Q.card ≤ 1 by omega)
    rw [Nat.mul_one] at hh
    exact w.large.not_ge (hh.trans (gain_le_order hn.ne' hk))
  refine ⟨⟨Q,w.child.trans w.parent,hq,width n i,initial_le_width n i,R,hR,?_,?_,?_⟩⟩
  · rw [hpaid]
    apply paid.mono
    calc
      _ ≤ 10000*((ratio+1)*Q.card) := Nat.mul_le_mul_left _ hUcost
      _ = (10000*(ratio+1))*Q.card := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ piece_rate
  · rw [hinside, ← width_succ]; exact w.strong
  · have sub : cross R Q (V \ Q) ⊆ fringe E V P X ∪ H := by
      intro e he
      obtain ⟨hr,x,hx,y,hy,rfl⟩ := mem_filter.mp he
      by_cases hU : y ∈ U
      · apply mem_union_right
        by_contra hmiss
        have hf : s(x,y) ∈ F := mem_sdiff.mpr
          ⟨adj_inside.mpr ⟨hR hr,hQU hx,hU⟩,fun h => (mem_sdiff.mp hy).2 (adj_inside.mp h).2.2⟩
        exact (mem_sdiff.mp hr).2 (mem_sdiff.mpr ⟨hf,hmiss⟩)
      · exact mem_union_left _ (adj_cross.mpr ⟨hR hr,.inl ⟨w.child hx,mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,hU⟩⟩⟩)
    have old : (fringe E V P X).card ≤ Q.card * width n i * (2*(lg n)^6) := calc
      _ ≤ i * width n i * lg n * n := w.thin
      _ ≤ lg n * width n i * lg n * (gain n*Q.card) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (w.level.le.trans (rounds_le n)))) w.large.le
      _ = _ := by unfold gain; ring
    have fresh : H.card ≤ Q.card * width n i * (lg n)^2 := calc
      _ ≤ 10000*cleanWidth n*lg n*U.card := heap
      _ ≤ 10000*width n i*lg n*((ratio+1)*Q.card) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (clean_le_width n i))) hUcost
      _ = Q.card * width n i * (10000*(ratio+1)*lg n) := by ring
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbig)
    calc
      _ ≤ (fringe E V P X).card + H.card := (card_le_card sub).trans (card_union_le ..)
      _ ≤ Q.card * width n i * (2*(lg n)^6) + Q.card * width n i * (lg n)^2 := Nat.add_le_add old fresh
      _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (boundary_rate (by omega))

open Filter in
/-- Every sufficiently large dense node has a buffered stronger child, assuming
only fixed-width cleanup at this same ambient order. -/
theorem eventually_buffered : ∀ᶠ n : ℕ in atTop, CleanAt n (cleanWidth n) →
    ∀ {V : Vs} {E : Ed}, V.card = n → On V E → n^2 ≤ E.card*(lg n)^4 →
      Nonempty (Buffered V E n) := by
  filter_upwards [eventually_ge_atTop 1, eventually_large_log (2^100), eventually_large_log (10000*(ratio+1))]
    with n hn hk hb
  intro clean V E hV hon hd
  obtain ⟨i,P,Q,X,w⟩ := locate hn hk hV hon hd
  exact buffered_of_located w hV hon hn hk hb clean

end EG.Buffer
