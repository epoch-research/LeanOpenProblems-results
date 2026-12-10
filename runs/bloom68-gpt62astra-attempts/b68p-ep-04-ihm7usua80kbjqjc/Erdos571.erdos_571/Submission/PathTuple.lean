import Submission.PathSelect

/-! A fixed tuple in a dense unbalanced bipartite relation. Constants and lower
bounds are kept integral, including the final lower bound on the common neighbors. -/
namespace E571.PathSelect
open Finset

open scoped Classical in
theorem common_tuple (K t m T : ℕ) (hK : 0 < K) (hT : 0 < T) :
    ∃ A d₀ : ℕ, 0 < A ∧ ∀ {V : Type}, ∀ d ≥ d₀, 0 < d → ∀ (X Y : Finset V) (R : V → V → Prop),
      X.card ≤ K*d → Y.card ≤ (K*d)^t → d^(t+1) ≤ T * ((X ×ˢ Y).filter (fun p => R p.1 p.2)).card →
      ∃ U ⊆ X, U.card = m ∧ ∃ W ⊆ Y, d^t ≤ A * W.card ∧ ∀ x ∈ U, ∀ y ∈ W, R x y := by
  let H := 2*T*K^t
  let C := 2*H*K
  refine ⟨(2*T*K) * C^m, 2*m*H, by dsimp [C,H]; positivity, ?_⟩
  intro V d hd hdpos X Y R hX hY hdense
  let N (y : V) := X.filter (fun x => R x y)
  let good := Y.filter (fun y => d ≤ H * (N y).card)
  let poor := Y \ good
  let E := (X ×ˢ Y).filter (fun p => R p.1 p.2)
  have sumE : E.card = ∑ y ∈ Y, (N y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y) (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2)]
    apply sum_congr rfl; intro y hy
    apply card_bij (fun p _ => p.1)
    · intro p hp; obtain ⟨hm,rfl⟩ := mem_filter.1 hp; exact mem_filter.2 ⟨(mem_product.1 (mem_filter.1 hm).1).1,(mem_filter.1 hm).2⟩
    · intro p hp q hq he; exact Prod.ext he ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
    · intro x hx; obtain ⟨hx,hr⟩ := mem_filter.1 hx; exact ⟨(x,y),mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hx,hy⟩,hr⟩,rfl⟩,rfl⟩
  have spl : (∑ y ∈ poor, (N y).card) + ∑ y ∈ good, (N y).card = E.card := sumE ▸ sum_sdiff (filter_subset ..)
  have hpoor : H * ∑ y ∈ poor, (N y).card ≤ (K*d)^t * d := calc
    _ = ∑ y ∈ poor, H * (N y).card := mul_sum ..
    _ ≤ ∑ _ ∈ poor, d := sum_le_sum (by intro y hy; obtain ⟨hy,hn⟩ := mem_sdiff.1 hy; exact (not_le.1 (fun h => hn (mem_filter.2 ⟨hy,h⟩))).le)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right d ((card_le_card sdiff_subset).trans hY)
  have hgood : (∑ y ∈ good, (N y).card) ≤ good.card * (K*d) := by
    simpa using sum_le_sum (s := good) (g := fun _ => K*d) (fun y _ => (card_filter_le X _).trans hX)
  have hmul : K^t * (d^t*d) ≤ K^t * (2*T*K * good.card * d) := by
    dsimp [H] at hpoor; rw [mul_pow] at hpoor
    have h0 : K^t * (d^t*d) ≤ (2*T*K^t) * (∑ y ∈ good, (N y).card) := by
      have tmp := Nat.mul_le_mul_right (K^t*2) hdense
      rw [←spl, pow_succ] at tmp
      nlinarith only [tmp,hpoor]
    exact h0.trans <| (Nat.mul_le_mul_left (2*T*K^t) hgood).trans_eq (by ring)
  have hinit : d^t ≤ 2*T*K*good.card := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_left hmul (pow_pos hK t)) hdpos
  have Hstep (s : ℕ) (hs : s ≤ m) : ∃ U ⊆ X, U.card = s ∧ ∃ W ⊆ good,
      d^t ≤ (2*T*K) * C^s * W.card ∧ ∀ x ∈ U, ∀ y ∈ W, R x y := by
    induction s with
    | zero => exact ⟨∅,empty_subset _,rfl,good,Subset.rfl,by simpa using hinit,by simp⟩
    | succ s ih =>
      obtain ⟨U,hUX,hU,W,hW,hsize,hall⟩ := ih (by omega)
      let F := ((X \ U) ×ˢ W).filter (fun p => R p.1 p.2)
      have hsum := card_eq_sum_card_fiberwise (s := F) (t := W) (f := Prod.snd)
        (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2)
      have hlarge (y) (hy : y ∈ W) : d ≤ 2*H * (F.filter (fun p => p.2 = y)).card := by
        have hdeg := (mem_filter.1 (hW hy)).2
        have hle := le_card_sdiff U (N y)
        have hmap := card_le_card_of_injOn (s := N y \ U) (t := F.filter (fun p => p.2 = y)) (fun x => (x,y))
          (by intro x hx; obtain ⟨hm,hn⟩ := mem_sdiff.1 hx; exact mem_filter.2 ⟨mem_filter.2
                ⟨mem_product.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 hm).1,hn⟩,hy⟩,(mem_filter.1 hm).2⟩,rfl⟩)
          (fun _ _ _ _ eq => congrArg Prod.fst eq)
        have hle' : (N y).card ≤ (F.filter (fun p => p.2 = y)).card + m := by omega
        have hle'' := Nat.mul_le_mul_left H hle'
        nlinarith only [hd,hdeg,hle'']
      have hxne : (X \ U).Nonempty := by
        by_contra! hn; have hww : W.Nonempty := card_pos.1 (by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hsize; omega)
        obtain ⟨y,hy⟩ := hww; have := hlarge y hy; simp [F,hn] at this; omega
      obtain ⟨x,hx,hxmax⟩ := pin F (X \ U) Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1) hxne
      let W' := W.filter (R x)
      have hcard : (F.filter (fun p => p.1 = x)).card ≤ W'.card := card_le_card_of_injOn Prod.snd (by
        intro p hp; obtain ⟨hm,rfl⟩ := mem_filter.1 hp; exact mem_filter.2 ⟨(mem_product.1 (mem_filter.1 hm).1).2,(mem_filter.1 hm).2⟩)
        (fun _ h _ h' he => Prod.ext ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm) he)
      have hb : W.card * d ≤ (C * W'.card) * d := calc
        _ = ∑ _ ∈ W, d := by simp
        _ ≤ ∑ y ∈ W, 2*H*(F.filter (fun p => p.2 = y)).card := sum_le_sum hlarge
        _ = 2*H*F.card := by rw [←mul_sum,←hsum]
        _ ≤ 2*H*((K*d)*W'.card) := Nat.mul_le_mul_left _ <| hxmax.trans (Nat.mul_le_mul ((card_le_card sdiff_subset).trans hX) hcard)
        _ = _ := by dsimp [C]; ring
      obtain ⟨hxX,hxu⟩ := mem_sdiff.1 hx
      refine ⟨insert x U,insert_subset hxX hUX,by simp [hxu,hU],W', (filter_subset ..).trans hW, ?_, ?_⟩
      · exact hsize.trans <| (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right hb hdpos)).trans_eq (by rw [pow_succ]; ring)
      · intro a ha y hy; obtain ⟨hy,hr⟩ := mem_filter.1 hy
        rcases mem_insert.1 ha with rfl|ha; exact hr; exact hall _ ha _ hy
  obtain ⟨U,hU,hu,W,hW,hw,hr⟩ := Hstep m le_rfl
  exact ⟨U,hU,hu,W,hW.trans (filter_subset ..),hw,hr⟩

end E571.PathSelect
