import Submission.HeavyPad
/-! Fixing a common second vertex and extracting popular terminals. -/
namespace TurEx.Hvy
open Finset SimpleGraph
open scoped Classical
variable {W : Type} [Fintype W] [Nonempty W] {G : SimpleGraph W} [DecidableRel G.Adj]

private theorem scaleUpper {α β : Type} (S : Finset α) (T : Finset β) (f : α → β) (a b : ℕ)
    (ht : ∀ u ∈ S, f u ∈ T) (hf : ∀ v ∈ T, a*(fib S f v).card ≤ b) : a*S.card ≤ T.card*b := by
  classical
  calc _ = a*(∑ v ∈ T, (fib S f v).card) := congrArg (a*·) (card_eq_sum_card_fiberwise ht)
       _ ≤ ∑ _ ∈ T, b := by rw [mul_sum]; exact sum_le_sum hf
       _ = _ := by simp

/-- `Y` consists of many possible terminal vertices at a single start `x₀`;
each also sees a positive fraction of the neighbors of `z`. -/
theorem first_hub {n K d B L : ℕ} (hK : 0 < K) (hd : 0 < d) (_hL : 0 < L)
    (deg : Degrees G d K) {A S : Finset (Word W (n+2))} (hs : S ⊆ A)
    (ok : ∀ p ∈ S, p.ok G) (hb : BoundedSeg A (n+1) B)
    (hbig : Fintype.card W*d^(n+2) ≤ 2*L*S.card) :
    ∃ z x₀ : W, ∃ Y : Finset W, G.Adj z x₀ ∧ d^(n+1) ≤ (4*L*K*B)*Y.card ∧
      ∀ y ∈ Y, y ≠ z ∧ supported S x₀ y ∧
        d ≤ (4*L*K^(n+1))*((G.neighborFinset z).filter fun x ↦ supported S x y).card := by
  classical
  let sec (p : Word W (n+2)) := beg (aft p)
  obtain ⟨z,_,hz⟩ := maxFib sec (S := S) (T := univ) univ_nonempty (fun _ _ ↦ mem_univ _)
  let U := fib S sec z
  change S.card ≤ univ.card*U.card at hz
  rw [card_univ] at hz
  have hU : d^(n+2) ≤ 2*L*U.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card W) _ Fintype.card_pos
    calc _ ≤ _ := hbig
         _ ≤ 2*L*(Fintype.card W*U.card) := by gcongr
         _ = _ := by ring
  let X := G.neighborFinset z
  let c := 4*L*K^(n+1)
  let pop (y : W) := d ≤ c*(X.filter (fun x ↦ supported S x y)).card
  let good := U.filter (fun p ↦ pop (tip p))
  let bad := U.filter (fun p ↦ ¬pop (tip p))
  let V := U.image aft
  have hstart {p} (hu : p ∈ U) : beg p ∈ X := by
    obtain ⟨hp,hz⟩ := mem_fib.mp hu
    exact (G.mem_neighborFinset ..).mpr (hz ▸ (firstStep (ok p hp)).symm)
  have hV : V.card ≤ (K*d)^(n+1) := by
    apply from_count (G := G) (fun v ↦ (deg v).2) (x := z)
    · intro t ht; obtain ⟨p,hp,rfl⟩ := mem_image.mp ht; exact aft_ok (ok p (mem_fib.mp hp).1)
    · intro t ht; obtain ⟨p,hp,rfl⟩ := mem_image.mp ht; exact (mem_fib.mp hp).2
  have hbad : c*bad.card ≤ V.card*d := by
    apply scaleUpper _ _ aft _ _ (fun p hp ↦ mem_image_of_mem _ (mem_filter.mp hp).1)
    intro v _
    by_cases hv : (fib bad aft v).Nonempty
    · obtain ⟨p,hp⟩ := hv
      obtain ⟨hp,hv⟩ := mem_fib.mp hp
      have hne := (mem_filter.mp hp).2
      have ht : tip p = tip v := congrArg tip hv
      have hle : (fib bad aft v).card ≤ (X.filter (fun x ↦ supported S x (tip v))).card := by
        apply card_le_card_of_injOn beg
        · intro q hq
          obtain ⟨hq,hqv⟩ := mem_fib.mp hq
          have hu := (mem_filter.mp hq).1
          refine mem_filter.mpr ⟨hstart hu, q, (mem_fib.mp hu).1,Prod.ext rfl ?_⟩
          exact congrArg tip hqv
        · intro p hp q hq he; exact word_ext' ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm) he
      rw [ht] at hne
      exact (Nat.mul_le_mul_left _ hle).trans (Nat.le_of_lt (lt_of_not_ge hne))
    · change c*(fib bad aft v).card ≤ d; rw [not_nonempty_iff_eq_empty.mp hv]; simp
  have hsmall : 4*L*bad.card ≤ d^(n+2) := by
    apply Nat.le_of_mul_le_mul_left (c := K^(n+1)) _ (pow_pos hK _)
    calc _ = c*bad.card := by dsimp [c]; ring
         _ ≤ V.card*d := hbad
         _ ≤ (K*d)^(n+1)*d := by gcongr
         _ = _ := by rw [mul_pow,pow_succ d (n+1)]; ring
  have hsplit : good.card + bad.card = U.card := card_filter_add_card_filter_not ..
  have hg : d^(n+2) ≤ 4*L*good.card := by nlinarith only [hU,hsmall,congrArg (L*·) hsplit]
  have hgood : good.Nonempty := card_pos.mp (by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hg; exact (pow_pos hd _).not_ge hg)
  have hX : X.Nonempty := by obtain ⟨p,hp⟩ := hgood; exact ⟨_,hstart (mem_filter.mp hp).1⟩
  obtain ⟨x₀,hx₀,hmax⟩ := maxFib beg (S := good) hX (fun p hp ↦ hstart (mem_filter.mp hp).1)
  let F := fib good beg x₀
  let Y := F.image tip
  have hF (p) (hp : p ∈ F) : p ∈ U := (mem_filter.mp (mem_fib.mp hp).1).1
  have hcount : F.card ≤ Y.card*B := by
    apply upper tip (fun p hp ↦ mem_image_of_mem _ hp)
    intro y _
    let T := fib (A.image (fun p ↦ seg p 1 (n+1) (by omega))) ends (z,y)
    have hT : T.card ≤ B := by
      convert! hb 1 (by omega) (z,y) using 2
      ext; simp [T,fib]
    refine le_trans (card_le_card_of_injOn aft (t := T) ?_ ?_) hT
    · intro p hp
      obtain ⟨hp,ht⟩ := mem_fib.mp hp
      have hu := mem_fib.mp (hF p hp)
      refine mem_fib.mpr ⟨mem_image.mpr ⟨p,hs hu.1,?_⟩, Prod.ext hu.2 ht⟩
      funext i; dsimp [seg,aft]; congr 1; ext; simp; omega
    · intro p hp q hq he
      exact word_ext' he ((mem_fib.mp (mem_fib.mp hp).1).2.trans (mem_fib.mp (mem_fib.mp hq).1).2.symm)
  have hdeg : X.card ≤ K*d := (G.card_neighborFinset_eq_degree z).le.trans (deg z).2
  refine ⟨z,x₀,Y,(G.mem_neighborFinset ..).mp hx₀,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right (c := d) _ hd
    calc d^(n+1)*d = d^(n+2) := (pow_succ ..).symm
         _ ≤ _ := hg
         _ ≤ 4*L*(X.card*F.card) := by gcongr
         _ ≤ 4*L*(K*d*(Y.card*B)) := by gcongr
         _ = _ := by ring
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have hu := mem_fib.mp (hF p hp)
    refine ⟨?_,⟨p,hu.1,Prod.ext (mem_fib.mp hp).2 rfl⟩,(mem_filter.mp (mem_fib.mp hp).1).2⟩
    rw [← hu.2]; intro he; have he := (ok p hu.1).1 he
    have := congrArg Fin.val he; simp at this

end TurEx.Hvy
