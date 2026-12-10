import Submission.E101.Process.EncodeWindow

/-! # Boundary of the exact rooting windows

Moving the root by a fixed `g` changes at most two boundary strips per
coordinate. `tendsto_rootWindow_boundary` applies directly or by composition
with a sequence of sample side lengths tending to infinity.
-/
namespace E101.Process
open Finset Filter Topology
open scoped Pointwise symmDiff

private theorem axis_sdiff (L : ℕ) (d : ℤ) :
    ((d +ᵥ rootAxis L) \ rootAxis L).card ≤ d.natAbs := by
  by_cases hd : 0 ≤ d
  · calc
      _ ≤ (Icc ((L : ℤ)+3) (L+2+d)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨mem,notmem⟩ := mem_sdiff.1 hp
        obtain ⟨a,ha,e⟩ := mem_vadd_finset.1 mem
        change d+a = p at e
        simp only [rootAxis, mem_Icc] at ha notmem
        apply mem_Icc.2; omega
      _ = _ := by rw [Int.card_Icc]; omega
  · calc
      _ ≤ (Icc (-(L : ℤ)-2+d) (-(L : ℤ)-3)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨mem,notmem⟩ := mem_sdiff.1 hp
        obtain ⟨a,ha,e⟩ := mem_vadd_finset.1 mem
        change d+a = p at e
        simp only [rootAxis, mem_Icc] at ha notmem
        apply mem_Icc.2; omega
      _ = _ := by rw [Int.card_Icc]; omega

theorem rootWindow_boundary_card (L : ℕ) (g : Cell) :
    ((g +ᵥ rootWindow L) ∆ rootWindow L).card ≤ 2 * (g.1.natAbs + g.2.natAbs) * (2*L+5) := by
  let A := rootAxis L
  let T := g.1 +ᵥ A
  let Y := g.2 +ᵥ A
  have shifted : g +ᵥ rootWindow L = T ×ˢ Y := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_vadd_finset.1 h
      obtain ⟨hx,hy⟩ := mem_product.1 hq
      exact mem_product.2 ⟨mem_vadd_finset.2 ⟨q.1,hx,rfl⟩, mem_vadd_finset.2 ⟨q.2,hy,rfl⟩⟩
    · intro h
      obtain ⟨ht,hy⟩ := mem_product.1 h
      obtain ⟨t,ht,et⟩ := mem_vadd_finset.1 ht
      obtain ⟨y,hy,ey⟩ := mem_vadd_finset.1 hy
      exact mem_vadd_finset.2 ⟨(t,y),mem_product.2 ⟨ht,hy⟩,Prod.ext et ey⟩
  have oneSide : ((g +ᵥ rootWindow L) \ rootWindow L).card ≤ (g.1.natAbs+g.2.natAbs) * (2*L+5) := calc
    _ ≤ (((T \ A) ×ˢ Y) ∪ (T ×ˢ (Y \ A))).card := by
      apply card_le_card
      rw [shifted]
      intro p hp
      obtain ⟨h,hn⟩ := mem_sdiff.1 hp
      obtain ⟨ht,hy⟩ := mem_product.1 h
      by_cases hx : p.1 ∈ A
      · exact mem_union_right _ (mem_product.2 ⟨ht,mem_sdiff.2 ⟨hy,fun e => hn (mem_product.2 ⟨hx,e⟩)⟩⟩)
      · exact mem_union_left _ (mem_product.2 ⟨mem_sdiff.2 ⟨ht,hx⟩,hy⟩)
    _ ≤ ((T \ A) ×ˢ Y).card + (T ×ˢ (Y \ A)).card := card_union_le ..
    _ ≤ _ := by
      simp only [card_product, T, Y, card_vadd_finset, A, rootAxis_card]
      rw [add_mul g.1.natAbs g.2.natAbs, mul_comm g.2.natAbs]
      gcongr <;> exact axis_sdiff L _
  have equalSides : (rootWindow L \ (g +ᵥ rootWindow L)).card = ((g +ᵥ rootWindow L) \ rootWindow L).card := by
    rw [card_sdiff, card_sdiff, card_vadd_finset, inter_comm]
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff, equalSides]
  exact (add_le_add oneSide oneSide).trans_eq (by ring)

/-- The symmetric-difference-to-volume ratio tends to zero for *every*
lattice shift on precisely the boxes used by `rootLaw`. -/
theorem tendsto_rootWindow_boundary (g : Cell) :
    Tendsto (fun L : ℕ => (((g +ᵥ rootWindow L) ∆ rootWindow L).card : ℝ) / (rootWindow L).card)
      atTop (𝓝 0) := by
  let K : ℝ := (2 * (g.1.natAbs + g.2.natAbs) : ℕ)
  have grow : Tendsto (fun L : ℕ => ((2*L+5 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by exact_mod_cast (by omega : ∀ L : ℕ, L ≤ 2*L+5) _) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ => by positivity) (fun L => ?_) (grow.const_div_atTop K)
  have bd : (((g +ᵥ rootWindow L) ∆ rootWindow L).card : ℝ) ≤ K*((2*L+5 : ℕ) : ℝ) := by
    dsimp only [K]; exact_mod_cast rootWindow_boundary_card L g
  have pos : 0 < ((2*L+5 : ℕ) : ℝ) := by positivity
  rw [rootWindow_card, Nat.cast_pow]
  calc
    _ ≤ (K * ((2*L+5 : ℕ) : ℝ)) / ((2*L+5 : ℕ) : ℝ)^2 := div_le_div_of_nonneg_right bd (by positivity)
    _ = _ := by field_simp

end E101.Process
