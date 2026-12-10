import Submission.WindowMethods
import Submission.DenseFan

/-! Extract a large rich rectangle from an abundant family of rich windows,
with constants depending on their shorter-segment bound but not their richness. -/

namespace Erdos571.Anchor.Window
open Finset
universe u
variable {V : Type u}

def fanCost (a h : ℕ) := a * (2*a*(4*a)^h)

/-- If `W` is a dense collection of rich `j`-windows sharing their second vertex,
whose shorter segments (among all parents `P`) are light, it yields a rectangle.
The input density and the constants in the output are independent of `M`. -/
theorem rectangle_at [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : 0 < D) (hdeg : ∀ v, G.degree v ≤ D)
    {m s j B c h M : ℕ} (hj : 2 ≤ j) (hs : s+j ≤ m) (hc : 0 < c) (hB : 0 < B)
    (P : Finset (Seq V m)) (pw : ∀ p ∈ P, Walking G p) (short : LightWindows P (j-1) B)
    (W : Finset (Seq V j)) (hW : W ⊆ segs P s j hs) (z : V)
    (center : ∀ q ∈ W, q ⟨1,by omega⟩ = z)
    (rich : ∀ q ∈ W, Rich G j M (q 0) (q (Fin.last j))) (mass : D^j ≤ c*W.card)
    (hlo : 4*(c*B)*(h+1) ≤ G.degree z) : Rectangle G j h M (fanCost (c*B) h) D := by
  classical
  let X := G.neighborFinset z
  let S := W.image (fun q ↦ q (Fin.last j))
  let tail (q : Seq V j) := cutSeq q 1 (j-1) (by omega)
  let T := W.image tail
  have qt (q : Seq V j) : (tail q) (Fin.last (j-1))=q (Fin.last j) :=
    congrArg q (Fin.ext (show 1+(j-1)=j by omega))
  have qh (q : Seq V j) : tail q 0=q ⟨1,by omega⟩ := rfl
  have walks (q) (hq : q ∈ W) : Walking G q := by
    obtain ⟨p,hp,eq⟩ := mem_segs.mp (hW hq); exact eq ▸ cut_walk (pw _ hp) s j hs
  have qX (q) (hq : q ∈ W) : q 0 ∈ X := by
    apply (G.mem_neighborFinset z _).2
    rw [←center _ hq]
    exact (walks _ hq ⟨0,by omega⟩).symm
  have qS (q) (hq : q ∈ W) : q (Fin.last j) ∈ S := mem_image_of_mem _ hq
  have tc (w) (hw : w ∈ T) : w 0=z := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw; exact (qh q).trans (center _ hq)
  have TS : S = T.image (fun w ↦ w (Fin.last (j-1))) := by
    dsimp only [T,S]; rw [image_image]; simp only [qt,Function.comp_def]
  have hreach (y) (hy : y ∈ S) : Reaches G (j-1) z y := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨tail q,cut_walk (walks _ hq) _ _ _,(qh q).trans (center _ hq),qt q⟩
  have hS : S.card ≤ D^(j-1) := by
    rw [TS]; apply card_image_le.trans
    have one : (segs T 0 0 (by omega)).card ≤ 1 := by
      apply card_le_one.mpr
      intro q hq r hr
      obtain ⟨p,hp,rfl⟩ := mem_segs.mp hq
      obtain ⟨w,hw,rfl⟩ := mem_segs.mp hr
      funext i; fin_cases i
      exact (tc _ hp).trans (tc _ hw).symm
    have tbound := segment_bound D hD hdeg T (fun w hw ↦ by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hw; exact cut_walk (walks _ hq) _ _ _) 0 0 (by omega)
    exact tbound.trans (by simpa using Nat.mul_le_mul_right (D^(j-1)) one)
  let f (y : V) := X.filter (fun x ↦ Rich G j M x y)
  have hx : X.card=G.degree z := G.card_neighborFinset_eq_degree z
  have fsub (y) : f y ⊆ X := filter_subset _ _
  have hWmass : W.card ≤ B * ∑ y ∈ S, (f y).card := by
    rw [card_eq_sum_card_fiberwise (s := W) (t := S) (f := fun q ↦ q (Fin.last j)) (fun _ h ↦ qS _ h), mul_sum]
    apply sum_le_sum
    intro y _
    let U := W.filter (fun q ↦ q (Fin.last j)=y)
    have hxU (q) (hq : q ∈ U) : q 0 ∈ f y := by
      have t := mem_filter.mp hq
      exact mem_filter.mpr ⟨qX _ t.1, t.2 ▸ rich _ t.1⟩
    change U.card ≤ B * (f y).card
    rw [card_eq_sum_card_fiberwise (s := U) (t := f y) (f := fun q ↦ q 0) (fun _ h ↦ hxU _ h), mul_comm B, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x _
    let A := U.filter (fun q ↦ q 0=x)
    let Y := windows P (s+1) (j-1) (by omega) z y
    have e : A.card ≤ Y.card := by
      apply card_le_card_of_injOn tail
      · intro q hq
        have hqU := (mem_filter.mp hq).1
        have hqW := (mem_filter.mp hqU).1
        obtain ⟨p,hp,ep⟩ := mem_segs.mp (hW hqW)
        refine mem_windows.mpr ⟨mem_segs.mpr ⟨p,hp,?_⟩,(qh q).trans (center _ hqW),
          (qt q).trans (mem_filter.mp hqU).2⟩
        exact (cut_cut p s 1 hs (show 1+(j-1) ≤ j by omega)).symm.trans
          (congrArg (fun w ↦ cutSeq w 1 (j-1) (by omega)) ep)
      · intro p hp q hq he
        funext i; by_cases h0 : i=0
        · subst i; exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        · have hi : 1 ≤ i.val := by by_contra! hn; exact h0 (Fin.ext (show i.val=0 by omega))
          have t := congrFun he ⟨i.val-1,by omega⟩
          simpa [tail,cutSeq,Nat.add_sub_of_le hi] using t
    exact e.trans (short (s+1) (j-1) (by omega) (by omega) le_rfl z y)
  let a := c*B
  have hbig : D^j ≤ a * ∑ y ∈ S, (f y).card := mass.trans (by simpa [a,mul_assoc] using Nat.mul_le_mul_left c hWmass)
  have powj : D * D^(j-1) = D^j := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hd : X.card * S.card ≤ a * ∑ y ∈ S, (f y).card :=
    (Nat.mul_le_mul (hx.trans_le (hdeg z)) hS).trans (powj.trans_le hbig)
  obtain ⟨U,hU,hu,W',hw,hs',hf⟩ := denseFan X S f a h (Nat.mul_pos hc hB)
    (hx ▸ hlo) (fun y _ ↦ fsub y) hd
  have bigS : D^(j-1) ≤ a*S.card := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc _ = D^j := powj
         _ ≤ a*∑ y ∈ S,(f y).card := hbig
         _ ≤ a*∑ _ ∈ S,D := Nat.mul_le_mul_left _ (sum_le_sum (fun y _ ↦
               (card_le_card (fsub y)).trans (hx.trans_le (hdeg z))))
         _ = D*(a*S.card) := by simp; ring
  exact ⟨z,U,W',hu.ge,bigS.trans (by simpa [a,fanCost,mul_assoc] using Nat.mul_le_mul_left a hs'),
    fun x h ↦ (G.mem_neighborFinset z x).1 (hU h),fun y h ↦ hreach _ (hw h),
    fun x hx y hy ↦ (mem_filter.mp (hf _ hy hx)).2⟩

end Erdos571.Anchor.Window
