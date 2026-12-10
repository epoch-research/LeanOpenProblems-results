import Submission.UpGrid
import Submission.UpPivot

/-! A common grid of active ordered endpoint pairs based at the neighbors of one vertex. -/
namespace E571.Up
noncomputable section
open Finset SimpleGraph Function
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem start_count {j D : ℕ} (hD : ∀ v, G.degree v ≤ D) (s : Finset (Word V j))
    (hw : ∀ p ∈ s, Arc G p) (x : V) (hs : ∀ p ∈ s, val p 0 = x) : s.card ≤ D^j := by
  simpa using factor_count hD s hw 0 0 (by omega) (fun _ => x) (fun p hp => by
    funext i; have he : i.val = 0 := by omega
    simpa [seg,he] using hs p hp)

theorem active_grid {j K d A B m : ℕ} (hn : 0 < Fintype.card V) (hj : 2 ≤ j) (hK : 1 ≤ K)
    (hd : 2*gridQ (B*A) (K^(j-1))*m+1 ≤ d) (hdeg : ∀ v, G.degree v ≤ K*d)
    (t : Finset (Word V j)) (c : V → ℕ) (hw : ∀ p ∈ t, Arc G p) (hl : Layer c t) (hf : Flat t (j-1) A)
    (hden : Fintype.card V*d^j ≤ B*t.card) :
    ∃ (v : V) (X Y : Finset V), X.card = m ∧ d^(j-1) ≤ gridC K (K^(j-1)) (B*A) m*Y.card ∧ c v = 1 ∧
      (∀ x ∈ X, G.Adj v x ∧ c x = 0) ∧ ∀ x ∈ X, ∀ y ∈ Y, (x,y) ∈ t.image ends := by
  haveI := Fintype.card_pos_iff.mp hn
  have hd' : 0 < d := by omega
  obtain ⟨v,_,hmax⟩ := largest_fiber (s := t) (f := fun p => val p 1) (t := univ) (by simp) univ_nonempty
  let u := fib t (fun p => val p 1) v
  have hu : u ⊆ t := fun _ hp => (mem_fib.mp hp).1
  have hdu : d^j ≤ B*u.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hn
    exact hden.trans ((Nat.mul_le_mul_left _ hmax).trans_eq (by change B*(Fintype.card V*u.card)=_; ring))
  have hne : u.Nonempty := by by_contra h; simp [not_nonempty_iff_eq_empty.mp h,hd'.ne'] at hdu
  obtain ⟨p,hp⟩ := hne
  have hcv : c v = 1 := (mem_fib.mp hp).2 ▸ hl p (hu hp) 1 (by omega)
  let X := u.image (fun p => val p 0)
  let Y := u.image (fun p => val p j)
  let E := u.image ends
  let R (x y : V) := (x,y) ∈ E
  have hx (x) (hx : x ∈ X) : G.Adj v x ∧ c x = 0 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨(mem_fib.mp hp).2 ▸ (hw p (hu hp) 0 (by omega)).symm, hl _ (hu hp) _ (by omega)⟩
  have hX : X.card ≤ K*d := (card_le_card (t := G.neighborFinset v) (fun _ ha => (G.mem_neighborFinset ..).mpr (hx _ ha).1)).trans (hdeg v)
  let S := u.image (seg 1 (j-1))
  have hsuff : S.card ≤ (K*d)^(j-1) := start_count hdeg S (fun q hq => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact (hw p (hu hp)).seg (by omega)) v
    (fun q hq => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa using (mem_fib.mp hp).2)
  have hY : Y.card ≤ K^(j-1)*d^(j-1) := by
    rw [← mul_pow]; refine le_trans (card_le_card (t := S.image (fun q => val q (j-1))) ?_) (card_image_le.trans hsuff)
    intro y hy; obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨seg 1 (j-1) p,mem_image_of_mem _ hp,by simp [show 1+(j-1)=j by omega]⟩
  have hF : u.card ≤ E.card * A := by
    apply fibers_le (f := ends) (fun _ hp => mem_image_of_mem _ hp)
    rintro ⟨x,y⟩ _; refine (card_le_card_of_injOn (t := fib S ends (v,y)) (seg 1 (j-1)) ?_ ?_).trans ((hf.mono hu) _ _ (by omega) le_rfl _)
    · intro p hp; obtain ⟨hpu,he⟩ := mem_fib.mp hp
      exact mem_fib.mpr ⟨mem_image_of_mem _ hpu,Prod.ext (by simpa [ends] using (mem_fib.mp hpu).2)
        (by simpa [ends,show 1+(j-1)=j by omega] using congrArg Prod.snd he)⟩
    · intro p hp q hq he; exact first_tail_unique (congrArg Prod.fst ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm)) he
  have hE : E.card ≤ ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y) (fun e he => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he; exact mem_image_of_mem _ hp)]
    apply sum_le_sum; intro y _; apply card_le_card_of_injOn Prod.fst
    · intro a ha; obtain ⟨he,hy⟩ := mem_filter.mp ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem _ hp,hy ▸ mem_image_of_mem ends hp⟩
    · intro a ha b hb he; exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hh : d*d^(j-1) ≤ (B*A)*∑ y ∈ Y,(X.filter (fun x => R x y)).card := by
    rw [← pow_succ',show j-1+1=j by omega]
    calc d^j ≤ B*(E.card*A) := hdu.trans (Nat.mul_le_mul_left _ hF)
         _ = B*A*E.card := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ hE
  obtain ⟨U,hU,hm,T,hT,hh',hR⟩ := common_grid X Y R (pow_pos (by omega) _) (pow_pos hd' _) hd hX hY (by
    convert hh using 2; apply sum_congr rfl; intro y _; congr 1; ext a; simp)
  exact ⟨v,U,T,hm,hh',hcv,fun x hm => hx _ (hU hm),fun x hx y hy => image_subset_image hu (hR _ hx _ hy)⟩

end
end E571.Up
