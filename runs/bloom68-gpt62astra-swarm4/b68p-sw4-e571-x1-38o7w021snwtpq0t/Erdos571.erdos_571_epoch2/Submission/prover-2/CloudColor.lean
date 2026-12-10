import Submission.RowCount

/-! A division-free color-coding and pigeonhole argument for finite sets of injective rows. -/

namespace Erdos571.Lift.CloudCounting
open Finset

/-- Overwrite the colors along `p`, keeping the coloring unchanged off the row. -/
private noncomputable def paint {ι V : Type} (p : ι → V) (c : V → ι) (v : V) : ι := by
  classical exact if h : ∃ i, p i = v then h.choose else c v

private theorem paint_hit {ι V : Type} {p : ι → V} (hp : Function.Injective p) (c : V → ι) (i : ι) :
    paint p c (p i) = i := by
  have h : ∃ j, p j = p i := ⟨i,rfl⟩
  simp only [paint, dif_pos h]
  exact hp h.choose_spec

private theorem paint_inj {ι V : Type} (p : ι → V) {c d : V → ι}
    (h : paint p c = paint p d) (hr : c ∘ p = d ∘ p) : c = d := by
  funext v
  by_cases hv : ∃ i, p i = v
  · obtain ⟨i,rfl⟩ := hv
    exact congrFun hr i
  · simpa only [paint, dif_neg hv] using congrFun h v

open Classical in
/-- There is a coloring retaining at least a `1 / (j+1)^(j+1)` fraction of the rows
with *prescribed* position colors. The original colors on the row, together with the
overwritten coloring, determine the original coloring. -/
theorem layered_rows {V : Type} [Fintype V] {j : ℕ} (P : Finset (Row V j))
    (hinj : ∀ p ∈ P, Function.Injective p) :
    ∃ c : V → Fin (j+1), P.card ≤ (j+1)^(j+1) * (P.filter fun p => ∀ i, c (p i) = i).card := by
  let I := Fin (j+1)
  let C := V → I
  let H (c : C) := P.filter fun p => ∀ i, c (p i) = i
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (fun c => (H c).card) univ_nonempty
  refine ⟨c, ?_⟩
  let A := P.product (univ : Finset C)
  let f (x : Row V j × C) : C := paint x.1 x.2
  have hpre (d : C) : (A.filter fun x => f x = d).card ≤ (H d).card * (j+1)^(j+1) := calc
    _ ≤ ((H d).product (univ : Finset (I → I))).card := by
      apply card_le_card_of_injOn (fun x : Row V j × C => (x.1, x.2 ∘ x.1))
      · rintro ⟨p,b⟩ hx
        obtain ⟨hx, hd⟩ := mem_filter.mp hx
        have hp := (mem_product.mp hx).1
        refine mem_product.mpr ⟨mem_filter.mpr ⟨hp, ?_⟩, mem_univ _⟩
        intro i
        rw [← hd]
        exact paint_hit (hinj p hp) b i
      · rintro ⟨p,b⟩ hx ⟨q,e⟩ hy h
        obtain rfl : p = q := congrArg Prod.fst h
        have hbe := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        exact Prod.ext rfl (paint_inj p hbe (congrArg Prod.snd h))
    _ = _ := by simp [I]
  have h := card_le_mul_card_image_of_maps_to (fun x (_hx : x ∈ A) => mem_univ (f x))
    ((H c).card * (j+1)^(j+1)) (fun d hd => (hpre d).trans (Nat.mul_le_mul_right _ (hc d hd)))
  have hA : A.card = P.card * (univ : Finset C).card := card_product ..
  rw [hA] at h
  have hpos : 0 < (univ : Finset C).card := card_pos.mpr univ_nonempty
  simpa [Nat.mul_comm] using Nat.le_of_mul_le_mul_right h hpos

open Classical in
/-- Some ordered endpoint pair has a fiber at least the average size. -/
theorem endpoint_rows {V : Type} [Fintype V] [Nonempty V] {j : ℕ} (P : Finset (Row V j)) :
    ∃ u v : V, P.card ≤ (Fintype.card V * Fintype.card V) *
      (P.filter fun p => p.first = u ∧ p.last = v).card := by
  let H (b : V × V) := P.filter fun p => p.first = b.1 ∧ p.last = b.2
  obtain ⟨b,_,hb⟩ := univ.exists_max_image (fun b => (H b).card) univ_nonempty
  refine ⟨b.1,b.2,?_⟩
  have h := card_le_mul_card_image_of_maps_to
    (fun p (_hp : p ∈ P) => mem_univ (p.first,p.last)) (H b).card (fun a ha => by
      apply le_trans _ (hb a ha)
      apply card_le_card
      intro p hp
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, congrArg Prod.fst h, congrArg Prod.snd h⟩)
  simpa only [H, card_univ, Fintype.card_prod, Nat.mul_comm (Fintype.card V * _) _] using h

end Erdos571.Lift.CloudCounting
