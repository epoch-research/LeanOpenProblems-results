import Submission.CleanFamily
import Submission.CleanPacking

namespace E571.Cleaning
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {W : Type} {G : SimpleGraph W} {P : Family W}

def threshold (l M F : ℕ) := M * ((l+1)*(l+1)) * (F*F)

theorem rich_of_heavy {l M F : ℕ} (hP : Closed G P) (hb : Bounded P (l-1) F)
    {p : Vec W l} (hp : p ∈ heavy P l (threshold l M F)) : Rich G l M (p 0) (p (Fin.last l)) := by
  let x := p 0
  let y := p (Fin.last l)
  let s := ends (P l) x y
  refine rich_of_many G x y s ?_ ?_ (mem_heavy.mp hp).2
  · intro q hq; obtain ⟨h,hx,hy⟩ := mem_ends.mp hq
    exact ⟨hP.path h,hx,hy⟩
  · intro i hi hj z
    have hi₀ : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have hi₁ : i.val ≠ l := fun e => hj (Fin.ext e)
    apply pinned_card hP hb _ x y z i (by have := i.is_le; omega) (by omega)
    intro q hq
    obtain ⟨hm,hz⟩ := mem_filter.mp hq
    obtain ⟨hm,hx,hy⟩ := mem_ends.mp hm
    exact ⟨hm,hx,hy,hz⟩

/-- Fix the second vertex. The possible last vertices are covered by the
suffixes rooted there, and a rich ordered pair accounts for at most `F`
paths in this slice. -/
theorem rich_paths_few [Fintype W] [DecidableRel G.Adj] {l M F A D : ℕ} (hl : 2 ≤ l)
    (hd : 0 < D) (hD : ∀ w, G.degree w ≤ D) (hP : Closed G P) (hb : Bounded P (l-1) F)
    (s : Finset (Vec W l)) (hs : ∀ p ∈ s, p ∈ P l ∧ Rich G l M (p 0) (p (Fin.last l)))
    (hr : ∀ v (Y : Finset W), Y.card ≤ D^(l-1) → (A*F)*richPairs G l M v Y ≤ D^l) :
    A*s.card ≤ Fintype.card W * D^l := by
  let j : Fin (l+1) := ⟨1,by omega⟩
  let tail (p : Vec W l) := seg p 1 (l-1) (by omega)
  let ep (p : Vec W l) := (p 0,p (Fin.last l))
  let slice (v : W) := s.filter fun p => p j = v
  have suf {p : Vec W l} (hp : p ∈ P l) : tail p ∈ ends (P (l-1)) (p j) (p (Fin.last l)) :=
    hP.suffix_ends hp j
  have localBound (v : W) : A*(slice v).card ≤ D^l := by
    let tails := (paths G (l-1)).filter fun q => q 0 = v
    let Y := tails.image fun q => q (Fin.last (l-1))
    have hY : Y.card ≤ D^(l-1) := card_image_le.trans (card_at_start G hd hD tails v fun q hq => by simpa [tails] using hq)
    have mapped : (slice v).card ≤ F * richPairs G l M v Y := by
      unfold richPairs
      refine card_le_mul_card_image_of_maps_to (f := ep) ?_ F ?_
      · intro p hp
        obtain ⟨hm,hv⟩ := mem_filter.mp hp
        obtain ⟨hpath,hrich⟩ := hs p hm
        have ht := mem_ends.mp (suf hpath)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hrich⟩
        · have he : G.Adj (p 0) (p j) := (hP.path hpath).2 ⟨0,by omega⟩
          rw [mem_neighborFinset]
          exact hv ▸ he.symm
        · exact mem_image.mpr ⟨tail p,mem_filter.mpr ⟨(mem_paths G).mpr (hP.path ht.1),ht.2.1.trans hv⟩,ht.2.2⟩
      · intro xy _
        apply le_trans (card_le_card_of_injOn tail (t := ends (P (l-1)) v xy.2) ?_ ?_) (hb _ le_rfl ..)
        · intro p hp; obtain ⟨hp,he⟩ := mem_filter.mp hp
          obtain ⟨hp,hv⟩ := mem_filter.mp hp
          have e : p (Fin.last l) = xy.2 := congrArg Prod.snd he
          change tail p ∈ ends (P (l-1)) v xy.2
          simpa only [hv,e] using suf (hs p hp).1
        · intro p hp q hq he; funext i
          by_cases hi : i = 0
          · subst i
            exact congrArg Prod.fst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
          · have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
            exact eq_at_of_seg_eq (a := 1) (r := l-1) (h := by omega) he i (by omega)
              (by have := i.is_le; omega)
    calc
      A * (slice v).card ≤ A * (F * richPairs G l M v Y) := Nat.mul_le_mul_left _ mapped
      _ = _ := (Nat.mul_assoc ..).symm
      _ ≤ D^l := hr v Y hY
  have hsum : s.card = ∑ v, (slice v).card := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := fun p : Vec W l => p j) (fun _ _ => mem_univ _)
  rw [hsum,mul_sum]
  exact (sum_le_sum fun v _ => localBound v).trans_eq (by simp)

end
end E571.Cleaning
