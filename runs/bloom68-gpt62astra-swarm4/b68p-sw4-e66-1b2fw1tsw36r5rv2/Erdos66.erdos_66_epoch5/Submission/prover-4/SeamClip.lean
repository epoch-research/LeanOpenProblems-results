import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A pointwise self-sum upper for a frozen window clips it in every (possibly wrapping,
dilated) interval. No special incomplete character or small-box estimate is needed. -/
open Finset
open scoped Pointwise
namespace Erdos66.Clip
variable {G : Type*} [DecidableEq G] [AddCommMonoid G]

/-- Ordered pairs in the actual mask, including diagonal pairs. -/
def fiber (T : Finset G) (z : G) : Finset (G × G) :=
  (T ×ˢ T).filter (fun p ↦ p.1 + p.2 = z)

theorem clip_sq (T J : Finset G) (W : ℕ) (hf : ∀ z, (fiber T z).card ≤ W) :
    (T ∩ J).card ^ 2 ≤ (J+J).card * W := by
  classical
  let P := (T ∩ J) ×ˢ (T ∩ J)
  let f := fun p : G × G ↦ p.1+p.2
  have hmap : ∀ p ∈ P, f p ∈ J+J := fun p hp ↦
    add_mem_add (mem_inter.mp (mem_product.mp hp).1).2 (mem_inter.mp (mem_product.mp hp).2).2
  by_contra! h
  obtain ⟨z,_,hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap
    (show (J+J).card * W < P.card by simpa only [P, card_product, pow_two] using h)
  have hs : P.filter (fun p ↦ f p = z) ⊆ fiber T z := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp hm).1).1,
      (mem_inter.mp (mem_product.mp hm).2).1⟩,he⟩
  exact hz.not_ge ((Finset.card_le_card hs).trans (hf z))

def prog (b d : G) (L : ℕ) : Finset G := (range L).image (fun i ↦ b+i•d)

theorem prog_add_le (b d : G) (L : ℕ) : (prog b d L + prog b d L).card ≤ 2*L := by
  have hs : prog b d L + prog b d L ⊆ prog (b+b) d (2*L) := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨i+j,mem_range.mpr (by have := mem_range.mp hi; have := mem_range.mp hj; omega),?_⟩
    rw [add_nsmul]; abel
  exact (Finset.card_le_card hs).trans (card_image_le.trans (by simp))

theorem prog_clip (T : Finset G) (b d : G) (L W : ℕ) (hf : ∀ z, (fiber T z).card ≤ W) :
    (T ∩ prog b d L).card ^ 2 ≤ 2*L*W :=
  (clip_sq T (prog b d L) W hf).trans (Nat.mul_le_mul_right _ (prog_add_le b d L))

def cyclicHits {P : ℕ} (T : Finset (ZMod P)) (b d : ZMod P) (L : ℕ) : Finset ℕ :=
  (range L).filter (fun i ↦ b+(i:ZMod P)*d ∈ T)

/-- Count actual *indices*, in particular not just the set of residues attained. -/
theorem cyclic_sq {P : ℕ} (T : Finset (ZMod P)) (b d : ZMod P) (L W : ℕ)
    (hd : IsUnit d) (hL : L ≤ P) (hf : ∀ z, (fiber T z).card ≤ W) :
    (cyclicHits T b d L).card ^ 2 ≤ 2*L*W := by
  let f := fun i : ℕ ↦ b+(i:ZMod P)*d
  let C := cyclicHits T b d L
  have hmaps : ∀ i ∈ C, f i ∈ T ∩ prog b d L := by
    intro i hi
    obtain ⟨hi,hT⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hT,mem_image.mpr ⟨i,hi,by simp [f,nsmul_eq_mul]⟩⟩
  have hinj : Set.InjOn f ↑C := by
    intro i hi j hj heq
    obtain ⟨hi,_⟩ := mem_filter.mp hi; obtain ⟨hj,_⟩ := mem_filter.mp hj
    have hcast : (i:ZMod P) = (j:ZMod P) := hd.mul_right_cancel (add_left_cancel heq)
    have hmod := (ZMod.natCast_eq_natCast_iff' i j P).mp hcast
    simpa only [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) hL),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hj) hL)] using hmod
  exact (Nat.pow_le_pow_left (Finset.card_le_card_of_injOn f hmaps hinj) 2).trans (prog_clip T b d L W hf)

/-- Largest-available-quotient estimate in an interval of any length. -/
theorem cyclic_full {P : ℕ} (T : Finset (ZMod P)) (b d : ZMod P) (L : ℕ) (hd : IsUnit d) :
    (cyclicHits T b d L).card ≤ (L/P+1)*T.card := by
  let f := fun i : ℕ ↦ (i/P,b+(i:ZMod P)*d)
  let C := cyclicHits T b d L
  have hmaps : ∀ i ∈ C, f i ∈ (range (L/P+1)) ×ˢ T := by
    intro i hi; obtain ⟨hi,hT⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (mem_range.mp hi)))),hT⟩
  have hinj : Set.InjOn f ↑C := by
    intro i _ j _ heq
    have hq : i/P = j/P := congrArg Prod.fst heq
    have hcast : (i:ZMod P) = (j:ZMod P) := hd.mul_right_cancel (add_left_cancel (congrArg Prod.snd heq))
    have hm := (ZMod.natCast_eq_natCast_iff' i j P).mp hcast
    calc
      i = i%P+P*(i/P) := (Nat.mod_add_div ..).symm
      _ = j%P+P*(j/P) := by rw [hq,hm]
      _ = j := Nat.mod_add_div ..
  simpa [C,card_product] using Finset.card_le_card_of_injOn f hmaps hinj

theorem period_sq {P : ℕ} [NeZero P] (T : Finset (ZMod P)) (W : ℕ)
    (hf : ∀ z, (fiber T z).card ≤ W) : T.card^2 ≤ P*W := by
  have h := clip_sq T univ W hf
  simpa using h.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

theorem cyclic_sqrt {P : ℕ} (T : Finset (ZMod P)) (b d : ZMod P) (L W : ℕ)
    (hd : IsUnit d) (hL : L ≤ P) (hf : ∀ z, (fiber T z).card ≤ W) :
    ((cyclicHits T b d L).card:ℝ) ≤ Real.sqrt (2*(L:ℝ)*(W:ℝ)) := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast cyclic_sq T b d L W hd hL hf
end Erdos66.Clip
