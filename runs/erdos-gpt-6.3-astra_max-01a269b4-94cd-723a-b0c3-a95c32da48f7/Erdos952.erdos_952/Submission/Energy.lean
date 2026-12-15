import Submission.LargeSieve
import Submission.BSG
/-! Difference counts and the distribution of a difference of two independent samples. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators Pointwise

def diffs (A : Finset GaussianInt) (x : GaussianInt) :=
  ((A ×ˢ A).filter fun t ↦ t.1-t.2 = x).card

def energy (A : Finset GaussianInt) : ℝ := ∑ x ∈ A-A, (diffs A x:ℝ)^2

def sites (S : Finset ℕ) (z : Path) := S.image z

def dvar (S : Finset ℕ) (z : Path) (i : SP) :=
  variance (law (S ×ˢ S) fun t ↦ red i (z t.1 - z t.2))

theorem dvar_nn (S : Finset ℕ) (z : Path) (i : SP) : 0 ≤ dvar S z i := variance_nn _

theorem diffs_le (A : Finset GaussianInt) (x : GaussianInt) : diffs A x ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq he
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    change p.1 = q.1 at he
    rw [he] at hp'
    exact Prod.ext he (sub_right_inj.mp (hp'.trans hq'.symm))

theorem diffs_sum (A : Finset GaussianInt) : ∑ x ∈ A-A, diffs A x = A.card^2 := by
  unfold diffs
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem, card_product, sq]
  intro a ha
  exact sub_mem_sub (mem_product.mp ha).1 (mem_product.mp ha).2

theorem dvar_sum {j n : ℕ} {I : Finset SP} (hI : Band j I) (hn : 16*2^j ≤ n)
    {S : Finset ℕ} (hs : S.Nonempty) (z : Path) (hi : Set.InjOn z (S : Set ℕ))
    (hd : ∀ t ∈ S, ∀ s ∈ S, Box (z t-z s) (n/4)) :
    ∑ i ∈ I, dvar S z i ≤ 1000000*(n:ℝ)^2 * (energy (sites S z) / S.card^4) := by
  let g (t : ℕ × ℕ) := z t.1 - z t.2
  have hbox (a) (ha : a ∈ S ×ˢ S) : Box (g a) (n/4) :=
    hd _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
  refine (Fourier.large_sieve hI hn (hs.product hs) g hbox).trans ?_
  refine le_of_eq (congrArg ((1000000*(n:ℝ)^2) * ·) ?_)
  have img : (S ×ˢ S).image g = sites S z - sites S z := by
    ext x
    simp [g, mem_sub, sites]; grind
  rw [img, energy, sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  have cnt : ((S ×ˢ S).filter fun t ↦ g t = x).card = diffs (sites S z) x := by
    refine card_bij (fun t _ ↦ (z t.1, z t.2)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp ht).1,
        mem_image_of_mem _ (mem_product.mp ht).2⟩, he⟩
    · intro t ht u hu he
      obtain ⟨ht1,ht2⟩ := mem_product.mp (mem_filter.mp ht).1
      obtain ⟨hu1,hu2⟩ := mem_product.mp (mem_filter.mp hu).1
      exact Prod.ext (hi ht1 hu1 (Prod.mk.inj he).1) (hi ht2 hu2 (Prod.mk.inj he).2)
    · rintro ⟨a,b⟩ hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨ha,hb⟩ := mem_product.mp hy
      obtain ⟨s,hs,hes⟩ := mem_image.mp ha
      obtain ⟨t,ht,het⟩ := mem_image.mp hb
      change z s = a at hes; change z t = b at het
      subst a b
      exact ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,he⟩,rfl⟩
  rw [law, cnt, div_pow, card_product, Nat.cast_mul]
  congr 1; ring
end Moat
