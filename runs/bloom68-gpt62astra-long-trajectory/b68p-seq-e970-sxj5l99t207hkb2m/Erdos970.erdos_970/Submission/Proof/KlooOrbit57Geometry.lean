import Submission.Proof.KlooOrbit57Base
import Mathlib.Tactic.LinearCombination

/-! # Size and difference multiplicities of a nonzero product level over a prime field -/

namespace Erdos970.Research.Sheet57
open Finset

variable {q : ℕ} [Fact q.Prime]
local notation "K" => ZMod q
local notation "P" => K × K

private theorem hyper_fst_ne_zero {c : K} (hc : c ≠ 0) {x : P} (hx : x ∈ hyper q c) :
    x.1 ≠ 0 := left_ne_zero_of_mul ((mem_hyper.mp hx).trans_ne hc)

private theorem hyper_first_injOn {c : K} (hc : c ≠ 0) :
    Set.InjOn Prod.fst (hyper q c : Set P) := by
  intro x hx y hy h
  apply Prod.ext h
  apply mul_left_cancel₀ (hyper_fst_ne_zero hc hx)
  calc x.1 * x.2 = c := mem_hyper.mp hx
       _ = x.1 * y.2 := by rw [h]; exact (mem_hyper.mp hy).symm

/-- Reindex a sum over the hyperbola by `a ↦ (a,c/a)` on all nonzero residues. -/
theorem sum_hyper_param {M : Type*} [AddCommMonoid M] {c : K} (hc : c ≠ 0) (f : P → M) :
    ∑ x ∈ hyper q c, f x = ∑ a ∈ (univ : Finset K).erase 0, f (a, c / a) := by
  have hinv (x : P) (hx : x ∈ hyper q c) : (x.1, c / x.1) = x := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact ((eq_div_iff (hyper_fst_ne_zero hc hx)).mpr ((mul_comm _ _).trans (mem_hyper.mp hx))).symm
  apply sum_nbij' Prod.fst (fun a => (a, c / a))
  · intro x hx; exact mem_erase.mpr ⟨hyper_fst_ne_zero hc hx, mem_univ _⟩
  · intro a ha; apply mem_hyper.mpr
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ (mem_erase.mp ha).1)
  · exact hinv
  · intro a _; rfl
  · intro x hx; exact (congrArg f (hinv x hx)).symm

/-- Projection onto the first coordinate bijects the hyperbola with the nonzero residues. -/
theorem hyper_card {c : K} (hc : c ≠ 0) : (hyper q c).card = q - 1 := by
  simpa [ZMod.card] using sum_hyper_param hc (fun _ => (1 : ℕ))

/-- For fixed nonzero `d`, a pair `(x,y)` in the difference fiber is determined by `x.1`.
If `(b₁,b₂)` is one pair in that fiber, the only possible values of `x.1` are
`b₁.1` and `-b₂.1`. The argument does not divide by two. -/
theorem hyper_diffCount_le_two {c : K} (hc : c ≠ 0) (d : P) (hd : d ≠ 0) :
    diffCount (hyper q c) d ≤ 2 := by
  let H := hyper q c
  let B := (H ×ˢ H).filter fun p => p.1 - p.2 = d
  change B.card ≤ 2
  by_cases hB : B.Nonempty
  · obtain ⟨b, hb⟩ := hB
    have parts (p : P × P) (hp : p ∈ B) : p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 - p.2 = d := by
      obtain ⟨hm, h⟩ := mem_filter.mp hp
      exact ⟨(mem_product.mp hm).1, (mem_product.mp hm).2, h⟩
    have fstDiff (p : P × P) (hp : p ∈ B) : p.1.1 - p.2.1 = d.1 :=
      congrArg Prod.fst (parts p hp).2.2
    have sndDiff (p : P × P) (hp : p ∈ B) : p.1.2 - p.2.2 = d.2 :=
      congrArg Prod.snd (parts p hp).2.2
    have ht : d.2 ≠ 0 := by
      intro h
      have he : b.1.2 = b.2.2 := sub_eq_zero.mp ((sndDiff b hb).trans h)
      have h₁ := mem_hyper.mp (parts b hb).1
      have h₂ := mem_hyper.mp (parts b hb).2.1
      rw [he] at h₁
      have hx := mul_right_cancel₀ (right_ne_zero_of_mul (h₂.trans_ne hc)) (h₁.trans h₂.symm)
      exact hd ((parts b hb).2.2.symm.trans (sub_eq_zero.mpr (Prod.ext hx he)))
    have fixed (p : P × P) (hp : p ∈ B) : d.2 * (p.1.1 * p.2.1) = -c * d.1 := by
      rw [← fstDiff p hp, ← sndDiff p hp]
      linear_combination p.2.1 * (mem_hyper.mp (parts p hp).1) -
        p.1.1 * (mem_hyper.mp (parts p hp).2.1)
    have maps : Set.MapsTo (fun p : P × P => p.1.1) B ({b.1.1, -b.2.1} : Finset K) := by
      intro p hp
      have hprod := mul_left_cancel₀ ht ((fixed p hp).trans (fixed b hb).symm)
      have hsub := (fstDiff p hp).trans (fstDiff b hb).symm
      have hroots : (p.1.1 - b.1.1) * (p.1.1 + b.2.1) = 0 := by
        linear_combination hprod + p.1.1 * hsub
      rcases mul_eq_zero.mp hroots with h | h
      · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_left h)))
    have inj : Set.InjOn (fun p : P × P => p.1.1) B := by
      intro p hp r hr he
      have hx := hyper_first_injOn hc (parts p hp).1 (parts r hr).1 he
      have hs := (parts p hp).2.2.trans (parts r hr).2.2.symm
      rw [hx] at hs
      exact Prod.ext hx (sub_right_inj.mp hs)
    exact (card_le_card_of_injOn _ maps inj).trans card_le_two
  · simp [not_nonempty_iff_eq_empty.mp hB]

end Erdos970.Research.Sheet57
