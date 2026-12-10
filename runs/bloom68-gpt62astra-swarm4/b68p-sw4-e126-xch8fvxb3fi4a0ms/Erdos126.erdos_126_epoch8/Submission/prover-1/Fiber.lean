import Submission.Height
import Submission.Energy

/-! # Bounding a fiber of one high prime-power congruence -/
namespace E126
open Finset

/-- Count the retained levels at one prime in a truncated valuation. -/
private lemma levels (L v : ℕ) (w : ℝ) :
    (∑ j ∈ range L, if j < v then w else 0) = (min L v : ℕ) * w := by
  classical
  have hf : (range L).filter (· < v) = range (min L v) := by
    ext x
    simp
  rw [← sum_filter, hf]
  simp [nsmul_eq_mul]

/-- A high congruence at the sum of a fixed vertex with every member of `B` yields a large
positive term in the signed residue energy on `B`.  But only diagonal terms can give a net
positive contribution there. -/
lemma fiber_bound (A S B : Finset ℕ) {H : ℝ} (hA : ∀ x ∈ A, 0 < x)
    (hPrime : ∀ p ∈ S, p.Prime)
    (hS : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (rsum x y).primeFactors ⊆ S)
    (hH : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ht x y ≤ H)
    {a q k : ℕ} (ha : a ∈ A) (hq : q ∈ S) (hBA : B ⊆ A) (hn : B.Nonempty)
    (hne : ∀ b ∈ B, a ≠ b) (hbk : ∀ b ∈ B, k ≤ (rsum a b).factorization q) :
    (B.card : ℝ) * ((k : ℝ) * Real.log q - (if q = 2 then Real.log 2 else 0)) ≤
      S.card * H := by
  classical
  let L (p : ℕ) := A.offDiag.sup (fun z => (rsum z.1 z.2).factorization p)
  obtain ⟨b₀, hb₀⟩ := hn
  have hane : A.offDiag.Nonempty :=
    ⟨(a,b₀), Finset.mem_offDiag.mpr ⟨ha, hBA hb₀, hne _ hb₀⟩⟩
  have hL {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (p : ℕ) :
      (rsum x y).factorization p ≤ L p :=
    Finset.le_sup (f := fun z : ℕ × ℕ => (rsum z.1 z.2).factorization p) (b := (x,y)) (Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩)
  have hsum {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
      ∑ p ∈ S, ((rsum x y).factorization p : ℝ) * Real.log p = ht x y :=
    log_fact_sum S (by have := three_le_rsum (hA _ hx) (hA _ hy) hxy; omega) (hS _ hx _ hy hxy)
  have hcap (p : ℕ) (hp : p ∈ S) : (L p : ℝ) * Real.log p ≤ H := by
    obtain ⟨⟨x,y⟩, hz, he⟩ := Finset.exists_mem_eq_sup A.offDiag hane
      (fun z => (rsum z.1 z.2).factorization p)
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hz
    change L p = (rsum x y).factorization p at he
    rw [he]
    calc
      _ ≤ ∑ t ∈ S, ((rsum x y).factorization t : ℝ) * Real.log t :=
        Finset.single_le_sum (fun t _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hp
      _ = ht x y := hsum hx hy hxy
      _ ≤ H := hH _ hx _ hy hxy
  have hdiff (x : ℕ) (hx : x ∈ B) (y : ℕ) (hy : y ∈ B) (hxy : x ≠ y) :
      (∑ p ∈ S, ∑ j ∈ range (L p),
         if key p j x = key p j y then Real.log p else 0) ≤
        ∑ p ∈ S, ∑ j ∈ range (L p),
         if key p j x = flip (p := p) (j := j) (key p j y) then Real.log p else 0 := by
    have hxA := hBA hx
    have hyA := hBA hy
    have hd := rdif_pos (hA _ hxA) (hA _ hyA) hxy
    calc
      _ ≤ ∑ p ∈ S, ((rdif x y).factorization p : ℝ) * Real.log p := by
        refine sum_le_sum fun p hp => ?_
        simp only [key_eq_iff (hPrime _ hp) (hA _ hxA) (hA _ hyA) hxy, levels]
        gcongr
        exact min_le_right _ _
      _ ≤ Real.log (rdif x y) := log_fact_le S hd
      _ ≤ ht x y := log_rdif_le (hA _ hxA) (hA _ hyA) hxy
      _ = ∑ p ∈ S, ((rsum x y).factorization p : ℝ) * Real.log p := (hsum hxA hyA hxy).symm
      _ = _ := by
        refine sum_congr rfl fun p hp => ?_
        simp only [key_neg_iff (hPrime _ hp) (hA _ hxA) (hA _ hyA), levels,
          min_eq_right (hL hxA hyA hxy p)]
  exact energy_fiber key (fun p j => flip (p := p) (j := j))
    (fun _ _ => flip_involutive) B S L H a q k ⟨b₀,hb₀⟩ hq
    ((hbk b₀ hb₀).trans (hL ha (hBA hb₀) (hne b₀ hb₀) q)) hcap hdiff
    (fun b hb _ hj => (key_neg_iff (hPrime q hq) (hA a ha) (hA b (hBA hb))).2
      (lt_of_lt_of_le hj (hbk b hb)))
    (fun _ _ h => key_neg_self (hPrime q hq) (hA a ha) h)

end E126
