import Mathlib

/-! Ordered-pair fibers of the index sum in the O3 fourth moment. The `N = n+1`
indices are stored as `0,…,n`; the character powers at those indices start at `2`. -/
namespace HNFormal
open Finset ComplexConjugate
open scoped BigOperators
noncomputable section

/-- Ordered pairs of indices whose (zero-based) sum is `s`. -/
def momentPairs (n s : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter (fun p => p.1 + p.2 = s)

@[simp] lemma mem_momentPairs {n s : ℕ} {p : ℕ × ℕ} :
    p ∈ momentPairs n s ↔ (p.1 < n+1 ∧ p.2 < n+1) ∧ p.1+p.2=s := by
  simp [momentPairs]

/-- Sum an entry over all equal-index-sum ordered quadruples. -/
def momentBlocks {R : Type*} [AddCommMonoid R] (n : ℕ) (G : (ℕ × ℕ) → (ℕ × ℕ) → R) : R :=
  ∑ s ∈ range (2*n+1), ∑ p ∈ momentPairs n s, ∑ q ∈ momentPairs n s, G p q

theorem sum_momentPairs {R : Type*} [AddCommMonoid R] (n : ℕ) (g : (ℕ × ℕ) → R) :
    ∑ s ∈ range (2*n+1), ∑ p ∈ momentPairs n s, g p =
    ∑ i ∈ range (n+1), ∑ k ∈ range (n+1), g (i,k) := by
  rw [← sum_product]
  apply sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1+p.2)
  intro p hp
  simp only [mem_product, mem_range] at hp ⊢
  omega

/-- Norm squared of a complex sum expressed by the real parts of its pair entries. -/
lemma norm_sum_sq_real_entries {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, ∑ j ∈ s, (f i * conj (f j)).re := by
  calc ‖∑ i ∈ s, f i‖^2 = ((∑ i ∈ s, f i) * conj (∑ i ∈ s, f i)).re := by
         rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
       _ = _ := by simp only [map_sum, sum_mul_sum, Complex.re_sum]

/-- Finite fourth-moment inequality. Its exact Cauchy–Schwarz factor is `2N-1`,
not the number of ordered pairs, where `N=n+1`. No hypotheses on `F` are needed. -/
theorem fourth_moment_le_blocks (n : ℕ) (F : ℕ → ℂ) :
    ‖∑ j ∈ range (n+1), F j‖^4 ≤ (2*(n:ℝ)+1) * momentBlocks n
      (fun p q => (F p.1 * F p.2 * conj (F q.1 * F q.2)).re) := by
  let g (p : ℕ × ℕ) := F p.1 * F p.2
  let B (s : ℕ) := ∑ p ∈ momentPairs n s, g p
  have hg : (∑ i ∈ range (n+1), F i)^2 = ∑ s ∈ range (2*n+1), B s := by
    simp only [B, sum_momentPairs, g, sq, sum_mul_sum]
  calc ‖∑ i ∈ range (n+1), F i‖^4 = ‖∑ s ∈ range (2*n+1), B s‖^2 := by
         rw [← hg, norm_pow]; ring
       _ ≤ (∑ s ∈ range (2*n+1), ‖B s‖)^2 := by gcongr; exact norm_sum_le ..
       _ ≤ (#(range (2*n+1)):ℝ) * ∑ s ∈ range (2*n+1), ‖B s‖^2 := sq_sum_le_card_mul_sum_sq
       _ = _ := by simp only [card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
                                Nat.cast_ofNat, B, norm_sum_sq_real_entries, momentBlocks, g]

/-- The only diagonal entries are an ordered pair and its swap. The repeated
index contributes once (not twice). -/
theorem momentBlocks_diagonal (n : ℕ) :
    momentBlocks n (fun p q => if q = p ∨ q = p.swap then (1:ℝ) else 0) =
    2*((n:ℝ)+1)^2-((n:ℝ)+1) := by
  have hinner (s : ℕ) (p : ℕ × ℕ) (hp : p ∈ momentPairs n s) :
      (∑ q ∈ momentPairs n s, if q=p ∨ q=p.swap then (1:ℝ) else 0) =
      2 - (if p.2 = p.1 then 1 else 0) := by
    obtain ⟨i,k⟩ := p
    have hswap : (k,i) ∈ momentPairs n s := by
      simpa [mem_momentPairs, Nat.add_comm, and_comm] using hp
    by_cases he : k=i
    · subst k; norm_num [hp, Prod.swap]
    · have point (q : ℕ × ℕ) : (if q=(i,k) ∨ q=(k,i) then (1:ℝ) else 0) =
          (if q=(i,k) then 1 else 0) + (if q=(k,i) then 1 else 0) := by
        have hne : (i,k) ≠ (k,i) := by simp [he,Ne.symm he]
        split_ifs <;> norm_num <;> grind
      change (∑ q ∈ _, if q=(i,k) ∨ q=(k,i) then (1:ℝ) else 0) = _
      simp only [point, sum_add_distrib, sum_ite_eq', hp, hswap, if_true, he, if_false]; norm_num
  calc momentBlocks n _ = ∑ s ∈ range (2*n+1), ∑ p ∈ momentPairs n s,
            (2 - (if p.2=p.1 then (1:ℝ) else 0)) := by
         exact sum_congr rfl (fun s _ => sum_congr rfl (fun p hp => hinner s p hp))
       _ = _ := by
         rw [sum_momentPairs]
         calc _ = ∑ _i ∈ range (n+1), (((n:ℝ)+1)*2 - 1) := by
                refine sum_congr rfl fun i hi => ?_
                simp [sum_sub_distrib, hi, -sum_boole]
              _ = _ := by simp; ring

end
end HNFormal
