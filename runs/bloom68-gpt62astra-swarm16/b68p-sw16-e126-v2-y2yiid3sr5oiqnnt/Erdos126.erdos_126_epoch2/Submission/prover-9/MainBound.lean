import Submission.Bad
import Submission.Selection
import Submission.Witness
import Submission.ExcessGCD
import Submission.Height
import Submission.Normalize

/-! A polynomial bound for cardinality in terms of the number of primes in all restricted sums. -/
namespace Erdos126.Poly

private lemma small_max_of_height (M k : ℕ) (hM : 0 < M)
    (h : Real.log (2*(M:ℝ)) ≤ (3*(k:ℝ)+2) * ((k:ℝ)*
      (Real.log (2*(M:ℝ))/(20*((k:ℝ)+1)^2))) + 4*Real.log 2) : M ≤ 128 := by
  let H := Real.log (2*(M:ℝ))
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hH : 0 ≤ H := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 2*M)
  change H ≤ (3*(k:ℝ)+2) * ((k:ℝ) * (H / (20*((k:ℝ)+1)^2))) + 4*Real.log 2 at h
  have hden : (0 : ℝ) < 20*((k:ℝ)+1)^2 := by positivity
  have hk : (3*(k:ℝ)+2)*k*2 ≤ 20*((k:ℝ)+1)^2 := by nlinarith
  have hhalf : (3*(k:ℝ)+2) * ((k:ℝ) * (H/(20*((k:ℝ)+1)^2))) ≤ H/2 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hk hH]
  have hfinal : Real.log (2*(M:ℝ)) ≤ 8*Real.log 2 := by change H ≤ _; linarith
  have hlog : Real.log (2*(M:ℝ)) ≤ Real.log ((2 : ℝ)^8) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hfinal
  have hle := (Real.log_le_log_iff (by positivity : (0 : ℝ) < 2*M) (by norm_num)).mp hlog
  norm_num at hle
  exact_mod_cast (by linarith : (M:ℝ) ≤ 128)

lemma normalized_card_bound (A S : Finset ℕ) (ha : ∀a∈A,0<a) (hS : ∀p∈S,p.Prime)
    (hdiv : ∀p∈S,∃ x∈A, ¬ p∣x)
    (hs : ∀x∈A, ∀y∈A, x≠y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 256*(S.card+1)^5 := by
  classical
  by_contra! h
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let M := A.max' hA
  have hxM : M ∈ A := Finset.max'_mem _ _
  have hM (a : ℕ) (hb : a∈A) : a ≤ M := Finset.le_max' A a hb
  have hm := ha M hxM
  let k := S.card
  let K := 20*(k+1)^2
  have hk : 0 < K := by simp [K]
  let E : ℝ := ht M / (K:ℝ)
  have hE : 0 ≤ E := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M by omega))) (Nat.cast_nonneg _)
  let bad (x p b : ℕ) := Exc M K p x b
  have hb1 (x) (hx : x∈A) (p) (hp : p∈S) : (A.filter (bad x p)).card ≤ S.card*K :=
    bad_card _ _ _ _ _ _ ha hM hk hx hp hS hs
  have hsize : (S.card + 1) * (S.card * (S.card*K) + 1) < A.card := by
    refine lt_of_le_of_lt ?_ h
    dsimp [K,k]; ring_nf; omega
  obtain ⟨c, hc, ⟨hMne,hgc⟩, hx⟩ := select_partner A S hxM hdiv bad hb1 hsize
  have hpc := ha c hc
  have hgood (x) (hx : x∈A) (he : ∀p∈S, ¬ bad x p c) : WGood S x c E := by
    intro p hp
    exact wt_add_le_gcd_of_wt_two_mul (hS p hp) (ha x hx) hpc hE (le_of_not_gt (he p hp))
  have hpiv (p) (hp : p∈S) : ∃ x : ℕ, x≠0 ∧ ¬p∣x ∧ (x+c).primeFactors ⊆ S ∧ WGood S x c E := by
    obtain ⟨x, hxa, hpf, hne, he⟩ := hx p hp
    exact ⟨x,(ha x hxa).ne',hpf,hs x hxa c hc hne,hgood x hxa he⟩
  obtain ⟨hm1,hc1,hp1⟩ := witness_ineqs S hm.ne' hpc.ne' (hs M hxM c hc hMne) (hgood M hxM hgc) hpiv
  have hht := kernel_height_absorb S hS hm1 hc1 hp1 (mul_nonneg (Nat.cast_nonneg _) hE)
  have hM128 : M ≤ 128 := by
    apply small_max_of_height M k hm
    simpa [E, ht, K, k, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hht
  have hh1 : A ⊆ Finset.range 129 := fun a hmem ↦ Finset.mem_range.mpr (by have := hM a hmem; omega)
  have hh2 := Finset.card_le_card hh1
  simp only [Finset.card_range] at hh2
  have h1 : 0 < (S.card+1)^5 := by positivity
  omega

lemma card_bound (A : Finset ℕ) : A.card ≤ 257*((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card+1)^5 := by
  let S := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors
  change A.card ≤ 257*(S.card+1)^5
  have hS (p) (hp : p∈S) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 : 0 < (S.card+1)^5 := by positivity
  by_cases hA : 2 ≤ A.card
  · obtain ⟨B, hsize, hpos, hdiv, hs⟩ := normalize_for_add_factors A hA
    have := normalized_card_bound B S hpos hS (fun p hp ↦ hdiv p (hS p hp)) hs
    omega
  · omega
end Erdos126.Poly
