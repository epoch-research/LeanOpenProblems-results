import Submission.Energy
import Submission.Excess

/-! Any collection in a deep residue class opposite a common pivot has bounded cardinal. -/
namespace Erdos126

private theorem boost {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k) (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    k ≤ (Nat.dist b c).factorization p ∧ (b+c).factorization p = (2*a).factorization p := by
  constructor
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₁ h₂
  · have ha' : 2*a ≠ 0 := by positivity
    have hbc' : b+c ≠ 0 := by positivity
    have hsum : p^k ∣ 2*a + (b+c) := by
      simpa only [show 2*a + (b+c) = (a+b)+(a+c) by ring] using dvd_add h₁ h₂
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hbc', ← hp.pow_dvd_iff_le_factorization ha']
      have hd := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd, fun h => (Nat.dvd_add_iff_right h).mpr hd⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega

private theorem common_weight {p a b c : ℕ} {T : ℝ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ c) (hT : 0 < T)
    (h₁ : T ≤ excess a b p) (h₂ : T ≤ excess a c p) : T ≤ signedFactor b c p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hk' : T ≤ (k - (2*a).factorization p : ℕ) * Real.log p := by
    dsimp only [k]
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [min_eq_left h, excess] using h₁
    · simpa only [min_eq_right h, excess] using h₂
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at hk'
    exact (not_lt_of_ge hk') hT
  have ⟨hd,hs⟩ := boost hp ha hb hne hk
    ((hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _))
  apply hk'.trans
  rw [signedFactor, hs, Nat.cast_sub hk.le]
  gcongr

lemma bucket_card {a p M : ℕ} {B S : Finset ℕ} {T : ℝ}
    (hpos : ∀ b∈B, 0<b ∧ b≤M) (ha : 0<a) (hprs : ∀ q∈S, q.Prime)
    (hsm : ∀ b∈B, ∀ c∈B, b ≠ c → (b+c).primeFactors ⊆ S)
    (hp : p∈S) (hT : 0<T) (hdeep : ∀ b∈B, T ≤ excess a b p) :
    (B.card : ℝ) * T ≤ T + S.card * Real.log (2*M : ℕ) := by
  classical
  let L := Real.log (2*M : ℕ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  let E := fun q => ∑ z ∈ B.offDiag, signedFactor z.1 z.2 q
  have hsum : ∑ q ∈ S, E q ≤ 0 := by
    dsimp [E]; rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro ⟨b,c⟩ hbc
    obtain ⟨hb,hc,hne⟩ := Finset.mem_offDiag.mp hbc
    exact sum_signed_le (hpos _ hb).1 (hpos _ hc).1 hne (hsm _ hb _ hc hne)
  have hstamp : ∀ z ∈ B.offDiag, T ≤ signedFactor z.1 z.2 p := by
    intro ⟨b,c⟩ hbc
    obtain ⟨hb,hc,hne⟩ := Finset.mem_offDiag.mp hbc
    exact common_weight (hprs _ hp) ha (hpos _ hb).1 hne hT (hdeep _ hb) (hdeep _ hc)
  have hnum : (B.offDiag.card : ℝ) = (B.card : ℝ) * (B.card : ℝ) - (B.card : ℝ) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have hstar : ((B.card:ℝ)*B.card-B.card)*T ≤ E p := by
    rw [←hnum]; simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hstamp
  have hother : -((S.card : ℝ) * B.card * L) ≤ ∑ q ∈ S.erase p, E q := by
    have hcard : ((S.erase p).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_erase_le
    calc -((S.card : ℝ)*B.card*L) ≤ -(((S.erase p).card:ℝ)*B.card*L) := by gcongr
         _ = ∑ _q ∈ S.erase p, -(B.card : ℝ)*L := by simp; ring
         _ ≤ _ := Finset.sum_le_sum (fun q hq => energy (hprs q (Finset.mem_of_mem_erase hq)) hpos)
  by_cases hz : B.card = 0
  · rw [hz]; simp only [Nat.cast_zero, zero_mul]; exact add_nonneg hT.le (mul_nonneg (Nat.cast_nonneg _) hL)
  have hBp : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_right₀ hBp).mp
  have heq := Finset.sum_erase_add S E hp
  change _ ≤ (B.card:ℝ) * (T + S.card * L)
  linarith only [hstar, hother, heq, hsum]

end Erdos126
