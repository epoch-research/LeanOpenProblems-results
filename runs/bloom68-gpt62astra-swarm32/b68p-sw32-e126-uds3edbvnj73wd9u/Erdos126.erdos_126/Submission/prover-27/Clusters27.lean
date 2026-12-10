import Submission.Valdiff
import Submission.Bucket31
import Submission.LocalExcess

/-! Accounting for the signed valuations inside a cluster with one large prime weight. -/
namespace Erdos126

noncomputable def w27 (p a b : ℕ) : ℝ :=
  ((a+b).factorization p - (2*a).factorization p : ℕ) * Real.log p

noncomputable def ker27 (z : ℕ × ℕ) (p : ℕ) : ℝ :=
  (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1 + z.2).factorization p) * Real.log p

theorem far_prime27 {S : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a+b).primeFactors ⊆ S) : ∃ p ∈ S, Real.log (((a+b : ℕ):ℝ) / a.gcd b) ≤
      2*S.card * w27 p a b := by
  have hplus : 1 < a+b := by omega
  have hne := (Nat.nonempty_primeFactors.mpr hplus).mono hs
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun p => w27 p a b) hne
  refine ⟨p,hp, (sum_excess_height15 ha hb hab hs).trans ?_⟩
  have h := S.sum_le_card_nsmul (fun p => w27 p a b) _ hmax
  rw [nsmul_eq_mul] at h
  change 2*(∑ p ∈ S, w27 p a b) ≤ _
  linarith

lemma edge_boost27 {a b c p : ℕ} {T : ℝ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hbc : b ≠ c) (hT : 0 < T) (hb' : T ≤ w27 p a b) (hc' : T ≤ w27 p a c) :
    T ≤ ker27 (b,c) p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hw : T ≤ (k - (2*a).factorization p : ℕ)*Real.log p := by
    rcases min_cases ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [k, h.1, w27] using hb'
    · simpa only [k, h.1, w27] using hc'
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simpa [Nat.sub_eq_zero_of_le h, hT.not_ge] using hw
  apply hw.trans (bucket_boost_log31 hp ha hb hbc hk ?_ ?_)
  · exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_left _ _)
  · exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right _ _)

/-- The signed kernel is nonpositive on each edge summed over the primes, and
cannot lose more than a diagonal term when summed over the edges at a given prime. -/
theorem cluster27 {B S : Finset ℕ} {a p : ℕ} {H T : ℝ} (ha : 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hprime : p.Prime) (hp : p ∈ S) (hT : 0 < T) (hH : 0 ≤ H)
    (hpair : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b+c).primeFactors ⊆ S)
    (hE : ∀ q ∈ S, -(B.card:ℝ) * H ≤ ∑ z ∈ B.offDiag, ker27 z q)
    (hW : ∀ b ∈ B, T ≤ w27 p a b) : (B.card:ℝ)*T ≤ T+(S.card:ℝ)*H := by
  classical
  by_cases hBn : B.Nonempty
  · have hn : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hBn.card_pos
    have hl : (B.offDiag.card:ℝ) * T ≤ ∑ z ∈ B.offDiag, ker27 z p := by
      simpa using Finset.sum_le_sum (f := fun _ => T) (g := fun z => ker27 z p) fun z hz =>
        let h := Finset.mem_offDiag.mp hz
        edge_boost27 hprime ha (hB _ h.1) h.2.2 hT (hW _ h.1) (hW _ h.2.1)
    have hl' : -(S.card:ℝ) * ((B.card:ℝ) * H) ≤ ∑ q ∈ S.erase p, ∑ z ∈ B.offDiag, ker27 z q := by
      calc
        _ ≤ -((S.erase p).card:ℝ) * ((B.card:ℝ) * H) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact neg_le_neg (by exact_mod_cast Finset.card_le_card (S.erase_subset p))
        _ = ∑ _ ∈ S.erase p, -(B.card:ℝ)*H := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => hE q (Finset.mem_erase.mp hq).2
    have htot : (∑ q ∈ S, ∑ z ∈ B.offDiag, ker27 z q) ≤ 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_nonpos
      intro z hz
      obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_offDiag.mp hz
      exact valdiff_le (hB _ h₁) (hB _ h₂) h₃ (hpair _ h₁ _ h₂ h₃)
    rw [← S.sum_erase_add (fun q => ∑ z ∈ B.offDiag, ker27 z q) hp] at htot
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self ..), Nat.cast_mul] at hl
    apply le_of_mul_le_mul_right (a := (B.card:ℝ)) _ hn
    nlinarith only [htot, hl, hl']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBn]; simp
    positivity

end Erdos126
