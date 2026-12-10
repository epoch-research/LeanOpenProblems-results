import Submission.Weights
import Submission.Collision

/-! # Bounding the size of a class with high valuation excess -/

namespace Erdos126

/-- If both `b` and `c` are close p-adically to `-a` beyond the baseline
valuation of `2*a`, their mutual difference has a p-adic valuation greater
than that of their sum by at least the smaller of the two excesses. -/
theorem excess_dist_gap {p a b c : ℕ} {t : ℝ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (ht : 0 < t)
    (hb' : t ≤ xcess p a b) (hc' : t ≤ xcess p a c) :
    t ≤ wval p (Nat.dist b c) - wval p (b+c) := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h₂ : 0 < 2*a := by omega
  have hbcpos : 0 < b+c := by omega
  have hdist : Nat.dist b c ≠ 0 := fun h => hbc (Nat.eq_of_dist_eq_zero h)
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  let d := (2*a).factorization p
  have hk : t ≤ (k:ℝ) * Real.log p - wval p (2*a) := by
    dsimp only [k]
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hlog.le, ← min_sub_sub_right, le_min_iff]
    exact ⟨(le_max_iff.mp hb').resolve_left ht.not_ge, (le_max_iff.mp hc').resolve_left ht.not_ge⟩
  have hdk : d < k := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ d by exact_mod_cast h) hlog.le
    change t ≤ (k:ℝ) * Real.log p - (d:ℝ) * Real.log p at hk
    linarith
  have hpkb : p^k ∣ a+b := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  have hpkc : p^k ∣ a+c := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)
  have hdvd : p^k ∣ Nat.dist b c := by
    by_cases h : b ≤ c
    · rw [Nat.dist_eq_sub_of_le h, show c-b = (a+c)-(a+b) by omega]
      exact Nat.dvd_sub hpkc hpkb
    · rw [Nat.dist_eq_sub_of_le_right (by omega : c ≤ b), show b-c = (a+b)-(a+c) by omega]
      exact Nat.dvd_sub hpkb hpkc
  have htot : p^k ∣ (2*a)+(b+c) := by
    rw [show (2*a)+(b+c) = (a+b)+(a+c) by omega]
    exact dvd_add hpkb hpkc
  have he : (b+c).factorization p = d := by
    have has : p^d ∣ 2*a := (hp.pow_dvd_iff_le_factorization h₂.ne').2 le_rfl
    have has' : p^(d+1) ∣ (2*a)+(b+c) := (pow_dvd_pow p hdk).trans htot
    have hbcn : p^d ∣ b+c := (Nat.dvd_add_iff_right has).2 ((pow_dvd_pow p hdk.le).trans htot)
    apply le_antisymm _ ((hp.pow_dvd_iff_le_factorization hbcpos.ne').1 hbcn)
    by_contra! h
    have hbcp := (hp.pow_dvd_iff_le_factorization hbcpos.ne').2 (show d+1 ≤ (b+c).factorization p by omega)
    have hfail := (hp.pow_dvd_iff_le_factorization h₂.ne').1 ((Nat.dvd_add_iff_left hbcp).2 has')
    change d+1 ≤ d at hfail
    omega
  have hinc := (hp.pow_dvd_iff_le_factorization hdist).1 hdvd
  have hweight := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ (Nat.dist b c).factorization p by exact_mod_cast hinc) hlog.le
  change t ≤ _ * _ - ↑((b+c).factorization p) * _
  rw [he]
  change t ≤ _ * _ - ↑d * _ at hk
  linarith

/-- Only few elements can have a large positive excess relative to one anchor
for one prime.  Otherwise the valuation of their difference exceeds that of
their sum by too much, even after all other primes' contributions. -/
theorem class_cap {A S : Finset ℕ} {M : ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hM : ∀ a ∈ A, a ≤ M) (hS : ∀ p ∈ S, p.Prime)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    {a p : ℕ} (ha : a ∈ A) (hp : p ∈ S) {t : ℝ} (ht : 0 < t) :
    ((A.filter fun b => t ≤ xcess p a b).card : ℝ) ≤ 1 + (S.card : ℝ) * Real.log (2*M : ℕ) / t := by
  classical
  let B := A.filter fun b => t ≤ xcess p a b
  let H := Real.log (2*M : ℕ)
  let K (p : ℕ) (e : ℕ × ℕ) := wval p (Nat.dist e.1 e.2) - wval p (e.1+e.2)
  have hH : 0 ≤ H := Real.log_natCast_nonneg _
  have hM' (b) (hb : b ∈ B) := hM b (Finset.mem_filter.mp hb).1
  have hss (q) (hq : q ∈ S) : -((B.card : ℝ) * H) ≤ ∑ e ∈ B.offDiag, K q e := by
    simpa only [K, H, wval, sub_mul] using collision_remainder B hM' (hS q hq)
  have hloc (e : ℕ × ℕ) (he : e ∈ B.offDiag) : t ≤ K p e := by
    obtain ⟨hb, hc, hne⟩ := Finset.mem_offDiag.mp he
    obtain ⟨hbA, hbt⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcA, hct⟩ := Finset.mem_filter.mp hc
    exact excess_dist_gap (hS _ hp) (hpos _ ha) (hpos _ hbA) (hpos _ hcA) hne ht hbt hct
  have hglob (e : ℕ × ℕ) (he : e ∈ B.offDiag) : (∑ q ∈ S, K q e) ≤ 0 := by
    obtain ⟨hbB,hcB,hne⟩ := Finset.mem_offDiag.mp he
    obtain ⟨hbA,-⟩ := Finset.mem_filter.mp hbB
    obtain ⟨hcA,-⟩ := Finset.mem_filter.mp hcB
    have hsum' := hsum _ hbA _ hcA hne
    change ∑ q ∈ S, (wval q _ - wval q _) ≤ 0
    rw [Finset.sum_sub_distrib, sub_nonpos, sum_wval_eq S (by have := hpos _ hbA; omega) hsum']
    have hd := Nat.dist_pos_of_ne hne
    apply (sum_wval_le S hd).trans
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show Nat.dist e.1 e.2 ≤ e.1+e.2 by unfold Nat.dist; omega)
  let E := B.offDiag
  have htop : (∑ q ∈ S, ∑ e ∈ E, K q e) ≤ 0 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_nonpos hglob)
  have hdiag : -((B.card:ℝ) * H * S.card) ≤ ∑ q ∈ S.erase p, ∑ e ∈ E, K q e := by
    have hsum_lb := Finset.sum_le_sum (s:= S.erase p) (fun q hq => hss q (Finset.mem_of_mem_erase hq))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lb
    apply le_trans _ hsum_lb
    have herase : ((S.erase p).card:ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le (s:=S) (a:=p)
    have hh := mul_le_mul_of_nonneg_right herase (mul_nonneg (Nat.cast_nonneg B.card) hH)
    linarith
  have hpospair : E.card * t ≤ ∑ e ∈ E, K p e := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum (s:=E) hloc)
  rw [← Finset.sum_erase_add S (fun q => ∑ e ∈ E, K q e) hp] at htop
  change (B.card : ℝ) ≤ 1+S.card*H/t
  have hmcard : B.card ≤ B.card * B.card := by
    by_cases hB : B.card = 0
    · simp [hB]
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hB)
  have hcastcard : (E.card : ℝ) = B.card * (B.card:ℝ) - B.card := by
    rw [show E = B.offDiag by rfl, Finset.offDiag_card, Nat.cast_sub hmcard, Nat.cast_mul]
  rw [hcastcard] at hpospair
  by_cases hzero : B.card = 0
  · rw [hzero, Nat.cast_zero]
    exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) ht.le)
  have hBn : (0:ℝ) < B.card := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
  suffices h : (B.card:ℝ) - 1 ≤ S.card * H / t by linarith
  rw [le_div_iff₀ ht]
  apply (le_of_mul_le_mul_left ?_ hBn)
  nlinarith only [hpospair,hdiag,htop]

end Erdos126
