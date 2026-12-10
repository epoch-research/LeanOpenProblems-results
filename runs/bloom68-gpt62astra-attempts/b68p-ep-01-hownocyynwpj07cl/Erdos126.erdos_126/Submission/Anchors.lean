import Submission.Common

/-! A pair of widely separated points yields an anchor far from at least half of `A`. -/

namespace Erdos126

private lemma sep_eq_log_sub {a b : ℕ} (ha : 0 < a) :
    sep a b = Real.log (max a b : ℕ) - Real.log (a.gcd b) := by
  have hd : a.gcd b ∣ max a b := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using Nat.gcd_dvd_right a b
    · simpa only [max_eq_left h] using Nat.gcd_dvd_left a b
  have hg : (a.gcd b : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne'
  have hm : ((max a b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_le (le_max_left a b)).ne'
  rw [sep, Nat.cast_div hd hg, Real.log_div hm hg]

private lemma log_product_le {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * b ≤ c * d) : Real.log a + Real.log b ≤ Real.log c + Real.log d := by
  rw [← Real.log_mul (x := (a : ℝ)) (y := (b : ℝ)) (by positivity) (by positivity),
    ← Real.log_mul (x := (c : ℝ)) (y := (d : ℝ)) (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- The product of the two gcds through `z` divides both `a*z` and `b*z`,
so it divides `gcd(a,b)*z`. The corresponding maxima satisfy the opposite inequality. -/
private lemma sep_triangle {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    sep a b ≤ sep a z + sep b z := by
  have hdiv : a.gcd z * b.gcd z ∣ a.gcd b * z := by
    rw [← Nat.gcd_mul_right a z b]
    refine Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) ?_
    rw [Nat.mul_comm b z]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have hmax : max a b * z ≤ max a z * max b z := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, Nat.mul_comm b z]
      exact Nat.mul_le_mul (le_max_right ..) (le_max_left ..)
    · rw [max_eq_left h]
      exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h₁ := log_product_le (Nat.gcd_pos_of_pos_left z ha) (Nat.gcd_pos_of_pos_left z hb) hg hz
    (Nat.le_of_dvd (Nat.mul_pos hg hz) hdiv)
  have h₂ := log_product_le (ha.trans_le (le_max_left a b)) hz (ha.trans_le (le_max_left a z))
    (hb.trans_le (le_max_left b z)) hmax
  simp only [sep_eq_log_sub ha, sep_eq_log_sub hb]
  linarith only [h₁, h₂]

/-- When `p ∤ w`, the full `p`-power part of `H` survives in its reduced ratio with `w`. -/
private lemma prime_log_le_sep {H w p : ℕ} (hp : p.Prime) (hH : 0 < H) (hw : w ≤ H)
    (hpw : ¬ p ∣ w) : (H.factorization p : ℝ) * Real.log p ≤ sep H w := by
  have hd := Nat.gcd_dvd_left H w
  have hcop : p.Coprime (H.gcd w) :=
    hp.coprime_iff_not_dvd.mpr fun h => hpw (h.trans (Nat.gcd_dvd_right H w))
  have hdvd : p ^ H.factorization p ∣ H / H.gcd w := by
    apply (hcop.pow_left _).dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel hd]
    exact Nat.ordProj_dvd H p
  have hq := Nat.div_pos (Nat.le_of_dvd hH hd) (Nat.gcd_pos_of_pos_left w hH)
  rw [sep, max_eq_left hw, ← Real.log_pow]
  apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
  exact_mod_cast Nat.le_of_dvd hq hdvd

private lemma log_le_mul_radius {A S : Finset ℕ} {H : ℕ} {F : ℝ} (hm : 2 ≤ A.card)
    (hH : H ∈ A) (hb : ∀ a ∈ A, 0 < a ∧ a ≤ H) (hS : ∀ p ∈ S, Nat.Prime p)
    (hs : Supported A S) (hprim : ∀ p ∈ S, ∃ a ∈ A, ¬ p ∣ a)
    (hF : ∀ a ∈ A, sep H a ≤ F) : Real.log H ≤ ((S.card : ℝ) + 1) * F := by
  have hHpos := (hb H hH).1
  obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne hm H
  let g := H.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hHpos
  have hgH : g ∣ H := Nat.gcd_dvd_left H a
  have hgS : g.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.dvd_add hgH (Nat.gcd_dvd_right H a)) (by omega)).trans
      (hs H hH a ha hne.symm)
  have hval := (Nat.factorization_le_iff_dvd hg.ne' hHpos.ne').mpr hgH
  have hlog : Real.log g ≤ (S.card : ℝ) * F := calc
    Real.log g = g.factorization.sum (fun p t => (t : ℝ) * Real.log p) :=
      Real.log_nat_eq_sum_factorization g
    _ = ∑ p ∈ S, (g.factorization p : ℝ) * Real.log p :=
      g.factorization.sum_of_support_subset hgS _ (by simp)
    _ ≤ ∑ _p ∈ S, F := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨w, hw, hpw⟩ := hprim p hp
      calc
        _ ≤ (H.factorization p : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hval p) (Real.log_natCast_nonneg p)
        _ ≤ sep H w := prime_log_le_sep (hS p hp) hHpos (hb w hw).2 hpw
        _ ≤ F := hF w hw
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have he : sep H a = Real.log H - Real.log g := by
    simpa only [max_eq_left (hb a ha).2] using sep_eq_log_sub (b := a) hHpos
  calc
    Real.log H = sep H a + Real.log g := by linarith only [he]
    _ ≤ F + (S.card : ℝ) * F := add_le_add (hF a ha) hlog
    _ = _ := by ring

/-- Some anchor in `A` has the required separation from at least half of `A`. -/
theorem far_anchors (A S : Finset ℕ) (H : ℕ) (hm : 2 ≤ A.card) (hH : H ∈ A) (hH2 : 2 ≤ H)
    (hb : ∀ a ∈ A, 0 < a ∧ a ≤ H) (hS : ∀ p ∈ S, Nat.Prime p) (hs : Supported A S)
    (hprim : ∀ p ∈ S, ∃ a ∈ A, ¬ p ∣ a) :
    ∃ x ∈ A, ∃ Y : Finset ℕ, Y ⊆ A ∧ A.card ≤ 2 * Y.card ∧
      ∀ z ∈ Y, x ≠ z ∧ Real.log H ≤ 2 * ((S.card : ℝ) + 1) * sep x z := by
  classical
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image A (sep H) ⟨H, hH⟩
  have hdiam := log_le_mul_radius hm hH hb hS hs hprim hymax
  let Y (x : ℕ) := A.filter (fun z => sep H y ≤ 2 * sep x z)
  have hcover : A ⊆ Y H ∪ Y y := by
    intro z hz
    have ht := sep_triangle (hb H hH).1 (hb y hy).1 (hb z hz).1
    apply Finset.mem_union.mpr
    by_cases h : sep H y ≤ 2 * sep H z
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hz, by linarith only [ht, h]⟩)
  have hcnt : A.card ≤ (Y H).card + (Y y).card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
  obtain ⟨x, hx, hxcard⟩ : ∃ x ∈ A, A.card ≤ 2 * (Y x).card := by
    by_cases h : A.card ≤ 2 * (Y H).card
    · exact ⟨H, hH, h⟩
    · exact ⟨y, hy, by omega⟩
  refine ⟨x, hx, Y x, Finset.filter_subset .., hxcard, ?_⟩
  intro z hz
  have hsep : sep H y ≤ 2 * sep x z := (Finset.mem_filter.mp hz).2
  have hfar : Real.log H ≤ 2 * ((S.card : ℝ) + 1) * sep x z := calc
    _ ≤ ((S.card : ℝ) + 1) * sep H y := hdiam
    _ ≤ ((S.card : ℝ) + 1) * (2 * sep x z) := mul_le_mul_of_nonneg_left hsep (by positivity)
    _ = _ := by ring
  refine ⟨?_, hfar⟩
  intro heq
  subst z
  have hpos : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H from hH2))
  exact hpos.not_ge (by simpa [sep, Nat.div_self (hb x hx).1] using hfar)

end Erdos126
