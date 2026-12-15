import FormalConjecturesUtil
import Submission.NormalizedBound

/-!
# One-Step `gcd_S` Sieve, Tail Scale Bound, Log-Bucketing, and Main Theorem

Completes the polynomial clique bound `A.card ≤ 650000 * (s₀ + 1) ^ 8` and deduces
`Tendsto (fun n => f n / Real.log n) atTop atTop` for Erdős Problem 126.
-/

open Filter

namespace Erdos126

/- Section 1: Prime-power pigeonhole helpers on `S`-units -/

lemma exists_prime_pow_gt_of_pow_lt {S : Finset ℕ} (hS : IsPrimeSet S) {u X₀ : ℕ}
    (hu : IsSUnit S u) (hgt : X₀ ^ S.card < u) :
    ∃ p ∈ S, X₀ < p ^ padicValNat p u := by
  by_contra hall
  have hle : ∀ p ∈ S, p ^ padicValNat p u ≤ X₀ := by
    intro p hp
    exact Nat.le_of_not_lt (fun h => hall ⟨p, hp, h⟩)
  have hprod : (∏ p ∈ S, p ^ padicValNat p u) ≤ ∏ _p ∈ S, X₀ := Finset.prod_le_prod' hle
  rw [hu.prod_pow_padicValNat hS, Finset.prod_const] at hprod
  omega

lemma exists_prime_pow_pow_gt_of_lt {S : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    {u M : ℕ} (hu : IsSUnit S u) (hgt : M < u) :
    ∃ p ∈ S, M < (p ^ padicValNat p u) ^ S.card := by
  by_contra hall
  have hle : ∀ p ∈ S, (p ^ padicValNat p u) ^ S.card ≤ M := by
    intro p hp
    exact Nat.le_of_not_lt (fun h => hall ⟨p, hp, h⟩)
  have hprod : (∏ p ∈ S, (p ^ padicValNat p u) ^ S.card) ≤ ∏ _p ∈ S, M :=
    Finset.prod_le_prod' hle
  rw [Finset.prod_pow, hu.prod_pow_padicValNat hS, Finset.prod_const] at hprod
  have hlt : M ^ S.card < u ^ S.card :=
    Nat.pow_lt_pow_left hgt (Finset.card_pos.mpr hS_ne).ne'
  omega

lemma exists_prime_pow_pow_ge_of_one_lt {S : Finset ℕ} (hS : IsPrimeSet S) {g : ℕ}
    (hg : IsSUnit S g) (h1 : 1 < g) :
    ∃ p ∈ S, g ≤ (p ^ padicValNat p g) ^ S.card ∧ 1 ≤ padicValNat p g := by
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hge := hg.prod_pow_padicValNat hS
    rw [hempty] at hge
    simp at hge
    omega
  obtain ⟨p, hp, hgt⟩ := exists_prime_pow_pow_gt_of_lt hS hS_ne hg (by omega : g - 1 < g)
  have hge : g ≤ (p ^ padicValNat p g) ^ S.card := by omega
  refine ⟨p, hp, hge, ?_⟩
  by_contra hv0
  have hv_eq : padicValNat p g = 0 := by omega
  rw [hv_eq, pow_zero, one_pow] at hge
  omega

/- Section 2: Step 3 — One-Step `gcd_S` Sieve -/

lemma coprime_mul_add_of_coprime {g' w' : ℕ} (hcop : Nat.Coprime g' w') (z : ℕ) :
    Nat.Coprime (g' * z + w') g' := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have hd1 : Nat.gcd (g' * z + w') g' ∣ g' := Nat.gcd_dvd_right _ _
  have hd2 : Nat.gcd (g' * z + w') g' ∣ g' * z + w' := Nat.gcd_dvd_left _ _
  have hd_mul : Nat.gcd (g' * z + w') g' ∣ g' * z := dvd_mul_of_dvd_left hd1 z
  have hd_w : Nat.gcd (g' * z + w') g' ∣ w' := by
    have := Nat.dvd_sub hd2 hd_mul
    simpa using this
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd hd1 hd_w

lemma gcdS_pow_lt_max_pow {S Aplus B : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hpos : ∀ x ∈ Aplus, 0 < x)
    (hsum : ∀ x ∈ Aplus, ∀ y ∈ Aplus, x ≠ y → IsSUnit S (x + y))
    (hcop : ∀ p ∈ S, ∃ w ∈ Aplus, ¬ p ∣ w)
    (hBA : B ⊆ Aplus) (hB : B.Nonempty) (hB_card : S.card + 1 ≤ B.card) :
    (gcdS S B hB) ^ (S.card ^ 2 + 1) < (B.max' hB) ^ (S.card ^ 2) := by
  classical
  set s := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  set g := gcdS S B hB
  have hg_pos : 0 < g := gcdS_pos hS hB
  have hbmax2 : 2 ≤ B.max' hB := by
    have hcard1 : 1 < B.card := by omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard1
    have hx_pos : 0 < x := hpos x (hBA hx)
    have hy_pos : 0 < y := hpos y (hBA hy)
    have hx_le : x ≤ B.max' hB := Finset.le_max' B x hx
    have hy_le : y ≤ B.max' hB := Finset.le_max' B y hy
    omega
  by_cases hg1 : g ≤ 1
  · have hg_eq : g = 1 := by omega
    rw [hg_eq, one_pow]
    have h2 : 1 < 2 ^ (s ^ 2) := Nat.one_lt_pow (by nlinarith) (by decide)
    have hle : 2 ^ (s ^ 2) ≤ (B.max' hB) ^ (s ^ 2) := Nat.pow_le_pow_left hbmax2 _
    omega
  have hg_gt1 : 1 < g := by omega
  obtain ⟨p_star, hp_star, hp_star_ge, hp_star_vpos⟩ :=
    exists_prime_pow_pow_ge_of_one_lt hS (gcdS_isSUnit hS hB) hg_gt1
  obtain ⟨w, hw, hw_ndvd⟩ := hcop p_star hp_star
  have hw_not_B : w ∉ B := by
    intro hwB
    have hgdvd : g ∣ w := gcdS_dvd hS hB hwB (hpos w hw).ne'
    have hp_dvd_g : p_star ∣ g :=
      (dvd_pow_self p_star (Nat.lt_of_lt_of_le Nat.zero_lt_one hp_star_vpos).ne').trans
        pow_padicValNat_dvd
    exact hw_ndvd (hp_dvd_g.trans hgdvd)
  set h := Nat.gcd g w
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left w hg_pos
  set g' := g / h
  set w' := w / h
  have hmul_g : h * g' = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g w)
  have hmul_w : h * w' = w := Nat.mul_div_cancel' (Nat.gcd_dvd_right g w)
  have hcop_gw : Nat.Coprime g' w' := Nat.coprime_div_gcd_div_gcd hh_pos
  have hg'_pos : 0 < g' := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.gcd_dvd_left g w)) hh_pos
  have hg'_pow_ge : g ≤ g' ^ s := by
    have hp_ndvd_h : ¬ p_star ∣ h := fun hd => hw_ndvd (hd.trans (Nat.gcd_dvd_right g w))
    have hcop_ph : Nat.Coprime (p_star ^ padicValNat p_star g) h :=
      ((hS p_star hp_star).coprime_iff_not_dvd.mpr hp_ndvd_h).pow_left _
    have hdvd_prod : p_star ^ padicValNat p_star g ∣ h * g' := by
      rw [hmul_g]
      exact pow_padicValNat_dvd
    have hdvd_g' : p_star ^ padicValNat p_star g ∣ g' :=
      hcop_ph.dvd_of_dvd_mul_left hdvd_prod
    have hle_g' : p_star ^ padicValNat p_star g ≤ g' := Nat.le_of_dvd hg'_pos hdvd_g'
    exact hp_star_ge.trans (Nat.pow_le_pow_left hle_g' s)
  have hw'_pos : 0 < w' :=
    Nat.div_pos (Nat.le_of_dvd (hpos w hw) (Nat.gcd_dvd_right g w)) hh_pos
  let uOf : ℕ → ℕ := fun y => g' * (y / g) + w'
  have hu_prop : ∀ y ∈ B, IsSUnit S (uOf y) ∧ g' < uOf y ∧ Nat.Coprime (uOf y) g' := by
    intro y hy
    have hyA : y ∈ Aplus := hBA hy
    have hy_ne_w : y ≠ w := fun heq => hw_not_B (heq ▸ hy)
    have hgdvd_y : g ∣ y := gcdS_dvd hS hB hy (hpos y hyA).ne'
    have hzy_pos : 0 < y / g := Nat.div_pos (Nat.le_of_dvd (hpos y hyA) hgdvd_y) hg_pos
    have hmul_u : h * uOf y = y + w := by
      dsimp [uOf]
      calc
        h * (g' * (y / g) + w') = (h * g') * (y / g) + h * w' := by ring
        _ = g * (y / g) + w := by rw [hmul_g, hmul_w]
        _ = y + w := by rw [Nat.mul_div_cancel' hgdvd_y]
    have hu_gt : g' < uOf y := by
      dsimp [uOf]
      nlinarith
    have hu_unit : IsSUnit S (uOf y) :=
      (hsum y hyA w hw hy_ne_w).of_dvd ⟨h, hmul_u.symm.trans (mul_comm _ _)⟩ (by omega)
    exact ⟨hu_unit, hu_gt, coprime_mul_add_of_coprime hcop_gw (y / g)⟩
  have hq_exists : ∀ y ∈ B, ∃ q ∈ S, g' < (q ^ padicValNat q (uOf y)) ^ s := by
    intro y hy
    obtain ⟨hu_unit, hu_gt, _⟩ := hu_prop y hy
    exact exists_prime_pow_pow_gt_of_lt hS hS_ne hu_unit hu_gt
  let qFn : ℕ → ℕ := fun y => if hy : y ∈ B then Classical.choose (hq_exists y hy) else 0
  have hqFn_maps : ∀ y ∈ B, qFn y ∈ S := by
    intro y hy
    simp only [qFn, dif_pos hy]
    exact (Classical.choose_spec (hq_exists y hy)).1
  have hcard_mul : S.card * 1 < B.card := by omega
  obtain ⟨q, hqS, hfiber_gt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hqFn_maps hcard_mul
  obtain ⟨a, ha_fib, b, hb_fib, hab_ne⟩ := Finset.one_lt_card.mp hfiber_gt
  have hpair_ordered : ∃ y₁ ∈ B, ∃ y₂ ∈ B, y₁ < y₂ ∧ qFn y₁ = q ∧ qFn y₂ = q := by
    have haB : a ∈ B := (Finset.mem_filter.mp ha_fib).1
    have hbB : b ∈ B := (Finset.mem_filter.mp hb_fib).1
    have haq : qFn a = q := (Finset.mem_filter.mp ha_fib).2
    have hbq : qFn b = q := (Finset.mem_filter.mp hb_fib).2
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, haB, b, hbB, hlt, haq, hbq⟩
    · exact ⟨b, hbB, a, haB, hgt, hbq, haq⟩
  obtain ⟨y₁, hy₁B, y₂, hy₂B, hy_lt, hq₁, hq₂⟩ := hpair_ordered
  have hqy₁_gt : g' < (q ^ padicValNat q (uOf y₁)) ^ s := by
    have hspec := (Classical.choose_spec (hq_exists y₁ hy₁B)).2
    have hchoose_eq : Classical.choose (hq_exists y₁ hy₁B) = q := by
      simpa [qFn, hy₁B] using hq₁
    rwa [hchoose_eq] at hspec
  have hqy₂_gt : g' < (q ^ padicValNat q (uOf y₂)) ^ s := by
    have hspec := (Classical.choose_spec (hq_exists y₂ hy₂B)).2
    have hchoose_eq : Classical.choose (hq_exists y₂ hy₂B) = q := by
      simpa [qFn, hy₂B] using hq₂
    rwa [hchoose_eq] at hspec
  set e := min (padicValNat q (uOf y₁)) (padicValNat q (uOf y₂))
  set Q := q ^ e
  have hQs_gt : g' < Q ^ s := by
    rcases min_choice (padicValNat q (uOf y₁)) (padicValNat q (uOf y₂)) with he1 | he2
    · simpa [Q, e, he1] using hqy₁_gt
    · simpa [Q, e, he2] using hqy₂_gt
  have hQs2_gt : g < Q ^ (s ^ 2) := by
    have hlt_pow : g' ^ s < (Q ^ s) ^ s := Nat.pow_lt_pow_left hQs_gt (by omega : s ≠ 0)
    have hpow_eq : (Q ^ s) ^ s = Q ^ (s ^ 2) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow_eq] at hlt_pow
    exact lt_of_le_of_lt hg'_pow_ge hlt_pow
  have he_pos : 1 ≤ e := by
    by_contra he0
    have he_eq : e = 0 := by omega
    have hQ1 : Q = 1 := by simp [Q, he_eq]
    rw [hQ1, one_pow] at hQs2_gt
    omega
  have hqPrime : Nat.Prime q := hS q hqS
  have hcop_Qg' : Nat.Coprime Q g' := by
    have hcop_u₁ : Nat.Coprime (uOf y₁) g' := (hu_prop y₁ hy₁B).2.2
    have hv₁_ne : padicValNat q (uOf y₁) ≠ 0 := by
      have : 1 ≤ padicValNat q (uOf y₁) := he_pos.trans (min_le_left _ _)
      omega
    have hq_dvd_u₁ : q ∣ uOf y₁ :=
      (dvd_pow_self q hv₁_ne).trans pow_padicValNat_dvd
    have hq_ndvd_g' : ¬ q ∣ g' := fun hd =>
      hqPrime.not_dvd_one (hcop_u₁.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_u₁ hd)
    exact (hqPrime.coprime_iff_not_dvd.mpr hq_ndvd_g').pow_left e
  have hQ_dvd_u₁ : Q ∣ uOf y₁ :=
    (Nat.pow_dvd_pow q (min_le_left _ _)).trans pow_padicValNat_dvd
  have hQ_dvd_u₂ : Q ∣ uOf y₂ :=
    (Nat.pow_dvd_pow q (min_le_right _ _)).trans pow_padicValNat_dvd
  have hgdvd₁ : g ∣ y₁ := gcdS_dvd hS hB hy₁B (hpos y₁ (hBA hy₁B)).ne'
  have hgdvd₂ : g ∣ y₂ := gcdS_dvd hS hB hy₂B (hpos y₂ (hBA hy₂B)).ne'
  have hz₁_pos : 0 < y₁ / g := Nat.div_pos (Nat.le_of_dvd (hpos y₁ (hBA hy₁B)) hgdvd₁) hg_pos
  have hz_lt : y₁ / g < y₂ / g := by
    have hmul_lt : g * (y₁ / g) < g * (y₂ / g) := by
      rw [Nat.mul_div_cancel' hgdvd₁, Nat.mul_div_cancel' hgdvd₂]
      exact hy_lt
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hu_sub : uOf y₂ - uOf y₁ = g' * (y₂ / g - y₁ / g) := by
    dsimp [uOf]
    rw [Nat.mul_sub_left_distrib]
    have hle_mul : g' * (y₁ / g) ≤ g' * (y₂ / g) := Nat.mul_le_mul_left g' (le_of_lt hz_lt)
    omega
  have hQ_dvd_diff : Q ∣ (y₂ / g - y₁ / g) := by
    have hdvd_sub : Q ∣ uOf y₂ - uOf y₁ := Nat.dvd_sub hQ_dvd_u₂ hQ_dvd_u₁
    rw [hu_sub] at hdvd_sub
    exact hcop_Qg'.dvd_of_dvd_mul_left hdvd_sub
  have hQ_lt_z₂ : Q < y₂ / g := by
    have hQ_le : Q ≤ y₂ / g - y₁ / g :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hz_lt) hQ_dvd_diff
    omega
  have hgQ_lt_max : g * Q < B.max' hB := by
    have hlt_y₂ : g * Q < y₂ := by
      calc
        g * Q < g * (y₂ / g) := Nat.mul_lt_mul_of_pos_left hQ_lt_z₂ hg_pos
        _ = y₂ := Nat.mul_div_cancel' hgdvd₂
    exact lt_of_lt_of_le hlt_y₂ (Finset.le_max' B y₂ hy₂B)
  calc
    g ^ (s ^ 2 + 1) = g ^ (s ^ 2) * g := by rw [pow_succ]
    _ < g ^ (s ^ 2) * Q ^ (s ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hQs2_gt (pow_pos hg_pos _)
    _ = (g * Q) ^ (s ^ 2) := (Nat.mul_pow g Q (s ^ 2)).symm
    _ < (B.max' hB) ^ (s ^ 2) := Nat.pow_lt_pow_left hgQ_lt_max (by nlinarith)

lemma bucket_card_bound {S Aplus B : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hpos : ∀ x ∈ Aplus, 0 < x)
    (hsum : ∀ x ∈ Aplus, ∀ y ∈ Aplus, x ≠ y → IsSUnit S (x + y))
    (hcop : ∀ p ∈ S, ∃ w ∈ Aplus, ¬ p ∣ w)
    (hBA : B ⊆ Aplus) {L : ℝ} (hL_pos : 0 < L)
    (hlog : ∀ x ∈ B, L ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (1 + 1 / (64 * (S.card : ℝ) * ((S.card : ℝ) ^ 2 + 1))) * L) :
    B.card ≤ 5000 * S.card ^ 4 := by
  set s := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  by_cases hB_small : B.card ≤ s
  · have hs4 := s4_bound_aux hs
    omega
  have hB_card : s + 1 ≤ B.card := by omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hB_pos : ∀ x ∈ B, 0 < x := fun x hx => hpos x (hBA hx)
  have hB_sum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → IsSUnit S (x + y) :=
    fun x hx y hy hne => hsum x (hBA hx) y (hBA hy) hne
  set g := gcdS S B hB_ne
  have hg_pos : 0 < g := gcdS_pos hS hB_ne
  have hpow_lt : g ^ (s ^ 2 + 1) < (B.max' hB_ne) ^ (s ^ 2) :=
    gcdS_pow_lt_max_pow hS hS_ne hpos hsum hcop hBA hB_ne hB_card
  set η₀ : ℝ := 1 / (64 * (s : ℝ) * ((s : ℝ) ^ 2 + 1))
  have hlog_g_lt : ((s : ℝ) ^ 2 + 1) * Real.log (g : ℝ) < (s : ℝ) ^ 2 * (1 + η₀) * L := by
    have hlog_pow : Real.log ((g ^ (s ^ 2 + 1) : ℕ) : ℝ) <
        Real.log (((B.max' hB_ne) ^ (s ^ 2) : ℕ) : ℝ) := by
      apply Real.log_lt_log
      · exact_mod_cast pow_pos hg_pos _
      · exact_mod_cast hpow_lt
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    have hbmax_ub : Real.log (B.max' hB_ne : ℝ) ≤ (1 + η₀) * L :=
      (hlog (B.max' hB_ne) (Finset.max'_mem B hB_ne)).2
    nlinarith
  set L' : ℝ := L - Real.log (g : ℝ)
  have hL'_lb : L / (2 * ((s : ℝ) ^ 2 + 1)) < L' := by
    have hmul : ((s : ℝ) ^ 2 + 1) * L' =
        ((s : ℝ) ^ 2 + 1) * L - ((s : ℝ) ^ 2 + 1) * Real.log (g : ℝ) := by ring
    have hgt : (1 - (s : ℝ) ^ 2 * η₀) * L < ((s : ℝ) ^ 2 + 1) * L' := by linarith
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hs2_eta : (s : ℝ) ^ 2 * η₀ ≤ (1 / 2 : ℝ) := by
      dsimp [η₀]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hhalf : (1 / 2 : ℝ) * L ≤ (1 - (s : ℝ) ^ 2 * η₀) * L := by nlinarith
    have hpos_denom : 0 < (s : ℝ) ^ 2 + 1 := by positivity
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hwidth : η₀ * L ≤ (1 / (32 * (s : ℝ))) * L' := by
    have h1 : η₀ * L ≤ 2 * ((s : ℝ) ^ 2 + 1) * η₀ * L' := by
      have hη₀_pos : 0 < η₀ := by positivity
      have hlt_mul := mul_lt_mul_of_pos_left hL'_lb (by positivity : 0 < 2 * ((s : ℝ) ^ 2 + 1) * η₀)
      have hlhs : 2 * ((s : ℝ) ^ 2 + 1) * η₀ * (L / (2 * ((s : ℝ) ^ 2 + 1))) = η₀ * L := by
        field_simp
      linarith
    have h2 : 2 * ((s : ℝ) ^ 2 + 1) * η₀ = 1 / (32 * (s : ℝ)) := by
      dsimp [η₀]
      field_simp
      ring
    rwa [h2] at h1
  set Bstar := normSet S B hB_ne
  have hBstar_card : Bstar.card = B.card := card_normSet hS hB_ne hB_pos
  rw [← hBstar_card]
  apply normalized_set_card_bound hS hS_ne
    (fun z hz => pos_of_mem_normSet hS hB_ne hB_pos hz)
    (fun z₁ hz₁ z₂ hz₂ hne => isSUnit_add_normSet hS hB_ne hB_pos hB_sum hz₁ hz₂ hne)
    (fun p hp => exists_not_dvd_normSet hS hB_ne hB_pos hp)
    (L := L')
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hgdvd : g ∣ y := gcdS_dvd hS hB_ne hy (hB_pos y hy).ne'
  have hzy_pos : 0 < y / g := Nat.div_pos (Nat.le_of_dvd (hB_pos y hy) hgdvd) hg_pos
  have hlog_div : Real.log ((y / g : ℕ) : ℝ) = Real.log (y : ℝ) - Real.log (g : ℝ) := by
    have hmul : ((g * (y / g) : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgdvd
    have hlog_mul : Real.log ((g * (y / g) : ℕ) : ℝ) =
        Real.log (g : ℝ) + Real.log ((y / g : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hg_pos.ne') (by exact_mod_cast hzy_pos.ne')]
    rw [hmul] at hlog_mul
    linarith
  have hy_bounds := hlog y hy
  constructor
  · dsimp [L']; linarith
  · dsimp [L'] at hwidth ⊢; linarith

/- Section 3: Step 1 & Step 2 — Tail scale bound `y < X₀^s` and additive log-bucketing -/

lemma orderEmb_ge_add_one {Aplus : Finset ℕ} (hpos : ∀ x ∈ Aplus, 0 < x)
    {m : ℕ} (hm : Aplus.card = m) (i : ℕ) (hi : i < m) :
    i + 1 ≤ Aplus.orderEmbOfFin hm ⟨i, hi⟩ := by
  induction i with
  | zero =>
    have hmem := Finset.orderEmbOfFin_mem Aplus hm ⟨0, hi⟩
    exact hpos _ hmem
  | succ k ih =>
    have hk : k < m := by omega
    have hprev := ih hk
    have hlt : Aplus.orderEmbOfFin hm ⟨k, hk⟩ < Aplus.orderEmbOfFin hm ⟨k + 1, hi⟩ :=
      (Aplus.orderEmbOfFin hm).strictMono (by exact Nat.lt_succ_self k)
    omega

lemma tail_scale_bound {S Aplus : Finset ℕ} (hS : IsPrimeSet S)
    (hpos : ∀ x ∈ Aplus, 0 < x)
    (hsum : ∀ x ∈ Aplus, ∀ y ∈ Aplus, x ≠ y → IsSUnit S (x + y))
    (hm_ge : S.card + 2 ≤ Aplus.card) :
    ∀ y ∈ Aplus, y < (Aplus.orderEmbOfFin rfl ⟨S.card, by omega⟩) ^ S.card := by
  classical
  let emb := Aplus.orderEmbOfFin rfl
  set X₀ : ℕ := emb ⟨S.card, by omega⟩
  by_contra hnot
  set ymax : ℕ := emb ⟨Aplus.card - 1, by omega⟩
  have hy_ge : X₀ ^ S.card ≤ ymax := by
    have hex : ∃ y ∈ Aplus, X₀ ^ S.card ≤ y := by
      by_contra hall
      exact hnot (fun y hy => Nat.lt_of_not_ge (fun h => hall ⟨y, hy, h⟩))
    obtain ⟨y, hyA, hy_lb⟩ := hex
    have hrange : y ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hyA
    rcases hrange with ⟨idx, rfl⟩
    have hle_last : emb idx ≤ ymax :=
      emb.monotone (Fin.mk_le_mk.mpr (by omega))
    exact hy_lb.trans hle_last
  have hymax_mem : ymax ∈ Aplus := Finset.orderEmbOfFin_mem Aplus rfl ⟨Aplus.card - 1, by omega⟩
  let I := Finset.range (S.card + 1)
  have hp_for_i : ∀ i (hi : i ∈ I),
      ∃ p ∈ S, X₀ < p ^ padicValNat p (ymax + emb ⟨i,
        lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)⟩) := by
    intro i hi
    have hi_lt : i < S.card + 1 := Finset.mem_range.mp hi
    set ai : ℕ := emb ⟨i, lt_of_lt_of_le hi_lt (by omega)⟩
    have hai_mem : ai ∈ Aplus := Finset.orderEmbOfFin_mem Aplus rfl _
    have hai_lt_ymax : ai < ymax :=
      emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hai_pos : 0 < ai := hpos ai hai_mem
    have hsum_unit : IsSUnit S (ymax + ai) := hsum ymax hymax_mem ai hai_mem hai_lt_ymax.ne'
    have hsum_gt : X₀ ^ S.card < ymax + ai := by omega
    exact exists_prime_pow_gt_of_pow_lt hS hsum_unit hsum_gt
  let pFn : ℕ → ℕ := fun i => if hi : i ∈ I then Classical.choose (hp_for_i i hi) else 0
  have hpFn_maps : ∀ i ∈ I, pFn i ∈ S := by
    intro i hi
    simp only [pFn, dif_pos hi]
    exact (Classical.choose_spec (hp_for_i i hi)).1
  have hcard_mul : S.card * 1 < I.card := by simp [I]
  obtain ⟨p, _hpS, hfib_gt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hpFn_maps hcard_mul
  obtain ⟨u, hu_fib, v, hv_fib, huv_ne⟩ := Finset.one_lt_card.mp hfib_gt
  have hpair_ord : ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ < i₂ ∧ pFn i₁ = p ∧ pFn i₂ = p := by
    have huI : u ∈ I := (Finset.mem_filter.mp hu_fib).1
    have hvI : v ∈ I := (Finset.mem_filter.mp hv_fib).1
    have hup : pFn u = p := (Finset.mem_filter.mp hu_fib).2
    have hvp : pFn v = p := (Finset.mem_filter.mp hv_fib).2
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · exact ⟨u, huI, v, hvI, hlt, hup, hvp⟩
    · exact ⟨v, hvI, u, huI, hgt, hvp, hup⟩
  obtain ⟨i₁, hi₁I, i₂, hi₂I, hi_lt, hp₁, hp₂⟩ := hpair_ord
  have hi₁_lt : i₁ < S.card + 1 := Finset.mem_range.mp hi₁I
  have hi₂_lt : i₂ < S.card + 1 := Finset.mem_range.mp hi₂I
  set a₁ : ℕ := emb ⟨i₁, lt_of_lt_of_le hi₁_lt (by omega)⟩
  set a₂ : ℕ := emb ⟨i₂, lt_of_lt_of_le hi₂_lt (by omega)⟩
  have hgt₁ : X₀ < p ^ padicValNat p (ymax + a₁) := by
    have hspec := (Classical.choose_spec (hp_for_i i₁ hi₁I)).2
    have hch : Classical.choose (hp_for_i i₁ hi₁I) = p := by simpa [pFn, hi₁I] using hp₁
    rwa [hch] at hspec
  have hgt₂ : X₀ < p ^ padicValNat p (ymax + a₂) := by
    have hspec := (Classical.choose_spec (hp_for_i i₂ hi₂I)).2
    have hch : Classical.choose (hp_for_i i₂ hi₂I) = p := by simpa [pFn, hi₂I] using hp₂
    rwa [hch] at hspec
  set e := min (padicValNat p (ymax + a₁)) (padicValNat p (ymax + a₂))
  have hpe_gt : X₀ < p ^ e := by
    rcases min_choice (padicValNat p (ymax + a₁)) (padicValNat p (ymax + a₂)) with he1 | he2
    · simpa [e, he1] using hgt₁
    · simpa [e, he2] using hgt₂
  have hdvd₁ : p ^ e ∣ ymax + a₁ :=
    (Nat.pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd
  have hdvd₂ : p ^ e ∣ ymax + a₂ :=
    (Nat.pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd
  have hdvd_diff : p ^ e ∣ a₂ - a₁ := by
    have hsub : (ymax + a₂) - (ymax + a₁) = a₂ - a₁ := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdvd₂ hdvd₁
  have ha_lt : a₁ < a₂ := emb.strictMono (Fin.mk_lt_mk.mpr hi_lt)
  have ha₂_le_X₀ : a₂ ≤ X₀ := by
    dsimp [a₂, X₀]
    exact emb.monotone (Fin.mk_le_mk.mpr (by omega))
  have hpe_le : p ^ e ≤ a₂ - a₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt ha_lt) hdvd_diff
  omega

lemma aplus_card_bound {S Aplus : Finset ℕ} (hS : IsPrimeSet S) (hS_ne : S.Nonempty)
    (hpos : ∀ x ∈ Aplus, 0 < x)
    (hsum : ∀ x ∈ Aplus, ∀ y ∈ Aplus, x ≠ y → IsSUnit S (x + y))
    (hcop : ∀ p ∈ S, ∃ w ∈ Aplus, ¬ p ∣ w) :
    Aplus.card ≤ 645000 * S.card ^ 8 := by
  classical
  set s := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs2_le : s ≤ s ^ 2 := by nlinarith
  have hs4_le : s ^ 2 ≤ s ^ 4 := by nlinarith
  have hs8_le : s ^ 4 ≤ s ^ 8 := by nlinarith
  by_cases hm_small : Aplus.card ≤ s + 1
  · omega
  have hm_ge : s + 2 ≤ Aplus.card := by omega
  let emb := Aplus.orderEmbOfFin rfl
  set X₀ := emb ⟨s, by omega⟩
  have hX₀_ge2 : 2 ≤ X₀ := by
    have hge := orderEmb_ge_add_one hpos rfl s (by omega)
    dsimp [X₀, emb]
    omega
  have htail_lt : ∀ y ∈ Aplus, y < X₀ ^ s := tail_scale_bound hS hpos hsum hm_ge
  set A_head := Aplus.filter (fun y => y < X₀)
  set A_tail := Aplus.filter (fun y => ¬ y < X₀)
  have hpart : A_head.card + A_tail.card = Aplus.card :=
    Finset.card_filter_add_card_filter_not _
  have hhead_card : A_head.card ≤ s := by
    let headImg := (Finset.univ : Finset (Fin s)).image
      (fun i : Fin s => emb ⟨i.1, by omega⟩)
    have hsub : A_head ⊆ headImg := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyA, hy_lt⟩
      have hrange : y ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hyA
      rcases hrange with ⟨k, rfl⟩
      have hk_lt : k.1 < s := by
        by_contra hk_ge
        have hle : X₀ ≤ emb k := emb.monotone (Fin.mk_le_mk.mpr (by omega))
        omega
      exact Finset.mem_image.mpr ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, by simp⟩
    calc
      A_head.card ≤ headImg.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := by simp
  set L₀ : ℝ := Real.log (X₀ : ℝ)
  have hL₀_pos : 0 < L₀ := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < X₀)
  set η₀ : ℝ := 1 / (64 * (s : ℝ) * ((s : ℝ) ^ 2 + 1))
  set δ₀ : ℝ := η₀ * L₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  set J : ℕ := 64 * s ^ 2 * (s ^ 2 + 1)
  let bucket : ℕ → Finset ℕ := fun j =>
    A_tail.filter (fun y =>
      L₀ + (j : ℝ) * δ₀ ≤ Real.log (y : ℝ) ∧
      Real.log (y : ℝ) ≤ (1 + η₀) * (L₀ + (j : ℝ) * δ₀))
  have htail_cover : A_tail ⊆ (Finset.range J).biUnion bucket := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyA, hy_not_lt⟩
    have hy_ge : X₀ ≤ y := Nat.le_of_not_lt hy_not_lt
    have hy_lt : y < X₀ ^ s := htail_lt y hyA
    have hlog_ge : L₀ ≤ Real.log (y : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < X₀))
      exact_mod_cast hy_ge
    have hlog_lt : Real.log (y : ℝ) < (s : ℝ) * L₀ := by
      have h1 : Real.log (y : ℝ) < Real.log ((X₀ ^ s : ℕ) : ℝ) := by
        apply Real.log_lt_log (by exact_mod_cast (hpos y hyA))
        exact_mod_cast hy_lt
      simpa [L₀, Nat.cast_pow, Real.log_pow] using h1
    set j : ℕ := ⌊(Real.log (y : ℝ) - L₀) / δ₀⌋₊
    have hnonneg : 0 ≤ (Real.log (y : ℝ) - L₀) / δ₀ :=
      div_nonneg (by linarith) (le_of_lt hδ₀_pos)
    have hj_lt : j < J := by
      have hJ_pos : 0 < J := by positivity
      rw [Nat.floor_lt hnonneg]
      rw [div_lt_iff₀ hδ₀_pos]
      have hJδ : (J : ℝ) * δ₀ = (s : ℝ) * L₀ := by
        dsimp [J, δ₀, η₀]
        push_cast
        field_simp
      linarith
    have hj_lb : L₀ + (j : ℝ) * δ₀ ≤ Real.log (y : ℝ) := by
      have hfl : (j : ℝ) ≤ (Real.log (y : ℝ) - L₀) / δ₀ := Nat.floor_le hnonneg
      rw [le_div_iff₀ hδ₀_pos] at hfl
      linarith
    have hj_ub : Real.log (y : ℝ) ≤ (1 + η₀) * (L₀ + (j : ℝ) * δ₀) := by
      have hlt_succ : (Real.log (y : ℝ) - L₀) / δ₀ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hδ₀_pos] at hlt_succ
      have h1 : Real.log (y : ℝ) ≤ L₀ + (j : ℝ) * δ₀ + δ₀ := by linarith
      have h2 : δ₀ ≤ η₀ * (L₀ + (j : ℝ) * δ₀) := by
        dsimp [δ₀]
        have : 0 ≤ η₀ * ((j : ℝ) * δ₀) := by positivity
        linarith
      linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hy, hj_lb, hj_ub⟩⟩
  have htail_card : A_tail.card ≤ J * (5000 * s ^ 4) := by
    calc
      A_tail.card ≤ ((Finset.range J).biUnion bucket).card := Finset.card_le_card htail_cover
      _ ≤ ∑ j ∈ Finset.range J, (bucket j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range J, (5000 * s ^ 4) := by
          apply Finset.sum_le_sum
          intro j _
          have hLj_pos : 0 < L₀ + (j : ℝ) * δ₀ := by positivity
          have hsubA : bucket j ⊆ Aplus := by
            intro y hy
            exact (Finset.mem_filter.mp (Finset.mem_of_mem_filter y hy)).1
          exact bucket_card_bound hS hS_ne hpos hsum hcop hsubA hLj_pos
            (fun y hy => (Finset.mem_filter.mp hy).2)
      _ = J * (5000 * s ^ 4) := by simp
  have hJ_le : J ≤ 128 * s ^ 4 := by
    dsimp [J]
    nlinarith
  have hprod_le : J * (5000 * s ^ 4) ≤ 640000 * s ^ 8 := by
    calc
      J * (5000 * s ^ 4) ≤ (128 * s ^ 4) * (5000 * s ^ 4) :=
        Nat.mul_le_mul_right _ hJ_le
      _ = 640000 * s ^ 8 := by ring
  omega

/- Section 4: Step 0 & Main Theorem — Arbitrary `A : Finset ℕ` and asymptotic `Tendsto` -/

theorem finset_card_le_poly_primeFactors (A : Finset ℕ) :
    A.card ≤ 650000 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1) ^ 8 := by
  classical
  set P_A : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)
  set s₀ : ℕ := P_A.primeFactors.card
  have hs₀_pow : 1 ≤ (s₀ + 1) ^ 8 := Nat.one_le_pow 8 (s₀ + 1) (by omega)
  set A₀ := A.erase 0
  have hcard_erase : A.card ≤ A₀.card + 1 := by
    have hsub0 : A ⊆ insert 0 A₀ := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Finset.mem_insert_self 0 A₀
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx0, hx⟩)
    exact (Finset.card_le_card hsub0).trans (Finset.card_insert_le 0 A₀)
  by_cases hA₀_small : A₀.card ≤ 1
  · omega
  have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by omega)
  have hA₀_pos : ∀ x ∈ A₀, 0 < x := by
    intro x hx
    exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hx)
  have hPA_ne : P_A ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro ⟨a, b⟩ hx
    rcases Finset.mem_offDiag.mp hx with ⟨_, _, hne⟩
    dsimp
    omega
  set P₀ : ℕ := ∏ x ∈ A₀.offDiag, (x.1 + x.2)
  have hP₀_dvd : P₀ ∣ P_A := by
    have hsub : A₀.offDiag ⊆ A.offDiag := Finset.offDiag_mono (Finset.erase_subset 0 A)
    exact Finset.prod_dvd_prod_of_subset A₀.offDiag A.offDiag (fun ⟨a, b⟩ => a + b) hsub
  have hpf_sub : P₀.primeFactors ⊆ P_A.primeFactors := Nat.primeFactors_mono hP₀_dvd hPA_ne
  set S : Finset ℕ := insert 2 P₀.primeFactors
  have hS_prime : IsPrimeSet S := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp'
  have hS_ne : S.Nonempty := ⟨2, Finset.mem_insert_self 2 _⟩
  have hS_card : S.card ≤ s₀ + 1 := by
    calc
      S.card ≤ P₀.primeFactors.card + 1 := Finset.card_insert_le _ _
      _ ≤ s₀ + 1 := Nat.add_le_add_right (Finset.card_le_card hpf_sub) 1
  have hP₀_ne : P₀ ≠ 0 := by
    apply (Finset.prod_pos _).ne'
    intro x hx
    rcases Finset.mem_offDiag.mp hx with ⟨hx1, _, _⟩
    exact Nat.add_pos_left (hA₀_pos x.1 hx1) x.2
  have hA₀_sum : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → IsSUnit S (x + y) := by
    intro x hx y hy hne
    have hxy_ne : x + y ≠ 0 := (Nat.add_pos_left (hA₀_pos x hx) y).ne'
    have hmem_off : (x, y) ∈ A₀.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩
    have hdvd : x + y ∣ P₀ := by
      simpa [P₀] using Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) hmem_off
    refine ⟨hxy_ne, ?_⟩
    exact (Nat.primeFactors_mono hdvd hP₀_ne).trans (Finset.subset_insert 2 _)
  set Aplus := normSet S A₀ hA₀_ne
  have hAplus_card : Aplus.card = A₀.card := card_normSet hS_prime hA₀_ne hA₀_pos
  have hbound_Aplus : Aplus.card ≤ 645000 * S.card ^ 8 :=
    aplus_card_bound hS_prime hS_ne
      (fun z hz => pos_of_mem_normSet hS_prime hA₀_ne hA₀_pos hz)
      (fun z₁ hz₁ z₂ hz₂ hne =>
        isSUnit_add_normSet hS_prime hA₀_ne hA₀_pos hA₀_sum hz₁ hz₂ hne)
      (fun p hp => exists_not_dvd_normSet hS_prime hA₀_ne hA₀_pos hp)
  have hpow8 : S.card ^ 8 ≤ (s₀ + 1) ^ 8 := Nat.pow_le_pow_left hS_card 8
  have hA₀_bound : A₀.card ≤ 645000 * (s₀ + 1) ^ 8 := by
    rw [← hAplus_card]
    exact hbound_Aplus.trans (Nat.mul_le_mul_left 645000 hpow8)
  omega

/-- Complete proof of Erdős Problem 126 from `finset_card_le_poly_primeFactors`. -/
theorem erdos_126_tendsto (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set K : ℕ := max 1 ⌈B⌉₊
  have hK_ge1 : 1 ≤ K := le_max_left 1 _
  have hB_le_K : B ≤ (K : ℝ) := by
    calc
      B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 ⌈B⌉₊
  have hlim_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 8 / (n : ℝ)) atTop (nhds 0) := by
    have hreal := Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero
    have hsimp : (fun x : ℝ => Real.log x ^ 8 / (1 * x + 0)) =
        (fun x : ℝ => Real.log x ^ 8 / x) := by
      ext x; ring
    rw [hsimp] at hreal
    exact hreal.comp tendsto_natCast_atTop_atTop
  set ε : ℝ := 1 / (650000 * (2 * (K : ℝ)) ^ 8 + 1)
  have hε_pos : 0 < ε := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 8 / (n : ℝ) < ε :=
    (tendsto_order.mp hlim_nat).2 ε hε_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 3, ?_⟩
  intro n hn
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ 3).trans hn
  have hn_3 : 3 ≤ n := (le_max_right N₀ 3).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < (3 : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have hlt_n : Real.exp 1 < (n : ℝ) := h3.trans_le (by exact_mod_cast hn_3)
    simpa using Real.log_lt_log (Real.exp_pos 1) hlt_n
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set m : ℕ := ⌈(K : ℝ) * Real.log (n : ℝ)⌉₊
  have hm_mem : ∀ A : Finset ℕ, A.card = n →
      m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
    intro A hA_card
    by_contra hlt
    set s₀ := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card
    have hs₀_le_m : s₀ + 1 ≤ m := by omega
    have hm_lt : (m : ℝ) < (K : ℝ) * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_lt : 1 < (K : ℝ) * Real.log (n : ℝ) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      nlinarith
    have hs₀_real_lt : ((s₀ + 1 : ℕ) : ℝ) < 2 * (K : ℝ) * Real.log (n : ℝ) := by
      have : ((s₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs₀_le_m
      linarith
    have hpow_lt : ((s₀ + 1 : ℕ) : ℝ) ^ 8 < (2 * (K : ℝ) * Real.log (n : ℝ)) ^ 8 :=
      pow_lt_pow_left₀ hs₀_real_lt (by positivity) (by decide)
    have hcomb_nat := finset_card_le_poly_primeFactors A
    rw [hA_card] at hcomb_nat
    have hcomb_real : (n : ℝ) ≤ 650000 * ((s₀ + 1 : ℕ) : ℝ) ^ 8 := by
      exact_mod_cast hcomb_nat
    have hn_lt_log : (n : ℝ) < 650000 * (2 * (K : ℝ)) ^ 8 * Real.log (n : ℝ) ^ 8 := by
      have hrew : (2 * (K : ℝ) * Real.log (n : ℝ)) ^ 8 =
          (2 * (K : ℝ)) ^ 8 * Real.log (n : ℝ) ^ 8 := by ring
      rw [hrew] at hpow_lt
      nlinarith
    have hsmall_n := hN₀ n hn_N₀
    rw [div_lt_iff₀ hn_pos] at hsmall_n
    have hε_mul : ε * (650000 * (2 * (K : ℝ)) ^ 8) < 1 := by
      dsimp [ε]
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith
    have hcontra : Real.log (n : ℝ) ^ 8 < ε * (650000 * (2 * (K : ℝ)) ^ 8) * Real.log (n : ℝ) ^ 8 := by
      calc
        Real.log (n : ℝ) ^ 8 < ε * (n : ℝ) := hsmall_n
        _ < ε * (650000 * (2 * (K : ℝ)) ^ 8 * Real.log (n : ℝ) ^ 8) :=
            mul_lt_mul_of_pos_left hn_lt_log hε_pos
        _ = ε * (650000 * (2 * (K : ℝ)) ^ 8) * Real.log (n : ℝ) ^ 8 := by ring
    have hlog8_pos : 0 < Real.log (n : ℝ) ^ 8 := pow_pos hlogn_pos 8
    nlinarith
  have hm_le_fn : m ≤ f n := (hf n).2 hm_mem
  have hK_log_le : (K : ℝ) * Real.log (n : ℝ) ≤ (f n : ℝ) := by
    calc
      (K : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      _ ≤ (f n : ℝ) := by exact_mod_cast hm_le_fn
  have hK_le_div : (K : ℝ) ≤ (f n : ℝ) / Real.log (n : ℝ) :=
    (le_div_iff₀ hlogn_pos).mpr hK_log_le
  linarith

end Erdos126
