import Submission.Deficit
import Submission.Height

/-! # Only polynomially many elements of a smooth-sum set can lie far from a fixed one -/

namespace Erdos126
open Finset

private lemma far_gap {p a y z k : ℕ} (hp : Nat.Prime p) (ha : 0 < a)
    (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z) (hk : 0 < k)
    (h1 : (2 * a).factorization p + k ≤ (a + y).factorization p)
    (h2 : (2 * a).factorization p + k ≤ (a + z).factorization p) :
    (y + z).factorization p + k ≤ (Nat.dist y z).factorization p := by
  let e := (2 * a).factorization p
  have dy : p ^ (e + k) ∣ a + y :=
    (hp.pow_dvd_iff_le_factorization (add_pos ha hy).ne').2 h1
  have dz : p ^ (e + k) ∣ a + z :=
    (hp.pow_dvd_iff_le_factorization (add_pos ha hz).ne').2 h2
  have dd : p ^ (e + k) ∣ Nat.dist y z := by
    rw [← Nat.dist_add_add_left a y z, Nat.dist]
    exact Nat.dvd_add (Nat.dvd_sub dy dz) (Nat.dvd_sub dz dy)
  have hs : (y + z).factorization p ≤ e := by
    by_contra! h
    have ds : p ^ (e + 1) ∣ y + z :=
      (hp.pow_dvd_iff_le_factorization (add_pos hy hz).ne').2 h
    have dp : p ^ (e + 1) ∣ p ^ (e + k) := pow_dvd_pow p (by omega)
    have da : p ^ (e + 1) ∣ 2 * a := by
      rw [show 2 * a = (a + y) + (a + z) - (y + z) by omega]
      exact Nat.dvd_sub (dvd_trans dp (Nat.dvd_add dy dz)) ds
    have : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega : 2 * a ≠ 0)).1 da
    omega
  exact (Nat.add_le_add_right hs k).trans
    ((hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hyz).ne').1 dd)

/-- Count only the powers on top of those already present in `2 * a`. -/
private def extraPow (a b p : ℕ) : ℕ :=
  (a + b).factorization p - (2 * a).factorization p

private lemma extraPow_sum (a b : ℕ) (S : Finset ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : (a + b).primeFactors ⊆ S) :
    pdist a b / 2 ≤ ∑ p ∈ S, (extraPow a b p : ℝ) * Real.log p := by
  let g := a.gcd b
  let d := (a + b).gcd (2 * a)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (add_pos ha hb)
  have hg₁ : g ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)
  have hg₂ : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)
  have hsab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hdS := (Nat.primeFactors_mono (Nat.gcd_dvd_left (a+b) (2*a)) hsab).trans hs
  have hdfac (p : ℕ) : d.factorization p = min ((a + b).factorization p) ((2 * a).factorization p) := by
    simp [d, Nat.factorization_gcd hsab (by omega : 2 * a ≠ 0), min_def]
  have hlog : Real.log (a+b : ℕ) - Real.log d =
      ∑ p ∈ S, (extraPow a b p : ℝ) * Real.log p := by
    rw [logNat_eq_factorSum _ hsab S hs, logNat_eq_factorSum _ hd.ne' S hdS, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [hdfac, ← sub_mul]; congr 1
    have hh : (a + b).factorization p - min ((a + b).factorization p) ((2 * a).factorization p) = extraPow a b p := by
      dsimp [extraPow]; omega
    rw [← hh, Nat.cast_sub (min_le_left ..)]
  rw [← hlog]
  have hdle : d ≤ 2 * g := by
    apply Nat.le_of_dvd (by omega)
    change _ ∣ 2 * a.gcd b
    rw [Nat.gcd_comm a b, ← Nat.gcd_self_add_left a b, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left ..)) (Nat.gcd_dvd_right _ _)
  have hgR : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hmR : (0:ℝ) < ((max a b : ℕ):ℝ) := Nat.cast_pos.mpr (ha.trans_le (le_max_left a b))
  have hle : (4 * ((max a b : ℕ):ℝ)) * g ≤ (a + b : ℕ)^ (2:ℕ) := by
    push_cast
    have h₁ : (g:ℝ) ≤ a := by exact_mod_cast hg₁
    have h₂ : (g:ℝ) ≤ b := by exact_mod_cast hg₂
    rcases le_total a b with hab | hab
    · rw [max_eq_right (by exact_mod_cast hab : (a:ℝ)≤b)]
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg b (α := ℝ)), sq_nonneg ((a:ℝ)-b)]
    · rw [max_eq_left (by exact_mod_cast hab : (b:ℝ)≤a)]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg a (α := ℝ)), sq_nonneg ((a:ℝ)-b)]
  have h₁ := Real.log_le_log (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hmR) hgR) hle
  have h₂ := Real.log_le_log hdR (by exact_mod_cast hdle : (d:ℝ) ≤ (2:ℝ) * g)
  rw [Real.log_mul (mul_pos (by norm_num : (0:ℝ) < 4) hmR).ne' hgR.ne',
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hmR.ne', Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hgR.ne'] at h₂
  have hl4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  change (Real.log ((max a b : ℕ):ℝ) - Real.log g) / 2 ≤ _
  norm_num1 at h₁
  linarith only [h₁,h₂,hl4]

/-- Given a diameter scale `D` dominating `log H / (#S+2)`, only polynomially
many points can have distance at least `D/2` from `x`. -/
theorem far_card (A S : Finset ℕ) (H : ℕ) (D : ℝ) (hD : 0 < D)
    (hHlog : Real.log H ≤ (S.card + 2 : ℝ) * D) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsm : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (hH : ∀ x ∈ A, x+x ≤ H) (hpos : ∀ x ∈ A, 0 < x) {x : ℕ} (hx : x ∈ A) :
    (A.filter (fun y => D/2 ≤ pdist x y)).card ≤ S.card * (1+4*S.card^2*(S.card+2)) := by
  classical
  let B := A.filter (fun y => D/2 ≤ pdist x y)
  have hextra (y : ℕ) (hy : y ∈ B) : D/4 ≤ ∑ p ∈ S, (extraPow x y p : ℝ) * Real.log p := by
    obtain ⟨hyA,hfar⟩ := mem_filter.mp hy
    have hxy : x ≠ y := by
      rintro rfl; simp [pdist] at hfar; linarith
    exact (by linarith only [hfar] : D/4 ≤ pdist x y / 2).trans
      (extraPow_sum x y S (hpos x hx) (hpos y hyA) (hsm x hx y hyA hxy))
  rcases S.eq_empty_or_nonempty with rfl | hs
  · change B.card ≤ _
    have hBe : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have := hextra y hy; simp at this; linarith
    simp [hBe]
  let r : ℝ := S.card
  have hr : 0 < r := Nat.cast_pos.mpr hs.card_pos
  let t := D / (4*r)
  have ht : 0 < t := div_pos hD (by positivity)
  let k (p : ℕ) := ⌈t / Real.log p⌉₊
  let C (p : ℕ) := A.filter (fun y => (2*x).factorization p + k p ≤ (x+y).factorization p)
  have lp (p : ℕ) (hp : p ∈ S) : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (hS p hp).one_lt)
  have hk (p : ℕ) (hp : p ∈ S) : 0 < k p := Nat.ceil_pos.mpr <| div_pos ht (lp p hp)
  have hcov : B ⊆ S.biUnion C := by
    intro y hy
    have hsum : (∑ _p ∈ S, t) ≤ ∑ p ∈ S, (extraPow x y p : ℝ) * Real.log p := by
      calc
        _ = D/4 := by simp only [sum_const, nsmul_eq_mul]; change r * (D/(4*r)) = D/4; field_simp
        _ ≤ _ := hextra y hy
    obtain ⟨p,hp,hle⟩ := Finset.exists_le_of_sum_le hs hsum
    have hCe : k p ≤ extraPow x y p := Nat.ceil_le.mpr <| (div_le_iff₀ (lp p hp)).mpr hle
    refine mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩⟩
    have := hk p hp; dsimp [extraPow] at hCe; omega
  have hc (p : ℕ) (hp : p ∈ S) : (C p).card ≤ 1+4*S.card^2*(S.card+2) := by
    rcases (C p).eq_empty_or_nonempty with h0 | hcn
    · simp [h0]
    have hmem (b : ℕ) (hb : b ∈ C p) := mem_filter.mp hb
    have hcl := clusterBound (C p) S H p (k p) hS hp
      (fun b hb c hc => hsm b (hmem b hb).1 c (hmem c hc).1)
      (fun b hb => hH b (hmem b hb).1)
      (fun b hb c hc hbc => far_gap (hS p hp) (hpos x hx) (hpos b (hmem b hb).1)
        (hpos c (hmem c hc).1) hbc (hk p hp) (hmem b hb).2 (hmem c hc).2)
    have hle₁ : t ≤ (k p:ℝ) * Real.log p := (div_le_iff₀ (lp p hp)).mp (Nat.le_ceil _)
    have hle₂ : (1:ℝ) ≤ (C p).card := by exact_mod_cast hcn.card_pos
    have hu : ((C p).card - 1 : ℝ) * t ≤ r * ((r+2)*D) := calc
      _ ≤ ((C p).card - 1 : ℝ) * ((k p:ℝ) * Real.log p) :=
        mul_le_mul_of_nonneg_left hle₁ (sub_nonneg.mpr hle₂)
      _ ≤ r * Real.log H := by rwa [← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hHlog hr.le
    have hv : ((C p).card - 1 : ℝ) ≤ 4*r^2*(r+2) := by
      have hh := (le_div_iff₀ ht).mpr hu
      refine hh.trans_eq ?_
      dsimp [t]; field_simp
    have : ((C p).card : ℝ) ≤ 1+4*(S.card:ℝ)^2*((S.card:ℝ)+2) := by dsimp [r] at hv; linarith only [hv]
    exact_mod_cast this
  exact (card_le_card hcov).trans (Finset.card_biUnion_le_card_mul S C _ hc)

end Erdos126
