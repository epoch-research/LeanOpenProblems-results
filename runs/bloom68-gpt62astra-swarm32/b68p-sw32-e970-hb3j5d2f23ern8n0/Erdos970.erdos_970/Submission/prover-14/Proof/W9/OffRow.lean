import Submission.Proof.W9.MultiUpper
import Submission.Proof.W9.OffCompress
import Submission.Proof.W9.Euler9

/-! # Local two-affine upper bound for off rows of a sparse-off rational prime probe -/

namespace W9
open Finset

/-- A scale shared by the prime-probe lower sieve and by all the medium off-row bounds. -/
noncomputable def probeScale (H v : ℕ) (T : Finset ℕ) : ℝ :=
  H * ((v:ℝ) / v.totient) * V v T / Real.log H

theorem off_row_le {X : Finset ℤ} {A a u sig : ℤ} {H v m s y : ℕ} {r : ℕ → ℤ} {T : Finset ℕ}
    (hI : X ⊆ Ioc A (A+H)) (hm : 0 < m) (hv : 0 < v) (hp : s.Prime)
    (hy : 2 ≤ y) (hs : y < s) (hH : s ≤ H) (hmv : m.Coprime v) (hms : m.Coprime s)
    (hsign : sig = 1 ∨ sig = -1) (ha : ∀ n ∈ X, n ≡ a [ZMOD (s:ℤ)])
    (hT : T ⊆ Nat.primesLE y) (hpar : (¬ 2 ∣ v) → 2 ∉ T)
    (hoff : ∀ p ∈ T, ¬ (p:ℤ) ∣ (v:ℤ)*r p-u) (hTm : ∀ p ∈ T, ¬p ∣ m)
    (hw : ∀ n ∈ X, ∃ t : ℕ, t.Prime ∧ y < t ∧ (v : ℤ) * n - u = sig * m * t ∧
      ∀ p ∈ T, ¬ (n ≡ r p [ZMOD (p : ℤ)])) :
    (X.card : ℝ) ≤ 8 * (H / (s : ℝ)) * (((v:ℝ)/v.totient) / Real.log y) * V v T + (y:ℝ)^2000 := by
  let Q := Nat.primesLE y
  let ell := H / (m*s) + 1
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hp.pos
  have hlog : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hV := V_pos_le_one hT hpar
  have hpos : 0 ≤ (((v:ℝ)/v.totient) / Real.log y) * V v T := mul_nonneg (by positivity) hV.1.le
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp only [card_empty,Nat.cast_zero]; exact add_nonneg (mul_nonneg (by positivity) hV.1.le) (by positivity)
  obtain ⟨n0,t0,S,_,c⟩ := compress_off_row hX hI hm hp.pos hms hmv hsign ha hw
  let F := ban v m s u sig n0 t0 r T
  have hh : BanHyp v m u sig n0 t0 r T := ⟨hsign,c.row,hoff,hTm⟩
  have hq (p : ℕ) (hpQ : p∈Q) := Nat.mem_primesLE.mp hpQ
  have hps (p : ℕ) (hpQ : p∈Q) : ¬p∣s := by
    rw [Nat.prime_dvd_prime_iff_eq (hq p hpQ).2 hp]; have := (hq p hpQ).1; omega
  have eul := prod_ban_allowed_fraction (s:=s) hh Q (fun p h ↦ (hq p h).2) hps
  rw [inter_eq_right.mpr hT] at eul
  change (∏p∈Q, (1 - ((F p).card : ℝ)/p)) = _ * V v T at eul
  have hsub : S ⊆ (range ell).filter fun j ↦ ∀ p ∈ Q, j%p ∉ F p := by
    intro j hj; refine mem_filter.mpr ⟨c.subset_range hj,fun p hpQ ↦ ?_⟩
    let : NeZero p := ⟨(hq p hpQ).2.ne_zero⟩
    have e := (intCast_mem_ban_iff (v:=v) (m:=m) (s:=s) (u:=u) (sig:=sig) (n0:=n0) (t0:=t0) (a:=r) (T:=T) (hq p hpQ).2.ne_zero (j:ℤ))
    simpa only [Int.cast_natCast, ZMod.val_natCast] using e.not.mpr (c.avoids_ban_tests hj (hq p hpQ).2 (hq p hpQ).1)
  have hu := multi_upper Q F (y:=y) (fun p h ↦ (hq p h).2) (fun p h ↦ (hq p h).1)
    (fun _ _ ↦ ban_subset_range) (fun p h ↦ ban_card_le_two hh (hq p h).2 (hps p h))
    (fun p h ↦ ban_card_lt hh (hq p h).2 (hps p h) hpar) ell
  rw [max_eq_right hy, eul] at hu
  have hell : (ell:ℝ) ≤ 2*(H/(s:ℝ)) := by
    have h1 : H/(m*s) ≤ H/s := Nat.div_le_div_left (by nlinarith [Nat.one_le_iff_ne_zero.mpr hm.ne']) hp.pos
    have h2 : ((H/s : ℕ) : ℝ) ≤ (H:ℝ)/s := Nat.cast_div_le
    have h3 : (1:ℝ) ≤ H/(s:ℝ) := (one_le_div hs').mpr (by exact_mod_cast hH)
    simp only [ell,Nat.cast_add_one]
    linarith [show ((H/(m*s) : ℕ) : ℝ) ≤ ((H/s : ℕ) : ℝ) by exact_mod_cast h1]
  have hmain : (4:ℝ)*ell*((∏p∈Q with ¬p∣v, (1-1/(p:ℝ))) * V v T) ≤
      8*(H/(s:ℝ))*(((v:ℝ)/v.totient) / Real.log y)* V v T := calc
    _ ≤ 4*(2*(H/(s:ℝ)))*((((v:ℝ)/v.totient) / Real.log y) * V v T) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (prodNoV_le y v hy hv) hV.1.le) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell (by norm_num)) hpos)
    _ = _ := by ring
  rw [← c.card_eq]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hu.trans (add_le_add_left hmain _))

end W9
