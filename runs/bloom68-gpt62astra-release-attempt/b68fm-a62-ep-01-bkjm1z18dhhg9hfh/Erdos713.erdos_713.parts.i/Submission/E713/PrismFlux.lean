import Submission.E713.PFLConfigurations

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The flux inequality of §2 on full pair neighborhoods, before reversal. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism

/-- `b = min a u`: use `b ≤ u ≤ D` in the linear term and inside the
second factor under the square root, but `b ≤ a` in its first factor. -/
private theorem scale_caps {n D u a b p : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) (huD : u ≤ D)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hbu : b ≤ u) (hba : b ≤ a) :
    n*(b^2+2*D*u) + n^p * Real.sqrt (b^2*(b^2+u^2+2*D*u)) ≤
      3*a*(n*D*u + n^p * Real.sqrt (D*u)) := by
  have hD := hu.trans huD
  have ha₀ : 0 ≤ a := by linarith
  have hu₂ : u^2 ≤ D*u := by simpa only [sq] using mul_le_mul_of_nonneg_right huD hu
  have hb₂ := (pow_le_pow_left₀ hb hbu 2).trans hu₂
  have hsum : b^2+u^2+2*D*u ≤ 4*(D*u) := by linarith
  have hroot : Real.sqrt (b^2*(b^2+u^2+2*D*u)) ≤ 2*a * Real.sqrt (D*u) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ a^2*(4*(D*u)) := mul_le_mul (pow_le_pow_left₀ hb hba 2) hsum (by positivity) (sq_nonneg a)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hD hu)]; ring
  have h₁ : n*(b^2+2*D*u) ≤ 3*a*(n*D*u) := calc
    _ ≤ n*(3*(D*u)) := mul_le_mul_of_nonneg_left (by linarith) hn
    _ = 3*(n*D*u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₂ := hroot.trans (mul_le_mul_of_nonneg_right (show 2*a ≤ 3*a by linarith) (Real.sqrt_nonneg _))
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hn p))).trans_eq (by ring)

/-- Wedge flux for all high ordered pairs, from the paired-cycle estimate. -/
theorem fluxBound_of_paired (h : PairedBound) (cut : CutLemma) : FluxBound := by
  obtain ⟨K,hK,paired⟩ := h
  let L : ℝ := 12 * 5^8
  have hL : 0 < L := by norm_num [L]
  refine ⟨L*K*3,by positivity,?_⟩
  intro V _ G free a ha
  by_cases hex : (PFL.owners G).Nonempty
  · obtain ⟨q,hq⟩ := hex
    have : Nonempty V := ⟨q.1⟩
    have hu : 0 < umax G := lt_of_lt_of_le (by decide : 0 < 4)
      ((mem_filter.mp hq).2.trans (le_sup (f := code G) (mem_filter.mp hq).1))
    have hD : 0 < Dmax G := hu.trans_le (PFL.u_le_D G)
    have hb : 0 < min a (umax G) := lt_min (by omega) hu
    obtain ⟨c,hlo,cap⟩ := PFL.cut_entries G a cut
    have hm := paired G (PFL.entries G a c) Nat.card_pos (pow_pos hb 2) (pow_pos hu 2)
      (by positivity : 0 < 2*Dmax G*umax G) free cap
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hm
    have hs := scale_caps (n := (Nat.card V : ℝ)) (D := (Dmax G : ℝ)) (u := (umax G : ℝ))
      (b := ((min a (umax G) : ℕ) : ℝ)) (a := (a : ℝ)) (p := (3/2+1/32 : ℝ))
      (by positivity) (by positivity) (by exact_mod_cast PFL.u_le_D G)
      (by exact_mod_cast (show 1 ≤ a by omega)) (by positivity)
      (by exact_mod_cast min_le_right a (umax G)) (by exact_mod_cast min_le_left a (umax G))
    have hcut : (flux G a : ℝ) ≤ L * Nat.card (PFL.Kept G a c) := by
      dsimp only [L]; exact_mod_cast hlo
    exact hcut.trans ((mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hs hK.le)) hL.le).trans_eq (by ring))
  · have hz : flux G a = 0 := by
      rw [flux, ← sum_filter]
      change ∑ q ∈ PFL.owners G, _ = 0
      rw [not_nonempty_iff_eq_empty.mp hex, sum_empty]
    rw [hz, Nat.cast_zero]; positivity

end Erdos713Partial.Prism
