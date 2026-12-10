import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Erdos571

open Filter Asymptotics SimpleGraph

section
variable {W : Type*} (H : SimpleGraph W)

theorem extremalNumber_le_scale {m n L : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) (hm : m ≤ L * n) :
    (extremalNumber m H : ℝ) ≤ 2 * (L : ℝ)^2 * extremalNumber n H := by
  have hc₁ : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hc₂ : (0 : ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hnm)
  have hd := antitoneOn_extremalNumber_div_choose_two H (show n ∈ Set.Ici 2 from hn)
    (show m ∈ Set.Ici 2 from hn.trans hnm) hnm
  have hd' := (div_le_div_iff₀ hc₂ hc₁).mp hd
  have hchoose : (m.choose 2 : ℝ) ≤ 2 * (L : ℝ)^2 * n.choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have hnr : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have h₁ : (m : ℝ)^2 ≤ ((L : ℝ) * n)^2 := by gcongr; exact_mod_cast hm
    have h₂ : (n : ℝ)^2 ≤ 2 * (n * (n - 1)) := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n) (sub_nonneg.mpr hnr)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (L : ℝ)), (show (0:ℝ) ≤ m by positivity)]
  apply le_of_mul_le_mul_right (a := (n.choose 2 : ℝ)) _ hc₁
  exact hd'.trans <| by simpa only [mul_assoc, mul_comm, mul_left_comm] using
    (mul_le_mul_of_nonneg_left hchoose (by positivity : (0 : ℝ) ≤ extremalNumber n H))

theorem isBigO_rpow_extremalNumber_of_geometric {a b : ℕ} (hb : 0 < b) (ha : a ≤ 2*b)
    (h : ∀ᶠ k : ℕ in atTop, (2^k)^(2*b-a) ≤ extremalNumber (2*(2^k)^b) H) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a:ℝ)/b)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  let B : ℕ := 2^b
  have hB : 1 < B := one_lt_pow₀ (by decide) hb.ne'
  have hbr : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hexp : (0:ℝ) ≤ 2-(a:ℝ)/b := sub_nonneg.mpr <| (div_le_iff₀ hbr).mpr (by exact_mod_cast ha)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp h
  apply isBigO_iff.mpr
  refine ⟨2 * ((2*B : ℕ):ℝ)^2, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (B^k₀))] with n hn
  have hn₂ : 2 ≤ n := (le_max_left ..).trans hn
  let k := Nat.log B n + 1
  have hk : k₀ ≤ k := Nat.le_succ_of_le <| Nat.le_log_of_pow_le hB ((le_max_right ..).trans hn)
  have hnk : n ≤ B^k := (Nat.lt_pow_succ_log_self hB n).le
  have hs : B^k ≤ B*n := by
    simpa only [k, pow_succ, mul_comm] using Nat.mul_le_mul_left B (Nat.pow_log_le_self B (by omega : n ≠ 0))
  have hpow : B^k = (2^k)^b := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hm : 2*B^k ≤ 2*B*n := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hs
  have hd := extremalNumber_le_scale H hn₂ (m := 2*B^k) (L := 2*B) (by omega) hm
  have hc : (n : ℝ)^(2-(a:ℝ)/b) ≤ ((2^k)^(2*b-a) : ℕ) := calc
    _ ≤ ((B^k : ℕ) : ℝ)^(2-(a:ℝ)/b) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnk) hexp
    _ = _ := by
      have he : (b:ℝ) * (2-(a:ℝ)/b) = ((2*b-a : ℕ):ℝ) := by
        rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
      rw [hpow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), he, Real.rpow_natCast, Nat.cast_pow (2^k) (2*b-a)]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^(2-(a:ℝ)/b)),
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ extremalNumber n H)]
  exact hc.trans <| (Nat.cast_le.mpr (hk₀ k hk)).trans (hpow ▸ hd)

end

theorem witness_on_fin {W : Type*} [Fintype W] {H : SimpleGraph W} (hB : H.IsBipartite)
    {s : ℝ}
    (h₁ : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n ↦ (n : ℝ)^s))
    (h₂ : (fun n : ℕ ↦ (n : ℝ)^s) =O[atTop] (fun n ↦ (extremalNumber n H : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^s) := by
  let e := Iso.map (Fintype.equivFin W) H
  refine ⟨Fintype.card W, _, (colorable_congr e).mp hB, ?_⟩
  have hE := fun n : ℕ ↦ extremalNumber_congr (n₁ := n) rfl e
  simpa only [← hE] using (show IsTheta atTop _ _ from ⟨h₁, h₂⟩)

theorem exists_exponent_parameters (α : ℚ) (h₁ : 1 < α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ (α : ℝ) = 2 - (a : ℝ)/b := by
  let z := 2-α
  have hz : 0 < z := sub_pos.mpr h₂
  have hz' : z < 1 := by dsimp [z]; linarith
  have hs : 0 < z.num := Rat.num_pos.mpr hz
  have hn : (((z.num.toNat : ℕ) : ℤ) : ℚ) = (z.num : ℚ) := by rw [Int.toNat_of_nonneg hs.le]
  have he : ((z.num.toNat : ℕ) : ℚ) / z.den = z := by rw [← Int.cast_natCast, hn, Rat.num_div_den]
  have hd : 0 < (z.den : ℚ) := Nat.cast_pos.mpr z.den_pos
  refine ⟨z.num.toNat, z.den, by omega, ?_, ?_⟩
  · have hnum := (div_lt_one hd).mp (he.trans_lt hz')
    exact_mod_cast hnum
  · have hq : α = 2 - ((z.num.toNat : ℕ):ℚ)/z.den := by rw [he]; dsimp [z]; ring
    exact (by exact_mod_cast hq : (α : ℝ) = ((2 - ((z.num.toNat : ℕ):ℚ)/z.den : ℚ):ℝ)).trans (by push_cast; rfl)

end Erdos571
