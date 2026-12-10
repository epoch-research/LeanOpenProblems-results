import Submission.MooreTrimFrame
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# From a raw ordinary quotient to good rows of a frame-ready private graph

Use `prepare_fixed` with the original real-square-root dart and repeated-path bounds.
No maximum-degree hypothesis on the input graph is needed. `prepare_copy` is the
conditional handoff to Latin rigidity. Neither a macro extension nor the truth of
the rigidity obstruction is assumed in the preparation theorem.
-/

namespace Erdos713.Moore.Trim

open SimpleGraph Erdos713.Geom

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

/-- Conversion of the usual two real-valued input hypotheses to the finite ledger.
Only the lower bound on `√n` is needed, since `k` is rounded down. -/
theorem near_of_sqrt {s : ℕ} (hs : 0 < s)
    (he : (1-1/(s:ℝ)) * Fintype.card I * Real.sqrt (Fintype.card I) ≤ (Fintype.card G.Dart : ℝ))
    (hr : (repeatMass G : ℝ) ≤ (1/(s:ℝ)) * (Fintype.card I : ℝ)^2) :
    Near G (Fintype.card I).sqrt s := by
  let n := Fintype.card I
  let k := n.sqrt
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hpos : 0 ≤ 1-1/(s:ℝ) := sub_nonneg.mpr ((div_le_one hs').mpr (by exact_mod_cast hs))
  have hf : (k:ℝ) ≤ Real.sqrt n := by
    simpa only [Real.nat_floor_real_sqrt_eq_nat_sqrt] using Nat.floor_le (Real.sqrt_nonneg (n:ℝ))
  have he' : (1-1/(s:ℝ)) * n * k ≤ (Fintype.card G.Dart:ℝ) :=
    (mul_le_mul_of_nonneg_left hf (mul_nonneg hpos (Nat.cast_nonneg n))).trans he
  have hc : (s:ℝ) * (1-1/(s:ℝ)) = s-1 := by field_simp
  have hh : ((s:ℝ)-1) * n * k ≤ s * (Fintype.card G.Dart:ℝ) := by
    simpa only [← mul_assoc, hc] using mul_le_mul_of_nonneg_left he' hs'.le
  have hnat : s*(n*k) ≤ s*Fintype.card G.Dart + n*k := by
    exact_mod_cast (by linarith only [hh] : (s:ℝ)*(n*k) ≤ s*(Fintype.card G.Dart:ℝ) + n*k)
  refine ⟨?_,?_⟩
  · change s * (n*k - Fintype.card G.Dart) ≤ n*k
    rw [Nat.mul_sub_left_distrib]; omega
  · have hreal : (s:ℝ) * repeatMass G ≤ (n:ℝ)^2 := calc
      _ ≤ s*((1/(s:ℝ))*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hr hs'.le
      _ = _ := by field_simp
    exact_mod_cast hreal

/-- At the floor scale `k`, the natural dart gap also implies a lower bound at the
*real* square-root scale: one further `1/s` pays for rounding when `s ≤ k`. -/
theorem Near.darts_sqrt {s : ℕ} (P : Near G (Fintype.card I).sqrt s) (hs : 0 < s)
    (hk : s ≤ (Fintype.card I).sqrt) :
    (1-2/(s:ℝ)) * Fintype.card I * Real.sqrt (Fintype.card I) ≤ (Fintype.card G.Dart:ℝ) := by
  let n := Fintype.card I
  let k := n.sqrt
  have hg := P.darts
  change s*(n*k - Fintype.card G.Dart) ≤ n*k at hg
  rw [Nat.mul_sub_left_distrib] at hg
  have he : (s:ℝ)*(n*k) ≤ s*(Fintype.card G.Dart:ℝ)+n*k := by
    exact_mod_cast (by omega : s*(n*k) ≤ s*Fintype.card G.Dart + n*k)
  have hceil : Real.sqrt n ≤ (k:ℝ) + 1 := by
    simpa only [Real.nat_floor_real_sqrt_eq_nat_sqrt] using (Nat.lt_floor_add_one (Real.sqrt n)).le
  have hf : (k:ℝ) ≤ Real.sqrt n := by
    simpa only [Real.nat_floor_real_sqrt_eq_nat_sqrt] using Nat.floor_le (Real.sqrt_nonneg (n:ℝ))
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hc : (s:ℝ)*(1-2/(s:ℝ)) = s-2 := by field_simp
  apply (mul_le_mul_iff_of_pos_left hs').mp
  change (s:ℝ)*((1-2/(s:ℝ))*n*Real.sqrt n) ≤ s*(Fintype.card G.Dart:ℝ)
  simp only [← mul_assoc, hc]
  have hkn : (s:ℝ)*n ≤ (k:ℝ)*n := by exact_mod_cast Nat.mul_le_mul_right n hk
  nlinarith only [he, hkn, mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ (s:ℝ)*n),
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg n)]

/-- Tunable real-input entry point. Taking `t` arbitrarily large makes every local
error arbitrarily small, independently of any later fan or lifting parameter. -/
theorem prepare_sqrt {t q : ℕ} (ht : 1000 ≤ t) (hq : 0 < q) (hqt : 100000*q ≤ t)
    (hk : t^14 ≤ (Fintype.card I).sqrt)
    (he : (1-1/((t^14:ℕ):ℝ))*Fintype.card I*Real.sqrt (Fintype.card I) ≤ (Fintype.card G.Dart:ℝ))
    (hr : (repeatMass G:ℝ) ≤ (1/((t^14:ℕ):ℝ))*(Fintype.card I:ℝ)^2) :
    Prepared G (capped G (Fintype.card I).sqrt) (privateGraph G (Fintype.card I).sqrt t)
      (Fintype.card I).sqrt t q := by
  have htk := (Nat.le_self_pow (by decide : 14 ≠ 0) t).trans hk
  exact prepare G (Scale.of_sqrt (by omega)) ht hq hqt hk
    (near_of_sqrt G (Nat.pow_pos (by omega)) he hr)

set_option exponentiation.threshold 300

/-- Absolute constants for the frame and auxiliary handoffs. -/
abbrev framePrec : ℕ := 10^14
abbrev rowPrec : ℕ := 10^20
abbrev Kmin : ℕ := 10^280
noncomputable def delta : ℝ := 1/(Kmin:ℝ)

theorem delta_pos : 0 < delta := by unfold delta Kmin; positivity

theorem delta_eq : delta = (1:ℝ)/10^280 := by simp only [delta, Kmin, Nat.cast_pow, Nat.cast_ofNat]

/-- Capped graph with no auxiliary deletion. -/
abbrev trimmed := capped G (Fintype.card I).sqrt

/-- Private graph used to locate the H0 copy. -/
abbrev privateQ := privateGraph G (Fintype.card I).sqrt rowPrec

/-- **Uncapped finite-quotient preparation.** The constant `delta = 10⁻²⁸⁰` and
`Kmin = 10²⁸⁰` are fixed. In particular neither depends on the fan parameter.
The near-criticality, cap, and all extractor and local certificates are explicit. -/
theorem prepare_fixed (hk : Kmin ≤ (Fintype.card I).sqrt)
    (he : (1-delta)*Fintype.card I*Real.sqrt (Fintype.card I) ≤ (Fintype.card G.Dart:ℝ))
    (hr : (repeatMass G:ℝ) ≤ delta*(Fintype.card I:ℝ)^2) :
    Prepared G (trimmed G) (privateQ G) (Fintype.card I).sqrt rowPrec framePrec := by
  have hs : rowPrec^14 = Kmin := by decide
  exact prepare_sqrt G (by decide) (by decide) (by decide) (hs.symm ▸ hk)
    (by simpa only [hs, delta] using he) (by simpa only [hs, delta] using hr)

/-- **Conditional copy wrapper.** The caller supplies Latin rigidity only for
graphs with the verified frame tolerances at valley orders. All hypotheses
about the raw graph are the *untrimmed* dart/repeat/order hypotheses. -/
theorem prepare_copy {j : ℕ} (hv : Valley (Fintype.card I) j) (hk : Kmin ≤ (Fintype.card I).sqrt)
    (he : (1-delta)*Fintype.card I*Real.sqrt (Fintype.card I) ≤ (Fintype.card G.Dart:ℝ))
    (hr : (repeatMass G:ℝ) ≤ delta*(Fintype.card I:ℝ)^2)
    (rigid : ∀ (H : SimpleGraph I) [DecidableRel H.Adj], Valley (Fintype.card I) j →
      FrameReady H (Fintype.card I).sqrt ((Fintype.card I).sqrt/rowPrec) framePrec →
      Nonempty (H0.Copy H)) :
    Prepared G (trimmed G) (privateQ G) (Fintype.card I).sqrt rowPrec framePrec ∧
    Nonempty (H0.Copy (privateQ G)) := by
  have P := prepare_fixed G hk he hr
  exact ⟨P,rigid _ hv P.ready⟩

end Erdos713.Moore.Trim
