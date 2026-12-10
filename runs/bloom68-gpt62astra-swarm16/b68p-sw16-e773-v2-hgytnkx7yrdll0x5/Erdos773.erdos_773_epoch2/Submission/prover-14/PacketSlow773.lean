import Submission.SlowBudget
import Submission.ReturnRelation773

/-!
# Slow natural budgets for the packet construction

`PacketSlow.NatSlow` is just `Slow` applied to the real cast of a natural cost. In
particular, the zero polynomial is not slow. Positive constants, addition, multiplication,
and fixed powers suffice for all nonzero natural polynomials and for the costs in
`ReturnRelation` and `RadixSlope773`. The arity `n` and degree `d` below are fixed, not
sequences. Initial values of all sequences are unrestricted.
-/

namespace Erdos773

open Filter
open scoped Topology

namespace PacketSlow
namespace RealCost

variable {N : ℕ → ℕ} {x y : ℕ → ℝ}

theorem add (hx : Slow N x) (hy : Slow N y) (hN : Tendsto N atTop atTop) :
    Slow N (fun k => x k + y k) := by
  apply ((Slow.const hN (by norm_num : (1 : ℝ) ≤ 2)).mul (hx.max hy)).of_le
  · filter_upwards [hx.one_le, hy.pos] with k hxk hyk using le_add_of_le_of_nonneg hxk hyk.le
  · exact Eventually.of_forall fun k => by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem congr' (hx : Slow N x) (hxy : x =ᶠ[atTop] y) : Slow N y := by
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [hxy, hx.one_le] with k heq hk using heq ▸ hk
  · filter_upwards [hxy, hx.bound hε] with k heq hk using heq ▸ hk

/-- Raising the cutoff to a fixed positive natural power just rescales `ε`. -/
theorem pow_cutoff_iff {m : ℕ} (hm : 0 < m) :
    Slow (fun k => N k ^ m) x ↔ Slow N x := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  constructor
  · intro hx
    refine ⟨hx.one_le, fun ε hε => ?_⟩
    filter_upwards [hx.bound (div_pos hε hm')] with k hk
    simpa only [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      show (m : ℝ) * (ε / m) = ε by field_simp] using hk
  · intro hx
    refine ⟨hx.one_le, fun ε hε => ?_⟩
    filter_upwards [hx.bound (mul_pos hm' hε)] with k hk
    simpa only [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)] using hk

/-- The real logarithm of a divergent natural cutoff is slow in that cutoff. -/
theorem log_cutoff (hN : Tendsto N atTop atTop) : Slow N (fun k => Real.log (N k)) := by
  have ht : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  refine ⟨(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1, fun ε hε => ?_⟩
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop hε).bound zero_lt_one)] with k hk
  apply (le_abs_self _).trans
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hk

end RealCost

/-- Natural-valued budget in precisely the sense of `Erdos773.Slow`. -/
abbrev NatSlow (N B : ℕ → ℕ) : Prop := Slow N (fun k => (B k : ℝ))

variable {N M A B K P W : ℕ → ℕ}

theorem pos (hB : NatSlow N B) : ∀ᶠ k in atTop, 0 < B k :=
  hB.pos.mono fun _ hk => by exact_mod_cast hk

theorem of_le (hA : NatSlow N A) (hpos : ∀ᶠ k in atTop, 0 < B k)
    (hle : ∀ᶠ k in atTop, B k ≤ A k) : NatSlow N B :=
  hA.of_le (hpos.mono fun _ h => by exact_mod_cast Nat.succ_le_of_lt h)
    (hle.mono fun _ h => by exact_mod_cast h)

theorem const (hN : Tendsto N atTop atTop) (c : ℕ) (hc : 0 < c) :
    NatSlow N (fun _ => c) := Slow.const hN (by exact_mod_cast Nat.succ_le_of_lt hc)

theorem add (hN : Tendsto N atTop atTop) (hA : NatSlow N A) (hB : NatSlow N B) :
    NatSlow N (fun k => A k + B k) := by
  simpa only [NatSlow, Nat.cast_add] using RealCost.add hA hB hN

theorem mul (hA : NatSlow N A) (hB : NatSlow N B) : NatSlow N (fun k => A k * B k) := by
  simpa only [NatSlow, Nat.cast_mul] using hA.mul hB

theorem pow (hA : NatSlow N A) (n : ℕ) : NatSlow N (fun k => A k ^ n) := by
  simpa only [NatSlow, Nat.cast_pow] using hA.pow n

theorem max (hA : NatSlow N A) (hB : NatSlow N B) : NatSlow N (fun k => max (A k) (B k)) := by
  simpa only [NatSlow, Nat.cast_max] using hA.max hB

/-- A nonzero polynomial with natural coefficients in any family of slow natural budgets.
Only finitely many inputs are used; no uniformity in the input index is required. -/
theorem polynomial {ι : Type*} (hN : Tendsto N atTop atTop) (f : ι → ℕ → ℕ)
    (hf : ∀ i, NatSlow N (f i)) (p : MvPolynomial ι ℕ) (hp : p ≠ 0) :
    NatSlow N (fun k => MvPolynomial.eval (fun i => f i k) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using
      const hN c (Nat.pos_of_ne_zero (fun hc => hp (MvPolynomial.C_eq_zero.mpr hc)))
  | add p q ihp ihq =>
    by_cases hp0 : p = 0
    · subst p; simp only [zero_add] at hp ⊢; exact ihq hp
    by_cases hq0 : q = 0
    · subst q; simp only [add_zero] at hp ⊢; exact ihp hp
    simpa only [map_add] using add hN (ihp hp0) (ihq hq0)
  | mul_X p i ih =>
    have hp0 : p ≠ 0 := fun h => hp (by rw [h, zero_mul])
    simpa only [map_mul, MvPolynomial.eval_X] using mul (ih hp0) (hf i)

/-- Take a natural ceiling of an arbitrary slow real cost. -/
theorem ceil {x : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hx : Slow N x) :
    NatSlow N (fun k => ⌈x k⌉₊) := by
  apply (RealCost.add hx (Slow.const hN (le_refl (1 : ℝ))) hN).of_le
  · filter_upwards [hx.one_le] with k hk using hk.trans (Nat.le_ceil _)
  · filter_upwards [hx.pos] with k hk using (Nat.ceil_lt_add_one hk.le).le

/-- The fixed-arity packet capacity, allowing any fixed width and depth. -/
theorem packetCap_general (hN : Tendsto N atTop atTop) (hK : NatSlow N K) (C j n : ℕ) :
    NatSlow N (fun k => ReturnRelation.packetCap C (K k) j n) :=
  mul (pow (mul (const hN (2 * C + 3) (by omega)) hK) n) (pow hK (2 * (2 * j * n) + 2))

theorem packetCap (hN : Tendsto N atTop atTop) (hK : NatSlow N K) (n : ℕ) :
    NatSlow N (fun k => ReturnRelation.packetCap 4 (K k) 1 n) := packetCap_general hN hK 4 1 n

theorem relCost_general (hN : Tendsto N atTop atTop) (hK : NatSlow N K) (C j : ℕ)
    {n : ℕ} (hn : 0 < n) : NatSlow N (fun k => ReturnRelation.relCost C (K k) j n) :=
  mul (const hN (128 * n) (by positivity)) (pow (packetCap_general hN hK C j n) 2)

/-- `n > 0` is necessary: by definition `relCost C K j 0 = 0`. -/
theorem relCost (hN : Tendsto N atTop atTop) (hK : NatSlow N K) {n : ℕ} (hn : 0 < n) :
    NatSlow N (fun k => ReturnRelation.relCost 4 (K k) 1 n) := relCost_general hN hK 4 1 hn

theorem spanFactor (hN : Tendsto N atTop atTop) (hP : NatSlow N P) (d : ℕ) :
    NatSlow N (fun k => RadixSlope773.spanFactor d (P k)) :=
  mul (mul (const hN 2 (by decide)) hP) (const hN (2 ^ d) (by positivity))

private theorem radixBlock (hN : Tendsto N atTop atTop) (hP : NatSlow N P) (d : ℕ) :
    NatSlow N (fun k => (4 * P k + 4) ^ (d + 1)) :=
  pow (add hN (mul (const hN 4 (by decide)) hP) (const hN 4 (by decide))) (d + 1)

theorem heightFactor (hN : Tendsto N atTop atTop) (hP : NatSlow N P) (d : ℕ) :
    NatSlow N (fun k => RadixSlope773.heightFactor d (P k)) :=
  mul (spanFactor hN hP d) (radixBlock hN hP d)

theorem powerCost (hN : Tendsto N atTop atTop) (hP : NatSlow N P) (hW : NatSlow N W) (d : ℕ) :
    NatSlow N (fun k => RadixSlope773.powerCost d (W k) (P k)) := by
  cases d with
  | zero => simpa only [RadixSlope773.powerCost, mul_zero, add_zero, pow_zero, mul_one] using mul hP hW
  | succ d =>
    exact mul (mul hP hW) (mul
      (add hN (const hN 1 (by decide)) (mul (mul (const hN (d + 1 + 1) (by omega)) hP)
        (const hN (d + 1) (by omega)))) (pow hP (d + 1)))

theorem slopeCost (hN : Tendsto N atTop atTop) (hP : NatSlow N P) (d : ℕ) :
    NatSlow N (fun k => RadixSlope773.slopeCost d (P k)) :=
  mul (powerCost hN hP (spanFactor hN hP d) d) (radixBlock hN hP d)

theorem freqCap (hN : Tendsto N atTop atTop) (hP : NatSlow N P) (d : ℕ) :
    NatSlow N (fun k => RadixSlope773.freqCap d (P k)) :=
  mul (mul (pow hP 2) (pow hP d)) (radixBlock hN hP d)

theorem cutoff_tendsto (hM : Tendsto M atTop atTop) :
    Tendsto (fun k => M k ^ 1000) atTop atTop :=
  (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp hM

/-- A slow real loss times any fixed scalar fits strictly inside the short scale. -/
theorem eventually_real_const_mul_lt {x : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hx : Slow (fun k => M k ^ 1000) x) (c : ℝ) : ∀ᶠ k in atTop, c * x k < M k := by
  have hx' := (RealCost.pow_cutoff_iff (by decide : 0 < 1000)).mp hx
  have ht : Tendsto (fun k => c * (x k / (M k : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero] using
      (hx'.tendsto_div_rpow hM (ε := 1) zero_lt_one).const_mul c
  filter_upwards [ht.eventually_lt_const zero_lt_one, hM.eventually_gt_atTop 0] with k hk hpos
  exact (div_lt_one (by exact_mod_cast hpos : 0 < (M k : ℝ))).mp
    (by simpa only [mul_div_assoc] using hk)

theorem eventually_const_mul_lt (hM : Tendsto M atTop atTop)
    (hB : NatSlow (fun k => M k ^ 1000) B) (c : ℕ) : ∀ᶠ k in atTop, c * B k < M k :=
  (eventually_real_const_mul_lt hM hB c).mono fun _ hk => by exact_mod_cast hk

theorem eventually_le (hM : Tendsto M atTop atTop) (hB : NatSlow (fun k => M k ^ 1000) B) :
    ∀ᶠ k in atTop, B k ≤ M k := by
  filter_upwards [eventually_const_mul_lt hM hB 1] with k hk using (one_mul (B k) ▸ hk).le

/-- The *actual* ceiling of `SquareDiffCount773`'s logarithmic loss, at the long cutoff. -/
theorem logCap (hM : Tendsto M atTop atTop) :
    NatSlow (fun k => M k ^ 1000) (fun k => ⌈1 + Real.log (4 * (M k : ℝ))⌉₊) := by
  apply (RealCost.pow_cutoff_iff (by decide : 0 < 1000)).mpr
  apply ceil hM
  have hc : (1 : ℝ) ≤ 1 + Real.log 4 := le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
  apply RealCost.congr' (RealCost.add (Slow.const hM hc) (RealCost.log_cutoff hM) hM)
  filter_upwards [hM.eventually_gt_atTop 0] with k hk
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hk.ne')]
  exact add_assoc ..

end PacketSlow
end Erdos773
