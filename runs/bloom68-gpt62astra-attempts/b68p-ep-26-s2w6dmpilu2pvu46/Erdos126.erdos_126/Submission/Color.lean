import Submission.Base

/-! # Prime-power colors of reduced sums and differences -/

namespace Erdos126

/-- Common reduction for the sum and the distance. At a positive level `k`, divisibility
of the reduced expression forces the two inputs to have the same valuation. The test
then reduces to divisibility of the same expression in their unit parts. -/
private theorem le_reduced_factorization_iff {p k x y : ℕ} {f : ℕ → ℕ → ℕ}
    (hp : p.Prime) (hk : 0 < k) (hx : x ≠ 0) (hy : y ≠ 0) (hf : f x y ≠ 0)
    (hg : x.gcd y ∣ f x y) (htrans : ∀ d, d ∣ f x y → (d ∣ x ↔ d ∣ y))
    (hscale : ∀ t u v, f (t * u) (t * v) = t * f u v) :
    k ≤ (f x y / x.gcd y).factorization p ↔
      x.factorization p = y.factorization p ∧ p ^ k ∣ f (ordCompl[p] x) (ordCompl[p] y) := by
  let e := min (x.factorization p) (y.factorization p)
  have hred : k ≤ (f x y / x.gcd y).factorization p ↔ p ^ (e + k) ∣ f x y := by
    rw [Nat.factorization_div hg, Nat.factorization_gcd hx hy, Finsupp.tsub_apply,
      Finsupp.inf_apply, hp.pow_dvd_iff_le_factorization hf]
    change k ≤ (f x y).factorization p - e ↔ e + k ≤ (f x y).factorization p
    omega
  rw [hred]
  have hcancel (heq : x.factorization p = y.factorization p) :
      p ^ (e + k) ∣ f x y ↔ p ^ k ∣ f (ordCompl[p] x) (ordCompl[p] y) := by
    have hex : e = x.factorization p := min_eq_left heq.le
    have hey : e = y.factorization p := hex.trans heq
    have hxe : p ^ e * (ordCompl[p] x) = x := hex ▸ Nat.ordProj_mul_ordCompl_eq_self x p
    have hye : p ^ e * (ordCompl[p] y) = y := hey ▸ Nat.ordProj_mul_ordCompl_eq_self y p
    have hxy := (congrArg₂ f hxe.symm hye.symm).trans (hscale ..)
    rw [hxy, pow_add, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)]
  refine ⟨fun h => ?_, fun ⟨heq, hd⟩ => (hcancel heq).2 hd⟩
  have hsmall : p ^ (e + 1) ∣ f x y := (pow_dvd_pow p (by omega : e + 1 ≤ e + k)).trans h
  have hiff := htrans _ hsmall
  rw [hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy] at hiff
  have heq : x.factorization p = y.factorization p := by dsimp [e] at hiff; omega
  exact ⟨heq, (hcancel heq).1 h⟩

private theorem dvd_dist_iff_modEq {d x y : ℕ} : d ∣ Nat.dist x y ↔ x ≡ y [MOD d] := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

/-- At a positive level, a reduced sum contributes precisely for opposite colors. -/
theorem redPlus_color_iff {p k x y : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) :
    k ≤ (redPlus x y).factorization p ↔ unitColor p k x = flipColor (unitColor p k y) := by
  have htrans (d : ℕ) (hd : d ∣ x + y) : d ∣ x ↔ d ∣ y :=
    ⟨fun h => (Nat.dvd_add_iff_right h).2 hd, fun h => (Nat.dvd_add_iff_left h).2 hd⟩
  rw [redPlus, le_reduced_factorization_iff (f := (· + ·)) hp hk hx.ne' hy.ne'
    (Nat.add_pos_left hx y).ne' (gcd_dvd_add x y) htrans (fun t u v => (mul_add t u v).symm)]
  simp only [unitColor, flipColor, Prod.mk.injEq, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff]

/-- At a positive level, a reduced nonzero difference contributes precisely for equal colors. -/
theorem redMinus_color_iff {p k x y : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    k ≤ (redMinus x y).factorization p ↔ unitColor p k x = unitColor p k y := by
  rw [redMinus, le_reduced_factorization_iff (f := Nat.dist) hp hk hx.ne' hy.ne'
    (Nat.dist_pos_of_ne hxy).ne' (gcd_dvd_dist x y)
    (fun _ hd => (dvd_dist_iff_modEq.1 hd).dvd_iff dvd_rfl) Nat.dist_mul_left]
  simp only [unitColor, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff, dvd_dist_iff_modEq]

/-- Above the exponent of `2`, negation has no fixed point among the unit colors. -/
theorem unitColor_ne_flipColor {p k x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hk : (2 : ℕ).factorization p < k) : unitColor p k x ≠ flipColor (unitColor p k x) := by
  intro hc
  have hneg := congrArg Prod.snd hc
  change ((ordCompl[p] x : ℕ) : ZMod (p ^ k)) = -((ordCompl[p] x : ℕ) : ZMod (p ^ k)) at hneg
  have hd : p ^ k ∣ 2 * (ordCompl[p] x) := (ZMod.natCast_eq_zero_iff ..).1 (by
    rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, add_eq_zero_iff_eq_neg]
    exact hneg)
  have hx' := (Nat.ordCompl_pos p hx.ne').ne'
  have htwo : (2 : ℕ) ≠ 0 := by decide
  have hle := (hp.pow_dvd_iff_le_factorization (mul_ne_zero htwo hx')).1 hd
  rw [Nat.factorization_mul htwo hx', Finsupp.add_apply, Nat.factorization_ordCompl,
    Finsupp.erase_same, add_zero] at hle
  exact hk.not_ge hle

/-- Two neighbors opposite to the same anchor have a large reduced difference and
only a bounded prime contribution to their reduced sum. -/
theorem color_concentration {p k a x y : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hk : (2 : ℕ).factorization p < k)
    (hax : k ≤ (redPlus a x).factorization p) (hay : k ≤ (redPlus a y).factorization p) :
    k ≤ (redMinus x y).factorization p ∧ (redPlus x y).factorization p ≤ (2 : ℕ).factorization p := by
  have hk' : 0 < k := by omega
  have hcx := (redPlus_color_iff hp hk' ha hx).1 hax
  have hcy := (redPlus_color_iff hp hk' ha hy).1 hay
  have hsame : unitColor p k x = unitColor p k y := by
    simpa only [flipColor_flipColor] using congrArg flipColor (hcx.symm.trans hcy)
  have hm := (redMinus_color_iff hp hk' hx hy hxy).2 hsame
  refine ⟨hm, ?_⟩
  by_contra! h
  let j := (2 : ℕ).factorization p + 1
  have hj : 0 < j := Nat.succ_pos _
  have hem := (redMinus_color_iff hp hj hx hy hxy).1 ((show j ≤ k from hk).trans hm)
  have hep := (redPlus_color_iff hp hj hx hy).1 (show j ≤ (redPlus x y).factorization p from h)
  exact unitColor_ne_flipColor hp hy (Nat.lt_succ_self _) (hem.symm.trans hep)

end Erdos126
