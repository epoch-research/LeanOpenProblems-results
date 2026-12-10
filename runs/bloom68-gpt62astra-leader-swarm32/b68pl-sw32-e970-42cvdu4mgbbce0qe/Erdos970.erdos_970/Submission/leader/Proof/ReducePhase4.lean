import FormalConjecturesUtil
import Submission.Proof.LargeF0Five

/-! Reduction to the exact conductor of a signed additive frequency. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.ReducePhase4
noncomputable section

/-- Effective period of `z · x/q` on integer residues. -/
def modulus (q : ℕ) (z : ℤ) : ℕ := q/q.gcd z.natAbs

theorem modulus_dvd (q : ℕ) (z : ℤ) : modulus q z ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

instance (q : ℕ) [NeZero q] (z : ℤ) : NeZero (modulus q z) :=
  NeZero.of_pos (Nat.pos_of_dvd_of_pos (modulus_dvd q z) (NeZero.pos q))

private lemma scale_addChar {q d Q : ℕ} [NeZero q] [NeZero Q] (hd : 0 < d)
    (hdQ : d*Q=q) (h : Q ∣ q) (w : ZMod q) :
    ZMod.stdAddChar ((d:ZMod q)*w) = ZMod.stdAddChar (ZMod.castHom h (ZMod Q) w) := by
  let t := w.val
  have hw : (t:ZMod q)=w := ZMod.natCast_zmod_val w
  rw [← hw, map_natCast]
  have e1 := ZMod.stdAddChar_coe (N:=q) ((d:ℤ)*t)
  have e2 := ZMod.stdAddChar_coe (N:=Q) (t:ℤ)
  push_cast at e1 e2
  rw [e1,e2]; congr 1
  have hQ : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hD : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← hdQ]; push_cast; field_simp

private lemma reduce_inv {q Q : ℕ} (h : Q ∣ q) (u : ZMod q) (hu : IsUnit u) :
    ZMod.castHom h (ZMod Q) (u⁻¹) = (ZMod.castHom h (ZMod Q) u)⁻¹ := by
  symm; apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]

/-- With unit numerator and fixed unit `s`, reduction works simultaneously on ALL unit
pairs, including a negative frequency and frequencies sharing any common factors with `q`.
The returned coefficient is itself a unit at the effective period. -/
theorem unit_mode {q s : ℕ} [NeZero q] (z : ℤ) (c : (ZMod q)ˣ) (hs : s.Coprime q) :
    ∃ u : (ZMod (modulus q z))ˣ, ∀ (m n : ℕ), m.Coprime q → n.Coprime q →
      ZMod.stdAddChar ((z:ZMod q)*(c:ZMod q)*((s:ZMod q)*m*n)⁻¹) =
      ZMod.stdAddChar ((u:ZMod (modulus q z))*(n:ZMod (modulus q z))⁻¹*(m:ZMod (modulus q z))⁻¹) := by
  let d := q.gcd z.natAbs
  let Q := modulus q z
  have hQ := modulus_dvd q z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left z.natAbs (NeZero.pos q)
  have hdQ : d*Q=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  let Z := z.natAbs/d
  have hZ : d*Z=z.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have huZ : Z.Coprime Q := (Nat.coprime_div_gcd_div_gcd hd).symm
  obtain ⟨v,hv⟩ : ∃ v : (ZMod q)ˣ, (z:ZMod q)*(c:ZMod q) = (d:ZMod q)*(Z:ZMod q)*(v:ZMod q) := by
    have hw := congrArg (fun k:ℕ ↦ (k:ZMod q)) hZ
    simp only [Nat.cast_mul] at hw
    rcases le_or_gt 0 z with h|h
    · use c; rw [hw,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    · use -c; rw [hw,← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg h]; push_cast; ring
  let s' := ZMod.unitOfCoprime s (Nat.Coprime.coprime_dvd_right hQ hs)
  let u := ZMod.unitOfCoprime Z huZ * ZMod.unitsMap hQ v * s'⁻¹
  refine ⟨u,fun m n hm hn ↦ ?_⟩
  have hp : IsUnit ((s:ZMod q)*m*n) :=
    (((ZMod.isUnit_iff_coprime _ _).mpr hs).mul ((ZMod.isUnit_iff_coprime _ _).mpr hm)).mul
      ((ZMod.isUnit_iff_coprime _ _).mpr hn)
  have hmQ := Nat.Coprime.coprime_dvd_right hQ hm
  have hnQ := Nat.Coprime.coprime_dvd_right hQ hn
  have invs : ((s:ZMod Q)*m*n)⁻¹ = (s':ZMod Q)⁻¹*(m:ZMod Q)⁻¹*(n:ZMod Q)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    change (s:ZMod Q)*m*n*((s:ZMod Q)⁻¹*(m:ZMod Q)⁻¹*(n:ZMod Q)⁻¹) = 1
    rw [show (s:ZMod Q)*m*n*((s:ZMod Q)⁻¹*(m:ZMod Q)⁻¹*(n:ZMod Q)⁻¹) =
      ((s:ZMod Q)*(s:ZMod Q)⁻¹)*((m:ZMod Q)*(m:ZMod Q)⁻¹)*((n:ZMod Q)*(n:ZMod Q)⁻¹) by ring,
      ZMod.coe_mul_inv_eq_one _ hmQ, ZMod.coe_mul_inv_eq_one _ hnQ,
      ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.coprime_dvd_right hQ hs)]; simp
  rw [hv,mul_assoc,mul_assoc,scale_addChar hd hdQ hQ]
  simp only [map_mul,map_natCast]
  rw [reduce_inv (Q:=Q) hQ _ hp]
  congr 1
  simp only [map_mul, map_natCast]
  rw [invs,ZMod.inv_coe_unit]
  dsimp [u,ZMod.unitsMap_def]; ring

#print axioms unit_mode
end
end Erdos970.ReducePhase4
