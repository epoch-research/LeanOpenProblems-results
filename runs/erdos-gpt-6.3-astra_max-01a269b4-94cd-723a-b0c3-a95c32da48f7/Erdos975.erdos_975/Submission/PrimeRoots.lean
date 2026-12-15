import Submission.Counts

/-!
# Roots modulo prime powers

The Chinese remainder theorem gives multiplicativity of the root count. To bound it on
prime powers we control how close two roots can be using the resultant of `f` and `f'`.
-/

noncomputable section

open Polynomial

namespace Erdos975

private abbrev RootsMod (f : ℤ[X]) (m : ℕ) :=
  {x : ZMod m // (f.map (Int.castRingHom (ZMod m))).eval x = 0}

private lemma rho_eq_card (f : ℤ[X]) {m : ℕ} (hm : m ≠ 0) :
    rho f m = Nat.card (RootsMod f m) := if_neg hm

private lemma map_eval_mod (f : ℤ[X]) {m n : ℕ} (g : ZMod m →+* ZMod n) (x : ZMod m) :
    g ((f.map (Int.castRingHom (ZMod m))).eval x) =
    (f.map (Int.castRingHom (ZMod n))).eval (g x) := by
  rw [← Polynomial.eval_map_apply, Polynomial.map_map,
    Subsingleton.elim (g.comp (Int.castRingHom (ZMod m))) (Int.castRingHom (ZMod n))]

private def rootsCrt (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    RootsMod f (m * n) ≃ RootsMod f m × RootsMod f n := by
  let e := ZMod.chineseRemainder h
  let g := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let g' := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  refine (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change (f.map (Int.castRingHom (ZMod (m * n)))).eval x = 0 ↔
    (f.map (Int.castRingHom (ZMod m))).eval (g x) = 0 ∧
    (f.map (Int.castRingHom (ZMod n))).eval (g' x) = 0
  rw [← map_eval_mod f g, ← map_eval_mod f g', ← e.injective.eq_iff, map_zero, Prod.ext_iff]
  exact Iff.rfl

private lemma rho_one (f : ℤ[X]) : rho f 1 = 1 := by
  rw [rho_eq_card f one_ne_zero]
  have : Nonempty (RootsMod f 1) := ⟨⟨0, Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

theorem rhoFun_isMultiplicative (f : ℤ[X]) : (rhoFun f).IsMultiplicative := by
  constructor
  · simp [rho_one]
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [rhoFun_apply, rho_eq_card f (mul_ne_zero hm hn), rho_eq_card f hm,
    rho_eq_card f hn, Nat.card_congr (rootsCrt f h), Nat.card_prod, Nat.cast_mul]

/-- By Gauss's lemma `f` is separable over `ℚ`, so the integral resultant is nonzero. -/
lemma derivative_resultant_ne_zero (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hi : Irreducible f) : f.resultant f.derivative ≠ 0 := by
  have hs := ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hi.isPrimitive hd)).mp hi).separable
  rw [separable_def, derivative_map] at hs
  have h := Polynomial.resultant_ne_zero _ _ hs
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at h
  intro he
  exact h (by rw [he, map_zero])

/-- The integral Bézout identity controls every common divisor at any integer argument. -/
lemma dvd_derivative_resultant {f : ℤ[X]} (hd : f.natDegree ≠ 0) {d x : ℤ}
    (hx : d ∣ f.eval x) (hx' : d ∣ f.derivative.eval x) :
    d ∣ f.resultant f.derivative := by
  obtain ⟨a, b, _, _, hab⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl hd)
  have he := congrArg (Polynomial.eval x) hab
  rw [eval_add, eval_mul, eval_mul, eval_C] at he
  rw [← he]
  exact dvd_add (hx.mul_right _) (hx'.mul_right _)

private lemma prime_power_cancel {p v k : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : (p : ℤ) ^ k ∣ a * b) (hb : ¬ (p : ℤ) ^ (v + 1) ∣ b) :
    (p : ℤ) ^ (k - v) ∣ a := by
  rw [padicValInt_dvd_iff] at hab hb ⊢
  by_cases ha : a = 0
  · exact Or.inl ha
  push Not at hb
  have h := hab.resolve_left (mul_ne_zero ha hb.1)
  rw [padicValInt.mul ha hb.1] at h
  exact Or.inr (by omega)

/-- Congruence modulo `p^(v+1)` forces agreement of all but the top `v` digits. -/
private lemma close_roots {f : ℤ[X]} (hd : f.natDegree ≠ 0) {p v k : ℕ} [Fact p.Prime]
    (hk : v < k) (hv : ¬ (p : ℤ) ^ (v + 1) ∣ f.resultant f.derivative) {x y : ℤ}
    (hx : (p : ℤ) ^ k ∣ f.eval x) (hy : (p : ℤ) ^ k ∣ f.eval y)
    (hxy : (p : ℤ) ^ (v + 1) ∣ y - x) : (p : ℤ) ^ (k - v) ∣ y - x := by
  obtain ⟨z, hz⟩ := f.binomExpansion x (y - x)
  rw [add_sub_cancel] at hz
  apply prime_power_cancel (b := f.derivative.eval x + z * (y - x))
  · have he : (y - x) * (f.derivative.eval x + z * (y - x)) = f.eval y - f.eval x := by
      rw [hz]
      ring
    rw [he]
    exact dvd_sub hy hx
  · rw [dvd_add_left (hxy.mul_left z)]
    exact fun h => hv (dvd_derivative_resultant hd ((pow_dvd_pow _ hk).trans hx) h)

private lemma root_val_iff (f : ℤ[X]) (p k a : ℕ) :
    (f.map (Int.castRingHom (ZMod (p ^ k)))).eval (a : ZMod (p ^ k)) = 0 ↔
    (p : ℤ) ^ k ∣ f.eval a := by
  rw [eval_natCast_map, ← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

private lemma root_val {f : ℤ[X]} {p k : ℕ} [NeZero p] (x : RootsMod f (p ^ k)) :
    (p : ℤ) ^ k ∣ f.eval x.val.val := by
  rw [← root_val_iff, ZMod.natCast_zmod_val]
  exact x.property

private lemma rho_le (f : ℤ[X]) (m : ℕ) : rho f m ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have : NeZero m := ⟨hm⟩
  rw [rho_eq_card f hm]
  simpa only [Nat.card_zmod] using
    Nat.card_le_card_of_injective (Subtype.val : RootsMod f m → ZMod m) Subtype.val_injective

/-- Reduction of a primitive polynomial is nonzero at every prime, so has at most
`f.natDegree` roots in the residue field. -/
private lemma rho_prime_le_degree (f : ℤ[X]) (hf : f.IsPrimitive) {p : ℕ} (hp : p.Prime) :
    rho f p ≤ f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro he
    apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
    apply hf
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod p)) (f.coeff i) = 0
    rw [← coeff_map, he, coeff_zero]
  rw [rho_eq_card f hp.ne_zero, Nat.card_eq_fintype_card]
  by_contra! h
  exact hg (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Subtype.val_injective
    (fun x => x.property) (natDegree_map_le.trans_lt h))

/-- Encode a root by its reduction modulo `p^(v+1)` and its top `v` base-`p` digits. -/
private lemma rho_prime_pow_le_mul {f : ℤ[X]} (hd : f.natDegree ≠ 0) {p v k : ℕ}
    (hp : p.Prime) (hk : v < k) (hv : ¬ (p : ℤ) ^ (v + 1) ∣ f.resultant f.derivative) :
    rho f (p ^ k) ≤ rho f (p ^ (v + 1)) * p ^ v := by
  have : Fact p.Prime := ⟨hp⟩
  let red : RootsMod f (p ^ k) → RootsMod f (p ^ (v + 1)) :=
    fun x => ⟨x.1.val, (root_val_iff f p _ _).mpr ((pow_dvd_pow _ hk).trans (root_val x))⟩
  let high : RootsMod f (p ^ k) → Fin (p ^ v) :=
    fun x => ⟨x.1.val / p ^ (k - v), Nat.div_lt_of_lt_mul (by
      rw [Nat.pow_sub_mul_pow _ hk.le]
      exact x.1.val_lt)⟩
  rw [rho_eq_card f (pow_ne_zero k hp.ne_zero), rho_eq_card f (pow_ne_zero (v + 1) hp.ne_zero),
    ← Nat.card_fin (p ^ v), ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun x => (red x, high x))
  intro x y h
  have hred : (x.1.val : ZMod (p ^ (v + 1))) = (y.1.val : ZMod (p ^ (v + 1))) :=
    congrArg Subtype.val (congrArg Prod.fst h)
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd, Int.natCast_pow] at hred
  have hmod : x.1.val % p ^ (k - v) = y.1.val % p ^ (k - v) := by
    change x.1.val ≡ y.1.val [MOD p ^ (k - v)]
    rw [Nat.modEq_iff_dvd, Int.natCast_pow]
    exact close_roots hd hk hv (root_val x) (root_val y) hred
  have hdiv : x.1.val / p ^ (k - v) = y.1.val / p ^ (k - v) :=
    congrArg Fin.val (congrArg Prod.snd h)
  apply Subtype.ext
  apply ZMod.val_injective
  exact (Nat.mod_add_div x.1.val (p ^ (k - v))).symm.trans (by rw [hmod, hdiv, Nat.mod_add_div])

/-- The number of roots modulo a prime power is bounded independently of both the prime and
its exponent. -/
theorem rho_prime_pow_bound (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hi : Irreducible f) :
    ∃ C : ℕ, ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), rho f (p ^ k) ≤ C := by
  let D := (f.resultant f.derivative).natAbs
  have hD : D ≠ 0 := Int.natAbs_ne_zero.mpr (derivative_resultant_ne_zero f hd hi)
  refine ⟨max f.natDegree (D ^ 3), ?_⟩
  intro p hp k
  have : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p D
  have hv : p ^ v ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) pow_padicValNat_dvd
  have hv' : ¬ (p : ℤ) ^ (v + 1) ∣ f.resultant f.derivative := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact pow_succ_padicValNat_not_dvd hD
  by_cases hk : k ≤ v
  · apply le_max_of_le_right
    calc
      rho f (p ^ k) ≤ p ^ k := rho_le f _
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hk
      _ ≤ D := hv
      _ ≤ D ^ 3 := Nat.le_self_pow (by decide) _
  have h := rho_prime_pow_le_mul hd hp (lt_of_not_ge hk) hv'
  by_cases hv0 : v = 0
  · rw [hv0, zero_add, pow_one, pow_zero, mul_one] at h
    exact le_max_of_le_left (h.trans (rho_prime_le_degree f (hi.isPrimitive hd) hp))
  · apply le_max_of_le_right
    have hpD : p ≤ D := (Nat.le_self_pow hv0 p).trans hv
    calc
      rho f (p ^ k) ≤ rho f (p ^ (v + 1)) * p ^ v := h
      _ ≤ p ^ (v + 1) * p ^ v := Nat.mul_le_mul_right _ (rho_le f _)
      _ = p ^ v * p * p ^ v := by rw [pow_succ]
      _ ≤ D * D * D := Nat.mul_le_mul (Nat.mul_le_mul hv hpD) hv
      _ = D ^ 3 := by ring

end Erdos975
