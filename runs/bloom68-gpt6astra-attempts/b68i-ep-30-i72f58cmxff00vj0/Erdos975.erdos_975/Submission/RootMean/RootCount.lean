import Mathlib

/-!
General congruence-root arithmetic for the root-mean input to Erdős 975.
No primality, degree, or monicity assumption is used for CRT multiplicativity.
The value at modulus zero is overridden only in the arithmetic-function wrapper.
-/

open Polynomial

namespace RootMean975

abbrev RootsMod (f : ℤ[X]) (d : ℕ) :=
  {r : ZMod d // f.eval₂ (Int.castRingHom (ZMod d)) r = 0}

noncomputable def rho (f : ℤ[X]) (d : ℕ) : ℕ := Nat.card (RootsMod f d)

lemma eval₂_prod (f : ℤ[X]) {R S : Type*} [Ring R] [Ring S] (r : R × S) :
    f.eval₂ (Int.castRingHom (R × S)) r =
      (f.eval₂ (Int.castRingHom R) r.1, f.eval₂ (Int.castRingHom S) r.2) := by
  apply Prod.ext
  · exact f.ringHom_eval₂_intCastRingHom (RingHom.fst R S) r
  · exact f.ringHom_eval₂_intCastRingHom (RingHom.snd R S) r

noncomputable def rootsEquiv (f : ℤ[X]) {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) :
    {r : R // f.eval₂ (Int.castRingHom R) r = 0} ≃
      {s : S // f.eval₂ (Int.castRingHom S) s = 0} :=
  e.toEquiv.subtypeEquiv fun r => by
    change f.eval₂ (Int.castRingHom R) r = 0 ↔
      f.eval₂ (Int.castRingHom S) (e.toRingHom r) = 0
    rw [← f.ringHom_eval₂_intCastRingHom e.toRingHom r]
    constructor
    · intro hr
      rw [hr, map_zero]
    · intro hr
      apply e.injective
      exact hr.trans (map_zero e.toRingHom).symm

noncomputable def rootsProdEquiv (f : ℤ[X]) {R S : Type*} [Ring R] [Ring S] :
    {r : R × S // f.eval₂ (Int.castRingHom (R × S)) r = 0} ≃
      {r : R // f.eval₂ (Int.castRingHom R) r = 0} ×
      {s : S // f.eval₂ (Int.castRingHom S) s = 0} where
  toFun r := (⟨r.1.1, by
      have h := congrArg Prod.fst r.2
      simpa only [eval₂_prod, Prod.fst_zero] using h⟩,
    ⟨r.1.2, by
      have h := congrArg Prod.snd r.2
      simpa only [eval₂_prod, Prod.snd_zero] using h⟩)
  invFun r := ⟨(r.1.1, r.2.1), by rw [eval₂_prod, r.1.2, r.2.2]; rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- CRT gives a bijection of root sets, not merely an inequality of their sizes. -/
noncomputable def rootsModMulEquiv (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    RootsMod f (m * n) ≃ RootsMod f m × RootsMod f n :=
  (rootsEquiv f (ZMod.chineseRemainder h)).trans (rootsProdEquiv f)

lemma rho_mul (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    rho f (m * n) = rho f m * rho f n := by
  exact (Nat.card_congr (rootsModMulEquiv f h)).trans (Nat.card_prod _ _)

@[simp] lemma rho_one (f : ℤ[X]) : rho f 1 = 1 := by
  have : Unique (RootsMod f 1) :=
    { default := ⟨0, Subsingleton.elim _ _⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

lemma rho_le_modulus (f : ℤ[X]) (d : ℕ) [NeZero d] : rho f d ≤ d := by
  exact (Nat.card_le_card_of_injective (fun r : RootsMod f d => r.1)
    Subtype.val_injective).trans_eq (Nat.card_zmod d)

/-- The ordinary root count on positive moduli, extended by zero for Dirichlet convolution. -/
noncomputable def rhoArithmetic (f : ℤ[X]) : ArithmeticFunction ℕ :=
  ⟨fun d => if d = 0 then 0 else rho f d, by simp⟩

@[simp] lemma rhoArithmetic_apply (f : ℤ[X]) {d : ℕ} (hd : d ≠ 0) :
    rhoArithmetic f d = rho f d := by simp [rhoArithmetic, hd]

lemma rhoArithmetic_isMultiplicative (f : ℤ[X]) :
    (rhoArithmetic f).IsMultiplicative := by
  constructor
  · simp [rhoArithmetic]
  · intro m n h
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [rhoArithmetic_apply f hm, rhoArithmetic_apply f hn,
      rhoArithmetic_apply f (mul_ne_zero hm hn)]
    exact rho_mul f h

lemma eval₂_intCast_eq_zero_iff_dvd (f : ℤ[X]) (d : ℕ) (a : ℤ) :
    f.eval₂ (Int.castRingHom (ZMod d)) (a : ZMod d) = 0 ↔ (d : ℤ) ∣ f.eval a := by
  rw [show (a : ZMod d) = (Int.castRingHom (ZMod d)) a from rfl,
    f.eval₂_at_apply]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

lemma primitive_map_zmod_ne_zero {f : ℤ[X]} (hf : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hc : C (p : ℤ) ∣ f := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hi := congrArg (fun g : (ZMod p)[X] => g.coeff i) h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using hi
  exact hp.not_isUnit (by exact_mod_cast hf (p : ℤ) hc)

lemma rho_prime_le_natDegree {f : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) : rho f p ≤ f.natDegree := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hle : Fintype.card (RootsMod f p) ≤
      (f.map (Int.castRingHom (ZMod p))).natDegree := by
    by_contra h
    apply hf
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      Subtype.val_injective (fun r : RootsMod f p => by
        simpa only [eval_map] using r.2) (lt_of_not_ge h)
  have hle' : rho f p ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := by
    simpa only [rho, Nat.card_eq_fintype_card] using hle
  exact hle'.trans Polynomial.natDegree_map_le

lemma rho_prime_le_natDegree_of_irreducible {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) {p : ℕ} (hp : p.Prime) : rho f p ≤ f.natDegree :=
  rho_prime_le_natDegree hp (primitive_map_zmod_ne_zero (hf.isPrimitive hd) hp)

lemma irreducible_rat_map {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hf.isPrimitive hd)).mp hf

lemma separable_rat_map {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    (f.map (Int.castRingHom ℚ)).Separable := (irreducible_rat_map hf hd).separable

end RootMean975
