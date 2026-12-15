import Submission.Unbounded322

/-!
# Nonsingular seeds and valuation layers

Generalizes the one-prime construction of `Submission.Unbounded322` from its
special seed to any tail with leading coordinate `1`, sum of powers zero mod
`p`, and `p ∤ k`. The layer parameter type, cardinality and elementary
exponent arithmetic are reused from that file.
-/

open Finset
open scoped BigOperators
open Unbounded322 (Layer Parameters layer_modulus_pos layer_exponent_decomp
  layer_free_exponent parameters_card power_root_on_one)

namespace Polylog322

/-- A prime, coprime to the exponent, with a zero whose leading coordinate is 1.
The tail is represented by least residues, to count all of its perturbations. -/
structure Seed (p r : ℕ) where
  prime : p.Prime
  notdvd : ¬ p ∣ r + 2
  tail : Fin (r + 1) → ℕ
  tail_lt : ∀ i, tail i < p
  seed_dvd : p ∣ 1 + ∑ i, (tail i) ^ (r + 2)

/-- Lift an arbitrary nonsingular seed while freely perturbing its tail. -/
theorem exists_seeded_root {p m r : ℕ} (σ : Seed p r) (hm : 0 < m)
    (a : Fin (r + 1) → ℕ) :
    ∃ x : ZMod (p ^ m),
      (ZMod.cast x : ZMod p) = 1 ∧
      x ^ (r + 2) + ∑ i, ((σ.tail i + p * a i : ℕ) : ZMod (p ^ m)) ^ (r + 2) = 0 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ σ.prime.ne_zero⟩
  let d : p ∣ p ^ m := dvd_pow_self p (by omega)
  let F : ZMod (p ^ m) →+* ZMod p := ZMod.castHom d (ZMod p)
  let b : ZMod (p ^ m) := - ∑ i : Fin (r + 1),
    ((σ.tail i + p * a i : ℕ) : ZMod (p ^ m)) ^ (r + 2)
  have hseed : ∀ i : Fin (r + 1),
      F ((σ.tail i + p * a i : ℕ) : ZMod (p ^ m)) = σ.tail i := by
    intro i
    rw [map_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hz : (1 : ZMod p) + ∑ i : Fin (r + 1), (σ.tail i : ZMod p) ^ (r + 2) = 0 := by
    have h := (CharP.cast_eq_zero_iff (ZMod p) p
      (1 + ∑ i, σ.tail i ^ (r + 2))).mpr σ.seed_dvd
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow] using h
  have hb : (ZMod.cast b : ZMod p) = 1 := by
    change F b = 1
    dsimp [b]
    simp only [map_neg, map_sum, map_pow, hseed]
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hz)
  obtain ⟨x, hx, hxpow⟩ := power_root_on_one σ.prime hm σ.notdvd b hb
  refine ⟨x, hx, ?_⟩
  dsimp [b] at hxpow
  rw [hxpow, neg_add_cancel]

/-- The least nonnegative representative of the chosen lifted root. -/
noncomputable def seededRoot {p m r : ℕ} (σ : Seed p r) (hm : 0 < m) (a : Fin (r + 1) → ℕ) : ℕ :=
  (Classical.choose (exists_seeded_root σ hm a)).val

lemma seededRoot_lt {p m r : ℕ} (σ : Seed p r) (hm : 0 < m) (a : Fin (r + 1) → ℕ) :
    seededRoot σ hm a < p ^ m := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ σ.prime.ne_zero⟩
  exact ZMod.val_lt _

lemma seededRoot_mod {p m r : ℕ} (σ : Seed p r) (hm : 0 < m) (a : Fin (r + 1) → ℕ) :
    seededRoot σ hm a % p = 1 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ σ.prime.ne_zero⟩
  let : Fact (1 < p) := ⟨σ.prime.one_lt⟩
  have h := (Classical.choose_spec (exists_seeded_root σ hm a)).1
  rw [ZMod.cast_eq_val] at h
  have hv := congrArg ZMod.val h
  simpa only [seededRoot, ZMod.val_natCast, ZMod.val_one] using hv

lemma seededRoot_dvd {p m r : ℕ} (σ : Seed p r) (hm : 0 < m) (a : Fin (r + 1) → ℕ) :
    p ^ m ∣ seededRoot σ hm a ^ (r + 2) +
      ∑ i, (σ.tail i + p * a i) ^ (r + 2) := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ σ.prime.ne_zero⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h := (Classical.choose_spec (exists_seeded_root σ hm a)).2
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_sum, seededRoot,
    ZMod.natCast_zmod_val] using h

/-- The first coordinate has a chosen root plus all its high digits. -/
noncomputable def layerRoot {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) : ℕ :=
  seededRoot σ (layer_modulus_pos r t j) (fun i ↦ (u.2 i).val) +
    p ^ ((r + 2) * (t - j.val)) * u.1.val

/-- A layer of solutions modulo the common modulus `p^((r+2)*t)`. -/
noncomputable def layerTuple {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) : Fin (r + 2) → ℕ :=
  Fin.cons (p ^ j.val * layerRoot σ j u)
    (fun i ↦ p ^ j.val * (σ.tail i + p * (u.2 i).val))

lemma layerRoot_mod {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) : layerRoot σ j u % p = 1 := by
  have hm := layer_modulus_pos r t j
  have hd : p ∣ p ^ ((r + 2) * (t - j.val)) := dvd_pow_self p (by omega)
  have hm0 : p ^ ((r + 2) * (t - j.val)) % p = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [layerRoot, Nat.add_mod, Nat.mul_mod, hm0, seededRoot_mod,
    Nat.mod_eq_of_lt σ.prime.one_lt]

lemma layerRoot_not_dvd {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) : ¬ p ∣ layerRoot σ j u := by
  intro h
  have hz := Nat.mod_eq_zero_of_dvd h
  have ho := layerRoot_mod σ j u
  omega

lemma layerRoot_pos {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) : 0 < layerRoot σ j u := by
  have hn := layerRoot_not_dvd σ j u
  by_contra h
  have : layerRoot σ j u = 0 := by omega
  exact hn (this.symm ▸ dvd_zero p)

/-- The unscaled root is below its available digit range. -/
lemma layerRoot_lt {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) :
    layerRoot σ j u < p ^ ((r + 2) * (t - j.val) + (r + 1) * j.val) := by
  let m := (r + 2) * (t - j.val)
  let h := (r + 1) * j.val
  let z := seededRoot σ (layer_modulus_pos r t j) (fun i ↦ (u.2 i).val)
  have hz : z < p ^ m := seededRoot_lt σ (layer_modulus_pos r t j) _
  have hu : u.1.val < p ^ h := u.1.isLt
  change z + p ^ m * u.1.val < p ^ (m + h)
  calc
    z + p ^ m * u.1.val < p ^ m + p ^ m * u.1.val := Nat.add_lt_add_right hz _
    _ = p ^ m * (u.1.val + 1) := by ring
    _ ≤ p ^ m * p ^ h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hu)
    _ = p ^ (m + h) := by rw [pow_add]

/-- The free tail coordinates occupy their entire congruence classes. -/
lemma layerTail_lt {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) (i : Fin (r + 1)) :
    σ.tail i + p * (u.2 i).val <
      p ^ ((r + 2) * (t - j.val) + (r + 1) * j.val) := by
  let f := (r + 2) * t - j.val - 1
  have hu : (u.2 i).val < p ^ f := (u.2 i).isLt
  calc
    σ.tail i + p * (u.2 i).val < p + p * (u.2 i).val :=
      Nat.add_lt_add_right (σ.tail_lt i) _
    _ = p * ((u.2 i).val + 1) := by ring
    _ ≤ p * p ^ f := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hu)
    _ = p ^ (f + 1) := by rw [pow_succ']
    _ = p ^ ((r + 2) * (t - j.val) + (r + 1) * j.val) := by
      rw [layer_free_exponent r t j]

/-- All coordinates lie in one complete residue interval. -/
lemma layerTuple_lt {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) (i : Fin (r + 2)) :
    layerTuple σ j u i < p ^ ((r + 2) * t) := by
  let L := (r + 2) * (t - j.val) + (r + 1) * j.val
  have hpow : p ^ j.val * p ^ L = p ^ ((r + 2) * t) := by
    rw [← pow_add]
    exact congrArg (p ^ ·) (layer_exponent_decomp r t j)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [layerTuple, Fin.cons_zero]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_left (layerRoot_lt σ j u) (pow_pos σ.prime.pos _)
  · simp only [layerTuple, Fin.cons_succ]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_left (layerTail_lt σ j u i) (pow_pos σ.prime.pos _)

/-- The first coordinate remembers its layer exactly. -/
lemma layerTuple_valuation {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) :
    padicValNat p (layerTuple σ j u 0) = j.val := by
  let : Fact p.Prime := ⟨σ.prime⟩
  simp only [layerTuple, Fin.cons_zero]
  rw [padicValNat.mul (pow_ne_zero _ σ.prime.ne_zero) (Nat.ne_of_gt (layerRoot_pos σ j u)),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (layerRoot_not_dvd σ j u),
    add_zero]

/-- Every layer tuple solves the sum-of-powers congruence modulo the
common modulus. -/
lemma layerTuple_sum_dvd {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) (u : Layer p r t j) :
    p ^ ((r + 2) * t) ∣ ∑ i : Fin (r + 2), (layerTuple σ j u i) ^ (r + 2) := by
  let m := (r + 2) * (t - j.val)
  let z := seededRoot σ (layer_modulus_pos r t j) (fun i ↦ (u.2 i).val)
  let a : Fin (r + 1) → ℕ := fun i ↦ σ.tail i + p * (u.2 i).val
  have hroot : layerRoot σ j u ≡ z [MOD p ^ m] := by
    simp [Nat.ModEq, layerRoot, z, m, Nat.add_mod]
  have hseed : p ^ m ∣ z ^ (r + 2) + ∑ i, a i ^ (r + 2) :=
    seededRoot_dvd σ (layer_modulus_pos r t j) _
  have hbase : p ^ m ∣ (layerRoot σ j u) ^ (r + 2) + ∑ i, a i ^ (r + 2) := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((hroot.pow (r + 2)).add_right (∑ i, a i ^ (r + 2))).trans
      (Nat.modEq_zero_iff_dvd.mpr hseed)
  have hexp : j.val * (r + 2) + m = (r + 2) * t := by
    calc
      j.val * (r + 2) + m =
          j.val + ((r + 2) * (t - j.val) + (r + 1) * j.val) := by dsimp [m]; ring
      _ = (r + 2) * t := layer_exponent_decomp r t j
  have hd := Nat.mul_dvd_mul_left (p ^ (j.val * (r + 2))) hbase
  rw [← pow_add, hexp] at hd
  rw [Fin.sum_univ_succ]
  simp only [layerTuple, Fin.cons_zero, Fin.cons_succ, mul_pow, ← pow_mul,
    ← Finset.mul_sum, ← mul_add]
  exact hd

/-- The free tail digits and high root digit can be recovered from the tuple. -/
lemma layerTuple_injective {p r t : ℕ} (σ : Seed p r)
    (j : Fin t) : Function.Injective (layerTuple σ j) := by
  intro u v heq
  have htail : u.2 = v.2 := by
    funext i
    apply Fin.ext
    have heq_i := congrFun heq i.succ
    simp only [layerTuple, Fin.cons_succ] at heq_i
    have hs := Nat.mul_left_cancel (pow_pos σ.prime.pos _) heq_i
    have hs' := Nat.add_left_cancel hs
    exact Nat.mul_left_cancel σ.prime.pos hs'
  have hroot := congrFun heq 0
  simp only [layerTuple, Fin.cons_zero] at hroot
  have hroot' := Nat.mul_left_cancel (pow_pos σ.prime.pos _) hroot
  apply Prod.ext ?_ htail
  apply Fin.ext
  dsimp [layerRoot] at hroot'
  rw [htail] at hroot'
  have hh := Nat.add_left_cancel hroot'
  exact Nat.mul_left_cancel (pow_pos σ.prime.pos _) hh

/-- Valuation separates the layers, so all parameter tuples are distinct. -/
noncomputable def allTuples {p r t : ℕ} (σ : Seed p r)
    (u : Parameters p r t) : Fin (r + 2) → ℕ :=
  layerTuple σ u.1 u.2

lemma allTuples_injective {p r t : ℕ} (σ : Seed p r) :
    Function.Injective (allTuples (t := t) σ) := by
  rintro ⟨j, u⟩ ⟨l, v⟩ h
  have hv := congrArg (fun a : Fin (r + 2) → ℕ ↦ padicValNat p (a 0)) h
  have hjl : j = l := by
    apply Fin.ext
    simpa only [allTuples, layerTuple_valuation] using hv
  subst l
  have huv : u = v := layerTuple_injective σ j h
  subst v
  rfl


end Polylog322
