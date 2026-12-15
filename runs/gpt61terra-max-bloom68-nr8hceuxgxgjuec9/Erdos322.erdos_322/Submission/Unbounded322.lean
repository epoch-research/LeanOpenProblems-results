import Mathlib
import Submission.Spec

/-!
# An unconditional all-exponent partial result for Erdős 322

For every fixed `k ≥ 3`, the ordered positive representation count in
`Submission.Spec` is unbounded; in fact each fixed threshold is exceeded for
infinitely many `n`. This does **not** prove any lower bound of the form `n^c`
and does not settle either statement in the specification.

The proof uses a single prime divisor of `k-1` and disjoint p-adic valuation
layers. It does not invoke CRT, Dirichlet's theorem, or either conjecture. See `Unbounded322_README.md` for the counting argument.
-/

open Finset
open scoped BigOperators

namespace Unbounded322

/- ## One nonsingular root at an arbitrary prime-power modulus -/


/-- On the residue class `1 mod p`, the k-th power map is injective mod
`p^m` when `p` is prime and does not divide `k`. This is the nonsingular
one-variable lifting lemma, including `p = 2`. -/
theorem power_injective_on_one {p m k : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hk : ¬ p ∣ k) (x y : ZMod (p ^ m))
    (hx : (ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)) x = 1)
    (hy : (ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)) y = 1)
    (hxy : x ^ k = y ^ k) : x = y := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  have hx' : (x.val : ZMod p) = 1 := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hx
  have hy' : (y.val : ZMod p) = 1 := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hy
  have hdiff : (p : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (hx'.trans hy'.symm)
  have hnondvd : ¬ (p : ℤ) ∣ (x.val : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro h
    have h0 : (x.val : ZMod p) = 0 := by
      exact (CharP.cast_eq_zero_iff (ZMod p) p x.val).mpr h
    have hbad : (0 : ZMod p) = 1 := h0.symm.trans hx'
    exact zero_ne_one hbad
  have hknondvd : ¬ (p : ℤ) ∣ (k : ℤ) := by
    simpa only [Int.natCast_dvd_natCast] using hk
  have hdiffpow : (p : ℤ) ^ m ∣ (x.val : ℤ) ^ k - (y.val : ℤ) ^ k := by
    rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [ZMod.natCast_zmod_val, sub_eq_zero] using hxy
  have heq := emultiplicity_pow_sub_pow_of_prime (Nat.prime_iff_prime_int.mp hp)
    hdiff hnondvd hknondvd
  have hdiff' : (p : ℤ) ^ m ∣ (x.val : ℤ) - (y.val : ℤ) := by
    rw [pow_dvd_iff_le_emultiplicity] at hdiffpow ⊢
    rwa [heq] at hdiffpow
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd
    ((x.val : ℤ) - (y.val : ℤ)) (p ^ m)).mpr (by simpa only [Int.natCast_pow] using hdiff')
  simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hcast

/-- Each residue `1 mod p` has a k-th root in the same residue class, at
arbitrary prime-power modulus. -/
theorem power_root_on_one {p m k : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hk : ¬ p ∣ k) (b : ZMod (p ^ m))
    (hb : (ZMod.cast b : ZMod p) = 1) :
    ∃ x : ZMod (p ^ m), (ZMod.cast x : ZMod p) = 1 ∧ x ^ k = b := by
  classical
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d : p ∣ p ^ m := dvd_pow_self p (by omega)
  let P := {x : ZMod (p ^ m) // (ZMod.cast x : ZMod p) = 1}
  let f : P → P := fun x ↦ ⟨x.val ^ k, by
    rw [ZMod.cast_pow d, x.property, one_pow]⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply power_injective_on_one hp hm hk
    · simpa only [ZMod.castHom_apply] using x.property
    · simpa only [ZMod.castHom_apply] using y.property
    · exact congrArg Subtype.val h
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hf) (⟨b, hb⟩ : P)
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- The initial nonsingular zero has one coordinate zero and the rest one. -/
def seed {r : ℕ} (i : Fin (r + 1)) : ℕ := if i = 0 then 0 else 1

lemma sum_seed_powers (r k : ℕ) (hk : 0 < k) (p : ℕ) :
    ∑ i : Fin (r + 1), ((seed i : ℕ) : ZMod p) ^ k = (r : ZMod p) := by
  rw [Fin.sum_univ_succ]
  simp [seed, Nat.ne_of_gt hk]

/-- A prime divisor of `r+1` gives the nonsingular zero
`(1,0,1,...,1)` of the sum of `(r+2)`-nd powers. For arbitrary perturbations
of the last `r+1` coordinates by multiples of p, one can lift the first
coordinate to a zero modulo `p^m`. -/
theorem exists_seeded_root {p m r : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdiv : p ∣ r + 1) (a : Fin (r + 1) → ℕ) :
    ∃ x : ZMod (p ^ m),
      (ZMod.cast x : ZMod p) = 1 ∧
      x ^ (r + 2) + ∑ i, ((seed i + p * a i : ℕ) : ZMod (p ^ m)) ^ (r + 2) = 0 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hnot : ¬p ∣ r + 2 := by
    intro h
    have : p ∣ (r + 2) - (r + 1) := Nat.dvd_sub h hdiv
    exact hp.not_dvd_one (by simpa using this)
  let d : p ∣ p ^ m := dvd_pow_self p (by omega)
  let F : ZMod (p ^ m) →+* ZMod p := ZMod.castHom d (ZMod p)
  let b : ZMod (p ^ m) := - ∑ i : Fin (r + 1),
    ((seed i + p * a i : ℕ) : ZMod (p ^ m)) ^ (r + 2)
  have hseed : ∀ i : Fin (r + 1),
      F ((seed i + p * a i : ℕ) : ZMod (p ^ m)) = seed i := by
    intro i
    rw [map_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hsum : (∑ i : Fin (r + 1), (seed i : ZMod p) ^ (r + 2)) = (r : ZMod p) := by
    exact sum_seed_powers r (r + 2) (by omega) p
  have hz : ((r + 1 : ℕ) : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p (r + 1)).mpr hdiv
  have hb : (ZMod.cast b : ZMod p) = 1 := by
    change F b = 1
    dsimp [b]
    simp only [map_neg, map_sum, map_pow, hseed, hsum]
    have hz' : (r : ZMod p) + 1 = 0 := by simpa using hz
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hz')
  obtain ⟨x, hx, hxpow⟩ := power_root_on_one hp hm hnot b hb
  refine ⟨x, hx, ?_⟩
  dsimp [b] at hxpow
  rw [hxpow, neg_add_cancel]

/-- The least nonnegative representative of the chosen lifted root. -/
noncomputable def seededRoot {p m r : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdiv : p ∣ r + 1) (a : Fin (r + 1) → ℕ) : ℕ :=
  (Classical.choose (exists_seeded_root hp hm hdiv a)).val

lemma seededRoot_lt {p m r : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdiv : p ∣ r + 1) (a : Fin (r + 1) → ℕ) :
    seededRoot hp hm hdiv a < p ^ m := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact ZMod.val_lt _

lemma seededRoot_mod {p m r : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdiv : p ∣ r + 1) (a : Fin (r + 1) → ℕ) :
    seededRoot hp hm hdiv a % p = 1 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  have h := (Classical.choose_spec (exists_seeded_root hp hm hdiv a)).1
  rw [ZMod.cast_eq_val] at h
  have hv := congrArg ZMod.val h
  simpa only [seededRoot, ZMod.val_natCast, ZMod.val_one] using hv

lemma seededRoot_dvd {p m r : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdiv : p ∣ r + 1) (a : Fin (r + 1) → ℕ) :
    p ^ m ∣ seededRoot hp hm hdiv a ^ (r + 2) +
      ∑ i, (seed i + p * a i) ^ (r + 2) := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h := (Classical.choose_spec (exists_seeded_root hp hm hdiv a)).2
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_sum, seededRoot,
    ZMod.natCast_zmod_val] using h

/- ## Disjoint valuation layers -/


/-- A layer has one high digit and `r+1` freely varying tail coordinates.
The whole tuple has `r+2` coordinates, and the exponent is also `r+2`. -/
abbrev Layer (p r t : ℕ) (j : Fin t) : Type :=
  Fin (p ^ ((r + 1) * j.val)) ×
    (Fin (r + 1) → Fin (p ^ ((r + 2) * t - j.val - 1)))

/-- Disjoint layers are indexed by the exact p-adic valuation of coordinate 0. -/
abbrev Parameters (p r t : ℕ) : Type := Σ j : Fin t, Layer p r t j

lemma layer_modulus_pos (r t : ℕ) (j : Fin t) : 0 < (r + 2) * (t - j.val) := by
  have hj : 0 < t - j.val := by omega
  exact Nat.mul_pos (by omega) hj

lemma layer_exponent_decomp (r t : ℕ) (j : Fin t) :
    j.val + ((r + 2) * (t - j.val) + (r + 1) * j.val) = (r + 2) * t := by
  have ht : t - j.val + j.val = t := Nat.sub_add_cancel (Nat.le_of_lt j.isLt)
  have hh : (r + 2) * (t - j.val) + (r + 2) * j.val = (r + 2) * t := by
    rw [← Nat.mul_add, ht]
  have hdis : (r + 2) * j.val = (r + 1) * j.val + j.val := by ring
  omega

lemma layer_free_exponent (r t : ℕ) (j : Fin t) :
    ((r + 2) * t - j.val - 1) + 1 =
      (r + 2) * (t - j.val) + (r + 1) * j.val := by
  have h := layer_exponent_decomp r t j
  have hm := layer_modulus_pos r t j
  omega

/-- Every valuation layer has the same cardinality. -/
theorem parameters_card (p r t : ℕ) :
    Fintype.card (Parameters p r t) =
      t * p ^ (((r + 2) * t - 1) * (r + 1)) := by
  classical
  have hterm (j : Fin t) :
      p ^ ((r + 1) * j.val) *
          (p ^ ((r + 2) * t - j.val - 1)) ^ (r + 1) =
        p ^ (((r + 2) * t - 1) * (r + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have h := layer_exponent_decomp r t j
    have hm := layer_modulus_pos r t j
    calc
      (r + 1) * j.val + ((r + 2) * t - j.val - 1) * (r + 1) =
          (j.val + ((r + 2) * t - j.val - 1)) * (r + 1) := by ring
      _ = ((r + 2) * t - 1) * (r + 1) := by
        congr 1
        omega
  unfold Parameters Layer
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

/-- The first coordinate has a chosen root plus all its high digits. -/
noncomputable def layerRoot {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) : ℕ :=
  seededRoot hp (layer_modulus_pos r t j) hdiv (fun i ↦ (u.2 i).val) +
    p ^ ((r + 2) * (t - j.val)) * u.1.val

/-- A layer of solutions modulo the common modulus `p^((r+2)*t)`. -/
noncomputable def layerTuple {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) : Fin (r + 2) → ℕ :=
  Fin.cons (p ^ j.val * layerRoot hp hdiv j u)
    (fun i ↦ p ^ j.val * (seed i + p * (u.2 i).val))

lemma layerRoot_mod {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) : layerRoot hp hdiv j u % p = 1 := by
  have hm := layer_modulus_pos r t j
  have hd : p ∣ p ^ ((r + 2) * (t - j.val)) := dvd_pow_self p (by omega)
  have hm0 : p ^ ((r + 2) * (t - j.val)) % p = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [layerRoot, Nat.add_mod, Nat.mul_mod, hm0, seededRoot_mod,
    Nat.mod_eq_of_lt hp.one_lt]

lemma layerRoot_not_dvd {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) : ¬ p ∣ layerRoot hp hdiv j u := by
  intro h
  have hz := Nat.mod_eq_zero_of_dvd h
  have ho := layerRoot_mod hp hdiv j u
  omega

lemma layerRoot_pos {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) : 0 < layerRoot hp hdiv j u := by
  have hn := layerRoot_not_dvd hp hdiv j u
  by_contra h
  have : layerRoot hp hdiv j u = 0 := by omega
  exact hn (this.symm ▸ dvd_zero p)

lemma seed_lt_prime {p r : ℕ} (hp : p.Prime) (i : Fin (r + 1)) : seed i < p := by
  have hp1 := hp.one_lt
  unfold seed
  split_ifs <;> omega

/-- The unscaled root is below its available digit range. -/
lemma layerRoot_lt {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) :
    layerRoot hp hdiv j u < p ^ ((r + 2) * (t - j.val) + (r + 1) * j.val) := by
  let m := (r + 2) * (t - j.val)
  let h := (r + 1) * j.val
  let z := seededRoot hp (layer_modulus_pos r t j) hdiv (fun i ↦ (u.2 i).val)
  have hz : z < p ^ m := seededRoot_lt hp (layer_modulus_pos r t j) hdiv _
  have hu : u.1.val < p ^ h := u.1.isLt
  change z + p ^ m * u.1.val < p ^ (m + h)
  calc
    z + p ^ m * u.1.val < p ^ m + p ^ m * u.1.val := Nat.add_lt_add_right hz _
    _ = p ^ m * (u.1.val + 1) := by ring
    _ ≤ p ^ m * p ^ h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hu)
    _ = p ^ (m + h) := by rw [pow_add]

/-- The free tail coordinates occupy their entire congruence classes. -/
lemma layerTail_lt {p r t : ℕ} (hp : p.Prime)
    (j : Fin t) (u : Layer p r t j) (i : Fin (r + 1)) :
    seed i + p * (u.2 i).val <
      p ^ ((r + 2) * (t - j.val) + (r + 1) * j.val) := by
  let f := (r + 2) * t - j.val - 1
  have hu : (u.2 i).val < p ^ f := (u.2 i).isLt
  calc
    seed i + p * (u.2 i).val < p + p * (u.2 i).val :=
      Nat.add_lt_add_right (seed_lt_prime hp i) _
    _ = p * ((u.2 i).val + 1) := by ring
    _ ≤ p * p ^ f := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hu)
    _ = p ^ (f + 1) := by rw [pow_succ']
    _ = p ^ ((r + 2) * (t - j.val) + (r + 1) * j.val) := by
      rw [layer_free_exponent r t j]

/-- All coordinates lie in one complete residue interval. -/
lemma layerTuple_lt {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) (i : Fin (r + 2)) :
    layerTuple hp hdiv j u i < p ^ ((r + 2) * t) := by
  let L := (r + 2) * (t - j.val) + (r + 1) * j.val
  have hpow : p ^ j.val * p ^ L = p ^ ((r + 2) * t) := by
    rw [← pow_add]
    exact congrArg (p ^ ·) (layer_exponent_decomp r t j)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [layerTuple, Fin.cons_zero]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_left (layerRoot_lt hp hdiv j u) (pow_pos hp.pos _)
  · simp only [layerTuple, Fin.cons_succ]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_left (layerTail_lt hp j u i) (pow_pos hp.pos _)

/-- The first coordinate remembers its layer exactly. -/
lemma layerTuple_valuation {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) :
    padicValNat p (layerTuple hp hdiv j u 0) = j.val := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [layerTuple, Fin.cons_zero]
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (Nat.ne_of_gt (layerRoot_pos hp hdiv j u)),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (layerRoot_not_dvd hp hdiv j u),
    add_zero]

/-- Every layer tuple solves the sum-of-powers congruence modulo the
common modulus. -/
lemma layerTuple_sum_dvd {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) (u : Layer p r t j) :
    p ^ ((r + 2) * t) ∣ ∑ i : Fin (r + 2), (layerTuple hp hdiv j u i) ^ (r + 2) := by
  let m := (r + 2) * (t - j.val)
  let z := seededRoot hp (layer_modulus_pos r t j) hdiv (fun i ↦ (u.2 i).val)
  let a : Fin (r + 1) → ℕ := fun i ↦ seed i + p * (u.2 i).val
  have hroot : layerRoot hp hdiv j u ≡ z [MOD p ^ m] := by
    simp [Nat.ModEq, layerRoot, z, m, Nat.add_mod]
  have hseed : p ^ m ∣ z ^ (r + 2) + ∑ i, a i ^ (r + 2) :=
    seededRoot_dvd hp (layer_modulus_pos r t j) hdiv _
  have hbase : p ^ m ∣ (layerRoot hp hdiv j u) ^ (r + 2) + ∑ i, a i ^ (r + 2) := by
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
lemma layerTuple_injective {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (j : Fin t) : Function.Injective (layerTuple hp hdiv j) := by
  intro u v heq
  have htail : u.2 = v.2 := by
    funext i
    apply Fin.ext
    have heq_i := congrFun heq i.succ
    simp only [layerTuple, Fin.cons_succ] at heq_i
    have hs := Nat.mul_left_cancel (pow_pos hp.pos _) heq_i
    have hs' := Nat.add_left_cancel hs
    exact Nat.mul_left_cancel hp.pos hs'
  have hroot := congrFun heq 0
  simp only [layerTuple, Fin.cons_zero] at hroot
  have hroot' := Nat.mul_left_cancel (pow_pos hp.pos _) hroot
  apply Prod.ext ?_ htail
  apply Fin.ext
  dsimp [layerRoot] at hroot'
  rw [htail] at hroot'
  have hh := Nat.add_left_cancel hroot'
  exact Nat.mul_left_cancel (pow_pos hp.pos _) hh

/-- Valuation separates the layers, so all parameter tuples are distinct. -/
noncomputable def allTuples {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (u : Parameters p r t) : Fin (r + 2) → ℕ :=
  layerTuple hp hdiv u.1 u.2

lemma allTuples_injective {p r t : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1) :
    Function.Injective (allTuples (t := t) hp hdiv) := by
  rintro ⟨j, u⟩ ⟨l, v⟩ h
  have hv := congrArg (fun a : Fin (r + 2) → ℕ ↦ padicValNat p (a 0)) h
  have hjl : j = l := by
    apply Fin.ext
    simpa only [allTuples, layerTuple_valuation] using hv
  subst l
  have huv : u = v := layerTuple_injective hp hdiv j h
  subst v
  rfl

/- ## Pigeonhole and the all-exponent theorem -/


/-- A finite box of distinct congruence solutions yields a large fiber of the
actual positive sum-of-powers map. The extra `+1` counts the possible zero
quotient, and shifting by `q` makes every base positive. -/
theorem box_pigeonhole {α : Type} [Fintype α] (k q B : ℕ)
    (hk : 0 < k) (hq : 0 < q) (raw : α → Fin k → ℕ)
    (hinj : Function.Injective raw)
    (hbound : ∀ a i, raw a i < q)
    (hmod : ∀ a, q ∣ ∑ i, (raw a i) ^ k)
    (hlarge : (k * 2 ^ k * q ^ (k - 1) + 1) * (B + 1) ≤ Fintype.card α) :
    ∃ n, q ≤ n ∧ n ≤ k * (2 * q) ^ k ∧ B < Erdos322.representationCount k n := by
  classical
  let shifted : α → Fin k → ℕ := fun a i ↦ raw a i + q
  let S : α → ℕ := fun a ↦ ∑ i, shifted a i ^ k
  let D : ℕ := k * 2 ^ k * q ^ (k - 1)
  have hspos (a : α) (i : Fin k) : 0 < shifted a i := by
    dsimp [shifted]
    omega
  have hsbound (a : α) (i : Fin k) : shifted a i ≤ 2 * q := by
    dsimp [shifted]
    have := hbound a i
    omega
  have hSbound (a : α) : S a ≤ k * (2 * q) ^ k := by
    calc
      S a ≤ ∑ _i : Fin k, (2 * q) ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.pow_le_pow_left (hsbound a i) k
      _ = k * (2 * q) ^ k := by simp
  have hSdvd (a : α) : q ∣ S a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hr : (((∑ i, (raw a i) ^ k : ℕ) : ZMod q)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hmod a)
    simpa only [S, shifted, Nat.cast_sum, Nat.cast_pow, Nat.cast_add,
      ZMod.natCast_self, add_zero] using hr
  have hp : q ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hboundD : k * (2 * q) ^ k = q * D := by
    dsimp [D]
    rw [mul_pow, hp]
    ring
  let f : α → ℕ := fun a ↦ S a / q
  have hmaps : ∀ a ∈ (Finset.univ : Finset α), f a ∈ Finset.range (D + 1) := by
    intro a ha
    apply Finset.mem_range.mpr
    have hle : S a ≤ q * D := (hSbound a).trans_eq hboundD
    have hf : f a ≤ D := Nat.div_le_of_le_mul hle
    omega
  have hcard : (Finset.range (D + 1)).card * (B + 1) ≤
      (Finset.univ : Finset α).card := by
    simpa [D] using hlarge
  obtain ⟨b, hb, hfiber⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
      Finset.nonempty_range_add_one hcard
  let T : Finset α := (Finset.univ : Finset α).filter (fun a ↦ f a = b)
  have hT : B + 1 ≤ T.card := hfiber
  let n := b * q
  have hsum (a : α) (ha : a ∈ T) : S a = n := by
    have ha' : f a = b := (Finset.mem_filter.mp ha).2
    calc
      S a = (S a / q) * q := (Nat.div_mul_cancel (hSdvd a)).symm
      _ = b * q := by rw [show S a / q = b from ha']
  have hcoord (a : α) (ha : a ∈ T) (i : Fin k) : shifted a i ≤ n := by
    calc
      shifted a i ≤ shifted a i ^ k := Nat.le_self_pow (Nat.ne_of_gt hk) _
      _ ≤ S a := by
        dsimp [S]
        exact Finset.single_le_sum (f := fun j : Fin k ↦ shifted a j ^ k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hsum a ha
  have hnonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hnonempty
  have hq_n : q ≤ n := by
    let i₀ : Fin k := ⟨0, hk⟩
    have hqi : q ≤ shifted a₀ i₀ := by dsimp [shifted]; omega
    exact hqi.trans (hcoord a₀ ha₀ i₀)
  have hn_upper : n ≤ k * (2 * q) ^ k := by
    rw [← hsum a₀ ha₀]
    exact hSbound a₀
  let U : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)
  let g : α → (Fin k → Fin (n + 1)) := fun a i ↦
    ⟨min (shifted a i) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hgcoord (a : α) (ha : a ∈ T) (i : Fin k) : (g a i : ℕ) = shifted a i := by
    simp only [g, Nat.min_eq_left (hcoord a ha i)]
  have hTU : T.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn g
    · intro a ha
      change g a ∈ U
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro i
        rw [hgcoord a ha i]
        exact hspos a i
      · simp only [hgcoord a ha, ← hsum a ha, S]
    · intro a ha b' hb' hab
      apply hinj
      funext i
      have heq := congrArg (fun v : Fin k → Fin (n + 1) ↦ (v i : ℕ)) hab
      rw [hgcoord a ha i, hgcoord b' hb' i] at heq
      exact Nat.add_right_cancel heq
  refine ⟨n, hq_n, hn_upper, ?_⟩
  change B < U.card
  omega

/-- A finite, explicit one-prime bound: whenever `t` is at least the
indicated multiple of `B+1`, some positive integer between `q` and
`(r+2)(2q)^(r+2)` has more than `B` representations, where
`q = p^((r+2)t)`. -/
theorem one_prime_layer_bound {p r t B : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (ht : ((r + 2) * 2 ^ (r + 2) * p ^ (r + 1) + 1) * (B + 1) ≤ t) :
    ∃ n, p ^ ((r + 2) * t) ≤ n ∧
      n ≤ (r + 2) * (2 * p ^ ((r + 2) * t)) ^ (r + 2) ∧
      B < Erdos322.representationCount (r + 2) n := by
  classical
  let q := p ^ ((r + 2) * t)
  let P := p ^ (((r + 2) * t - 1) * (r + 1))
  let C := (r + 2) * 2 ^ (r + 2) * p ^ (r + 1)
  have htpos : 0 < t := by
    have h := ht
    have hpos : 0 < ((r + 2) * 2 ^ (r + 2) * p ^ (r + 1) + 1) * (B + 1) := by
      positivity
    omega
  have hkt : 0 < (r + 2) * t := Nat.mul_pos (by omega) htpos
  have hqpow : q ^ (r + 1) = p ^ (r + 1) * P := by
    dsimp [q, P]
    rw [← pow_mul, ← pow_add]
    congr 1
    calc
      (r + 2) * t * (r + 1) =
          (((r + 2) * t - 1) + 1) * (r + 1) := by rw [Nat.sub_add_cancel hkt]
      _ = (r + 1) + ((r + 2) * t - 1) * (r + 1) := by ring
  have hD : (r + 2) * 2 ^ (r + 2) * q ^ (r + 1) = C * P := by
    rw [hqpow]
    dsimp [C]
    ring
  have hPpos : 0 < P := by dsimp [P]; exact pow_pos hp.pos _
  have hbins : (r + 2) * 2 ^ (r + 2) * q ^ (r + 1) + 1 ≤ (C + 1) * P := by
    rw [hD]
    nlinarith
  have hlarge : ((r + 2) * 2 ^ (r + 2) * q ^ ((r + 2) - 1) + 1) * (B + 1) ≤
      Fintype.card (Parameters p r t) := by
    simp only [show r + 2 - 1 = r + 1 by omega]
    calc
      ((r + 2) * 2 ^ (r + 2) * q ^ (r + 1) + 1) * (B + 1) ≤
          ((C + 1) * P) * (B + 1) := Nat.mul_le_mul_right _ hbins
      _ = ((C + 1) * (B + 1)) * P := by ring
      _ ≤ t * P := Nat.mul_le_mul_right P ht
      _ = Fintype.card (Parameters p r t) := by rw [parameters_card]
  have hqpos : 0 < q := by dsimp [q]; exact pow_pos hp.pos _
  have hbound : ∀ u : Parameters p r t, ∀ i,
      allTuples hp hdiv u i < q := by
    rintro ⟨j, u⟩ i
    exact layerTuple_lt hp hdiv j u i
  have hmod : ∀ u : Parameters p r t,
      q ∣ ∑ i, (allTuples hp hdiv u i) ^ (r + 2) := by
    rintro ⟨j, u⟩
    exact layerTuple_sum_dvd hp hdiv j u
  exact box_pigeonhole (r + 2) q B (by omega) hqpos (allTuples hp hdiv)
    (allTuples_injective hp hdiv) hbound hmod hlarge

/-- The witness can be chosen beyond any prescribed `N`. -/
theorem exists_count_gt_above (k B N : ℕ) (hk : 3 ≤ k) :
    ∃ n, N < n ∧ B < Erdos322.representationCount k n := by
  let r := k - 2
  have hkr : k = r + 2 := by dsimp [r]; omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (n := r + 1) (by omega)
  let T := ((r + 2) * 2 ^ (r + 2) * p ^ (r + 1) + 1) * (B + 1)
  let t := T + N
  have ht : ((r + 2) * 2 ^ (r + 2) * p ^ (r + 1) + 1) * (B + 1) ≤ t := by
    dsimp [T, t]
    omega
  obtain ⟨n, hn, hnupper, hcount⟩ := one_prime_layer_bound hp hdiv ht
  have htexp : t ≤ (r + 2) * t := by nlinarith
  have hpow : t < p ^ ((r + 2) * t) :=
    (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos htexp)
  have hNt : N ≤ t := by dsimp [t]; omega
  refine ⟨n, lt_of_lt_of_le (lt_of_le_of_lt hNt hpow) hn, ?_⟩
  simpa only [hkr] using hcount

/-- For each fixed exponent `k ≥ 3`, the representation count is unbounded. -/
theorem representationCount_unbounded (k : ℕ) (hk : 3 ≤ k) :
    ∀ B : ℕ, ∃ n : ℕ, B < Erdos322.representationCount k n := by
  intro B
  obtain ⟨n, _, hn⟩ := exists_count_gt_above k B 0 hk
  exact ⟨n, hn⟩

/-- Stronger form: every fixed threshold is exceeded infinitely often. This is
not a positive-power bound. -/
theorem infinitely_many_above (k : ℕ) (hk : 3 ≤ k) (B : ℕ) :
    {n : ℕ | B < Erdos322.representationCount k n}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := Set.Finite.bddAbove hfin
  obtain ⟨n, hn, hc⟩ := exists_count_gt_above k B N hk
  exact (not_lt_of_ge (hN hc)) hn

/-- Fully quantified version, matching the all-exponents partial result. -/
theorem all_exponents_infinitely_many :
    ∀ k : ℕ, 3 ≤ k → ∀ B : ℕ,
      {n : ℕ | B < Erdos322.representationCount k n}.Infinite :=
  fun k hk B ↦ infinitely_many_above k hk B


end Unbounded322
