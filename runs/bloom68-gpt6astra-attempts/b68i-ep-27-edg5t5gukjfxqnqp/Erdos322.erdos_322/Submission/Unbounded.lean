import Submission.Cubic

/-!
# Unbounded representation counts

This file concerns only unboundedness of the number of representations by `k`
positive `k`th powers. It does not assert a positive-power lower bound in `n`.
The count used throughout is `Erdos322Cubic.representationCount`.

The elementary modular argument works with a composite modulus: `m = k^k + 1`.
The solution `(1,k,0,...)` modulo `m` has invertible first derivative. Primitive
solutions lift, while solutions divisible by `m` provide a second, disjoint
family. Iterating this observation supplies arbitrarily large average counts.
-/

namespace Erdos322Unbounded

open Erdos322Cubic

/-- An injectively indexed family of positive representations bounds the count. -/
theorem count_ge_of_injective {A : Type*} [Fintype A] {k n : ℕ} (hk : k ≠ 0)
    (a : A → Fin k → ℕ) (hpos : ∀ x i, 0 < a x i)
    (hsum : ∀ x, ∑ i, a x i ^ k = n) (hinj : Function.Injective a) :
    Fintype.card A ≤ representationCount k n := by
  classical
  have hle (x : A) (i : Fin k) : a x i ≤ n := by
    calc
      a x i ≤ a x i ^ k := Nat.le_self_pow hk _
      _ ≤ ∑ j, a x j ^ k :=
        Finset.single_le_sum (f := fun j ↦ a x j ^ k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hsum x
  let f (x : A) : Fin k → Fin (n + 1) :=
    fun i ↦ ⟨a x i, Nat.lt_succ_of_le (hle x i)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply hinj
    funext i
    exact congrArg (fun z ↦ (z i).val) h
  unfold representationCount
  simpa only [Finset.card_univ] using
    (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset A)) f
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos x, hsum x⟩)
      hf.injOn)

/-- The first-order binomial formula modulo the next power of the modulus. -/
lemma pow_add_linear_mod (m L k a d : ℕ) (hL : 1 ≤ L) :
    (a + m ^ L * d) ^ k ≡ a ^ k + k * a ^ (k - 1) * (m ^ L * d)
      [MOD m ^ (L + 1)] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have hz : (((m : ZMod (m ^ (L + 1))) ^ L * d) ^ 2) = 0 := by
    rw [mul_pow, ← pow_mul]
    rw [ZMod.natCast_pow_eq_zero_of_le m (by omega : L + 1 ≤ L * 2), zero_mul]
  simpa [Polynomial.derivative_X_pow] using Polynomial.eval_add_of_sq_eq_zero
    (Polynomial.X ^ k : Polynomial (ZMod (m ^ (L + 1)))) a
    ((m : ZMod (m ^ (L + 1))) ^ L * d) hz

/-- Solving the one-digit linear congruence used in root lifting. -/
lemma exists_correction {m k : ℕ} (hm : 0 < m) (hkm : k.Coprime m) (h : ℕ) :
    ∃ d < m, m ∣ h + k * d := by
  let : NeZero m := ⟨hm.ne'⟩
  let z : ZMod m := -(h : ZMod m) * (k : ZMod m)⁻¹
  refine ⟨z.val, z.val_lt, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  calc
    (h : ZMod m) + k * (-h * (k : ZMod m)⁻¹) =
        h - h * (k * (k : ZMod m)⁻¹) := by ring
    _ = 0 := by rw [ZMod.coe_mul_inv_eq_one k hkm]; ring

/-- A root congruent to `1` modulo `m` lifts through every power of `m`.
Primality of `m` is not needed. -/
theorem exists_lifted_root {m k c : ℕ} (hm : 1 < m) (hkm : k.Coprime m)
    (hc : m ∣ 1 + c) (L : ℕ) :
    ∃ a < m ^ (L + 1), a ≡ 1 [MOD m] ∧ m ^ (L + 1) ∣ a ^ k + c := by
  induction L with
  | zero =>
      refine ⟨1, by simpa using hm, Nat.ModEq.rfl, ?_⟩
      simpa using hc
  | succ L ih =>
      obtain ⟨a, ha, ha1, hroot⟩ := ih
      obtain ⟨h, hh⟩ := hroot
      obtain ⟨d, hd, hdiv⟩ := exists_correction (by omega) hkm h
      refine ⟨a + m ^ (L + 1) * d, ?_, ?_, ?_⟩
      · calc
          a + m ^ (L + 1) * d < m ^ (L + 1) + m ^ (L + 1) * d :=
            Nat.add_lt_add_right ha _
          _ = m ^ (L + 1) * (d + 1) := by ring
          _ ≤ m ^ (L + 1) * m := Nat.mul_le_mul_left _ (by omega)
          _ = m ^ (L + 1 + 1) := (pow_succ _ _).symm
      · have hz : m ^ (L + 1) * d ≡ 0 [MOD m] :=
          (dvd_mul_of_dvd_left (dvd_pow_self m (by omega)) d).modEq_zero_nat
        simpa using ha1.add hz
      · apply Nat.modEq_zero_iff_dvd.mp
        have hder : k * a ^ (k - 1) * d ≡ k * d [MOD m] := by
          simpa using ((ha1.pow (k - 1)).mul_left k).mul_right d
        have hder' := hder.mul_left' (m ^ (L + 1))
        rw [← pow_succ] at hder'
        calc
          (a + m ^ (L + 1) * d) ^ k + c ≡
              (a ^ k + c) + m ^ (L + 1) * (k * a ^ (k - 1) * d)
              [MOD m ^ (L + 1 + 1)] := by
            convert (pow_add_linear_mod m (L + 1) k a d (by omega)).add_right c using 1
            ring
          _ ≡ m ^ (L + 1) * h + m ^ (L + 1) * (k * d)
              [MOD m ^ (L + 1 + 1)] := by
            rw [hh]
            exact Nat.ModEq.rfl.add hder'
          _ = m ^ (L + 1) * (h + k * d) := by ring
          _ ≡ 0 [MOD m ^ (L + 1 + 1)] := by
            apply Nat.modEq_zero_iff_dvd.mpr
            rw [pow_succ]
            exact Nat.mul_dvd_mul_left _ hdiv

/-- Tuples of residues whose power sum is zero modulo `q`. -/
abbrev ModularTuple (k q : ℕ) :=
  {x : Fin k → Fin q // q ∣ ∑ i, (x i : ℕ) ^ k}

/-- A fixed non-singular solution modulo `m` supplies a full family of lifts. -/
theorem primitive_family {d m : ℕ} (hm : 1 < m) (hkm : (d + 1).Coprime m)
    (b : Fin d → ℕ) (hb : ∀ i, b i < m)
    (hseed : m ∣ 1 + ∑ i, b i ^ (d + 1)) (L : ℕ) :
    ∃ f : (Fin d → Fin (m ^ L)) → ModularTuple (d + 1) (m ^ (L + 1)),
      Function.Injective f ∧ ∀ x, ((f x).val 0 : ℕ) ≡ 1 [MOD m] := by
  classical
  let v (x : Fin d → Fin (m ^ L)) (i : Fin d) := b i + m * (x i : ℕ)
  have hv (x : Fin d → Fin (m ^ L)) (i : Fin d) : v x i < m ^ (L + 1) := by
    calc
      b i + m * (x i : ℕ) < m + m * (x i : ℕ) := Nat.add_lt_add_right (hb i) _
      _ = m * ((x i : ℕ) + 1) := by ring
      _ ≤ m * m ^ L := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (x i).isLt)
      _ = m ^ (L + 1) := by rw [pow_succ]; ring
  have hvmod (x : Fin d → Fin (m ^ L)) (i : Fin d) : v x i ≡ b i [MOD m] := by
    simp [v, Nat.ModEq]
  have hc (x : Fin d → Fin (m ^ L)) : m ∣ 1 + ∑ i, v x i ^ (d + 1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((Nat.ModEq.sum fun i _ ↦ (hvmod x i).pow (d + 1)).add_left 1).trans
      hseed.modEq_zero_nat
  choose a ha ha1 haroot using fun x ↦ exists_lifted_root hm hkm (hc x) L
  let f (x : Fin d → Fin (m ^ L)) : ModularTuple (d + 1) (m ^ (L + 1)) :=
    ⟨Fin.cons ⟨a x, ha x⟩ (fun i ↦ ⟨v x i, hv x i⟩), by
      simpa [Fin.sum_univ_succ] using haroot x⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    funext i
    apply Fin.ext
    have hi := congrArg (fun z : ModularTuple (d + 1) (m ^ (L + 1)) ↦
      (z.val i.succ).val) h
    change b i + m * (x i : ℕ) = b i + m * (y i : ℕ) at hi
    exact Nat.mul_left_cancel (by omega) (Nat.add_left_cancel hi)
  · intro x
    exact ha1 x

/-- Scaling a solution by `m` leaves `d` free higher digits in every coordinate. -/
theorem singular_family {d m : ℕ} (hm : 0 < m) (L : ℕ) :
    ∃ f : ModularTuple (d + 1) (m ^ L) × (Fin (d + 1) → Fin (m ^ d)) →
        ModularTuple (d + 1) (m ^ (L + d + 1)),
      Function.Injective f ∧ ∀ x, ((f x).val 0 : ℕ) ≡ 0 [MOD m] := by
  let v (x : ModularTuple (d + 1) (m ^ L) × (Fin (d + 1) → Fin (m ^ d)))
      (i : Fin (d + 1)) := (x.1.val i : ℕ) + m ^ L * (x.2 i : ℕ)
  have hv x (i : Fin (d + 1)) : v x i < m ^ L * m ^ d := by
    calc
      (x.1.val i : ℕ) + m ^ L * (x.2 i : ℕ) < m ^ L + m ^ L * (x.2 i : ℕ) :=
        Nat.add_lt_add_right (x.1.val i).isLt _
      _ = m ^ L * ((x.2 i : ℕ) + 1) := by ring
      _ ≤ m ^ L * m ^ d := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (x.2 i).isLt)
  have hbound x (i : Fin (d + 1)) : m * v x i < m ^ (L + d + 1) := by
    calc
      m * v x i < m * (m ^ L * m ^ d) := Nat.mul_lt_mul_of_pos_left (hv x i) hm
      _ = m ^ (L + d + 1) := by rw [pow_succ, pow_add]; ring
  have hroot x : m ^ L ∣ ∑ i, v x i ^ (d + 1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (Nat.ModEq.sum fun i _ ↦ ?_).trans x.1.property.modEq_zero_nat
    apply Nat.ModEq.pow
    simp [v, Nat.ModEq]
  let f (x : ModularTuple (d + 1) (m ^ L) × (Fin (d + 1) → Fin (m ^ d))) :
      ModularTuple (d + 1) (m ^ (L + d + 1)) :=
    ⟨fun i ↦ ⟨m * v x i, hbound x i⟩, by
      simp only [mul_pow, ← Finset.mul_sum]
      rw [show L + d + 1 = (d + 1) + L by omega, pow_add]
      exact Nat.mul_dvd_mul_left _ (hroot x)⟩
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨x, u⟩ ⟨y, w⟩ h
    have he (i : Fin (d + 1)) :
        (x.val i : ℕ) + m ^ L * (u i : ℕ) = (y.val i : ℕ) + m ^ L * (w i : ℕ) := by
      have hi := congrArg (fun z : ModularTuple (d + 1) (m ^ (L + d + 1)) ↦
        (z.val i).val) h
      exact Nat.mul_left_cancel hm hi
    have hxy : x = y := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hi := congrArg (fun n ↦ n % m ^ L) (he i)
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.val i).isLt,
        Nat.mod_eq_of_lt (y.val i).isLt] using hi
    apply Prod.ext hxy
    funext i
    apply Fin.ext
    have hi := he i
    rw [hxy] at hi
    exact Nat.mul_left_cancel (pow_pos hm _) (Nat.add_left_cancel hi)
  · intro x
    change m * v x 0 ≡ 0 [MOD m]
    simp [Nat.ModEq]

/-- Primitive and singular families are disjoint, so their cardinalities add. -/
theorem modular_count_step {d m : ℕ} (hm : 1 < m) (hkm : (d + 1).Coprime m)
    (b : Fin d → ℕ) (hb : ∀ i, b i < m)
    (hseed : m ∣ 1 + ∑ i, b i ^ (d + 1)) (L : ℕ) :
    m ^ (d * (L + d)) +
        Fintype.card (ModularTuple (d + 1) (m ^ L)) * m ^ (d * (d + 1)) ≤
      Fintype.card (ModularTuple (d + 1) (m ^ (L + d + 1))) := by
  classical
  obtain ⟨f, hf, hf1⟩ := primitive_family hm hkm b hb hseed (L + d)
  obtain ⟨g, hg, hg0⟩ := singular_family (d := d) (by omega : 0 < m) L
  have hdis : ∀ x y, f x ≠ g y := by
    intro x y h
    have hres := hf1 x
    rw [h] at hres
    have h10 : 1 ≡ 0 [MOD m] := hres.symm.trans (hg0 y)
    have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp h10)
    omega
  have hcard := Fintype.card_le_of_injective (Sum.elim f g) (hf.sumElim hg hdis)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm (L + d) d] using hcard

/-- Each additional block of `d+1` digits adds another equal-sized family. -/
theorem modular_count_growth {d m : ℕ} (hm : 1 < m) (hkm : (d + 1).Coprime m)
    (b : Fin d → ℕ) (hb : ∀ i, b i < m)
    (hseed : m ∣ 1 + ∑ i, b i ^ (d + 1)) (t : ℕ) :
    (t + 1) * m ^ (d * ((d + 1) * t + d)) ≤
      Fintype.card (ModularTuple (d + 1) (m ^ ((d + 1) * (t + 1)))) := by
  induction t with
  | zero =>
      obtain ⟨f, hf, _⟩ := primitive_family hm hkm b hb hseed d
      simpa only [Nat.mul_zero, zero_add, Nat.mul_one, one_mul,
        Fintype.card_fun, Fintype.card_fin, ← pow_mul] using
        Fintype.card_le_of_injective f hf
  | succ t ih =>
      have he : d * ((d + 1) * t + d) + d * (d + 1) =
          d * ((d + 1) * (t + 1) + d) := by ring
      calc
        (t + 1 + 1) * m ^ (d * ((d + 1) * (t + 1) + d)) =
            m ^ (d * ((d + 1) * (t + 1) + d)) +
              ((t + 1) * m ^ (d * ((d + 1) * t + d))) * m ^ (d * (d + 1)) := by
          rw [mul_assoc, ← pow_add, he]
          ring
        _ ≤ m ^ (d * ((d + 1) * (t + 1) + d)) +
            Fintype.card (ModularTuple (d + 1) (m ^ ((d + 1) * (t + 1)))) *
              m ^ (d * (d + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ ih) _
        _ ≤ Fintype.card (ModularTuple (d + 1) (m ^ ((d + 1) * (t + 1 + 1)))) := by
          convert modular_count_step hm hkm b hb hseed ((d + 1) * (t + 1)) using 1
          congr 3

/-- Shift residues into `[q,2q)` and pigeonhole their power sums, which are
positive multiples of `q`. The harmless factor `2^(d+1)` avoids a special
case for the zero residue. -/
theorem large_modular_count_forces_count {d q R : ℕ} (hq : 0 < q)
    (hlarge : ((d + 1) * 2 ^ (d + 1) * q ^ d) * R <
      Fintype.card (ModularTuple (d + 1) q)) :
    ∃ n, R < representationCount (d + 1) n := by
  classical
  let a (x : ModularTuple (d + 1) q) (i : Fin (d + 1)) := (x.val i : ℕ) + q
  let S (x : ModularTuple (d + 1) q) := ∑ i, a x i ^ (d + 1)
  let B := (d + 1) * 2 ^ (d + 1) * q ^ d
  have hpos x i : 0 < a x i := by dsimp [a]; omega
  have hdiv x : q ∣ S x := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (Nat.ModEq.sum fun i _ ↦ ?_).trans x.property.modEq_zero_nat
    apply Nat.ModEq.pow
    simp [a, Nat.ModEq]
  have hlo x : q ≤ S x := by
    calc
      q ≤ a x 0 := by dsimp [a]; omega
      _ ≤ a x 0 ^ (d + 1) := Nat.le_self_pow (by omega) _
      _ ≤ S x := Finset.single_le_sum (f := fun i ↦ a x i ^ (d + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  have hhi x : S x ≤ q * B := by
    calc
      S x ≤ ∑ _i : Fin (d + 1), (2 * q) ^ (d + 1) := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.pow_le_pow_left
        dsimp [a]
        have := (x.val i).isLt
        omega
      _ = (d + 1) * (2 * q) ^ (d + 1) := by simp
      _ = q * B := by dsimp [B]; rw [mul_pow, pow_succ q]; ring
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ModularTuple (d + 1) q)),
      S x / q ∈ Finset.Icc 1 B := by
    intro x _
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa using hlo x)
    · exact Nat.div_le_of_le_mul (hhi x)
  obtain ⟨s, _hs, hsize⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    hmaps (by simpa only [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_univ] using hlarge)
  let A := {x : ModularTuple (d + 1) q // S x / q = s}
  have hA : R < Fintype.card A := by
    simpa only [A, Fintype.card_subtype] using hsize
  have hsum (x : A) : ∑ i, a x.val i ^ (d + 1) = q * s := by
    change S x.val = q * s
    rw [← Nat.mul_div_cancel' (hdiv x.val), x.property]
  have hinj : Function.Injective (fun x : A ↦ a x.val) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrFun h i
    dsimp [a] at hi
    omega
  refine ⟨q * s, hA.trans_le ?_⟩
  exact count_ge_of_injective (by omega) (fun x : A ↦ a x.val)
    (fun x i ↦ hpos x.val i) hsum hinj

/-- A non-singular modular seed suffices for unboundedness. -/
theorem unbounded_of_seed {d m : ℕ} (hm : 1 < m) (hkm : (d + 1).Coprime m)
    (b : Fin d → ℕ) (hb : ∀ i, b i < m)
    (hseed : m ∣ 1 + ∑ i, b i ^ (d + 1)) (R : ℕ) :
    ∃ n, R < representationCount (d + 1) n := by
  let t := ((d + 1) * 2 ^ (d + 1) * m ^ d) * R
  let q := m ^ ((d + 1) * (t + 1))
  have hm0 : 0 < m := by omega
  have hq : 0 < q := pow_pos hm0 _
  have he : q ^ d = m ^ d * m ^ (d * ((d + 1) * t + d)) := by
    dsimp [q]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  apply large_modular_count_forces_count hq
  calc
    ((d + 1) * 2 ^ (d + 1) * q ^ d) * R =
        t * m ^ (d * ((d + 1) * t + d)) := by
      rw [he]
      dsimp [t]
      ring
    _ < (t + 1) * m ^ (d * ((d + 1) * t + d)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) (pow_pos hm0 _)
    _ ≤ Fintype.card (ModularTuple (d + 1) q) :=
      modular_count_growth hm hkm b hb hseed t

/-- For every `k ≥ 2`, the ordered positive representation counts are unbounded.
The seed is `(1,k,0,...)` modulo `k^k+1`. -/
theorem representationCount_unbounded (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    ∃ n, R < representationCount k n := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  let m := (d + 2) ^ (d + 2) + 1
  have hm : 1 < m := by
    have : 0 < (d + 2) ^ (d + 2) := by positivity
    dsimp [m]
    omega
  have hkm : (d + 2).Coprime m := by
    dsimp [m]
    apply (Nat.coprime_add_iff_right (dvd_pow_self (d + 2) (by omega))).mpr
    simp
  let b : Fin (d + 1) → ℕ := Fin.cons (d + 2) (fun _ ↦ 0)
  have hb : ∀ i, b i < m := by
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · change d + 2 < (d + 2) ^ (d + 2) + 1
      exact Nat.lt_succ_of_le (Nat.le_self_pow (by omega) _)
    · change 0 < m
      omega
  have hseed : m ∣ 1 + ∑ i, b i ^ (d + 2) := by
    have hs : ∑ i, b i ^ (d + 2) = (d + 2) ^ (d + 2) := by
      simp [b, Fin.sum_univ_succ]
    rw [hs, add_comm 1]
  exact unbounded_of_seed hm hkm b hb hseed R

/-- Unbounded counts occur arbitrarily far out, not merely at small integers. -/
theorem representationCount_unbounded_above (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    ∃ n > R, R < representationCount k n := by
  let B := R + ∑ i ∈ Finset.range (R + 1), representationCount k i
  obtain ⟨n, hn⟩ := representationCount_unbounded k hk B
  have hR : R ≤ B := Nat.le_add_right _ _
  refine ⟨n, ?_, hR.trans_lt hn⟩
  by_contra! hnR
  have hle : representationCount k n ≤
      ∑ i ∈ Finset.range (R + 1), representationCount k i :=
    Finset.single_le_sum (f := representationCount k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  dsimp [B] at hn
  omega

/-- The weaker all-`k` conclusion: arbitrarily large integers with arbitrarily
large counts. This is **not** the positive-power spike assertion. -/
theorem all_k_unbounded :
    ∀ k : ℕ, 3 ≤ k → ∀ R : ℕ, ∃ n > R, R < representationCount k n := by
  intro k hk R
  exact representationCount_unbounded_above k (by omega) R

end Erdos322Unbounded
