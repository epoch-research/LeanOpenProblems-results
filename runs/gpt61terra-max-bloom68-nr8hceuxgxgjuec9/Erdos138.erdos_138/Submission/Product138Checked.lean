import Submission.Berlekamp138
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Checked product lemmas for two-color van der Waerden numbers

This module develops the cyclic product construction. All statements here are
proved independently of the two conjectural assertions in `Submission.Spec`.
The product construction gives exponential lower bounds; it does not settle
Erdős Problem 138.
-/

open Module Polynomial Filter
open scoped BigOperators Topology

namespace Product138Checked

/-- An output of a linear dynamical system that vanishes for the first `dim V`
    iterates vanishes forever. This is a Cayley--Hamilton observability lemma. -/
theorem linear_observation_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (L : V →ₗ[K] K) (x : V)
    (h : ∀ i : ℕ, i < finrank K V → L ((T ^ i) x) = 0) :
    ∀ j : ℕ, L ((T ^ j) x) = 0 := by
  classical
  intro j
  have hm : T ^ j ∈ Submodule.span K
      (Set.range fun i : Fin (finrank K V) => T ^ (i : ℕ)) := by
    apply PowerBasis.mem_span_pow'.mpr
    refine ⟨(Polynomial.X ^ j) %ₘ T.charpoly, ?_, T.pow_eq_aeval_mod_charpoly j⟩
    exact (Polynomial.degree_modByMonic_lt _ T.charpoly_monic).trans_le
      (by simpa [T.charpoly_natDegree] using
        (Polynomial.degree_le_natDegree : T.charpoly.degree ≤ T.charpoly.natDegree))
  have hz : ∀ y ∈ Submodule.span K
      (Set.range fun i : Fin (finrank K V) => T ^ (i : ℕ)), L (y x) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact h i i.isLt
    | zero => simp
    | add y z hy hz hY hZ => simp only [LinearMap.add_apply, map_add, hY, hZ, add_zero]
    | smul c y hy hY => simp only [LinearMap.smul_apply, map_smul, hY, smul_zero]
  exact hz _ hm

/-- A periodic word is constant on each congruence class modulo its period. -/
lemma periodic_of_modEq {G : Type*} {r x y : ℕ} {f : ℕ → G}
    (hf : Function.Periodic f r) (h : x ≡ y [MOD r]) : f x = f y := by
  calc
    f x = f (x % r) := (hf.map_mod_nat x).symm
    _ = f (y % r) := by rw [h]
    _ = f y := hf.map_mod_nat y

/-- CRT orbit isolation: if the sum of periodic words is constant on a whole
    orbit and their periods are pairwise coprime, each individual word is
    constant on the same orbit. This needs no restriction on the step. -/
theorem product_orbit_isolates
    {I G : Type*} [Fintype I] [AddCommGroup G]
    (r : I → ℕ) (w : I → ℕ → G)
    (hr : ∀ i, 0 < r i)
    (hc : Pairwise (fun i j => Nat.Coprime (r i) (r j)))
    (hp : ∀ i, Function.Periodic (w i) (r i))
    (a d : ℕ)
    (hconstant : ∀ j : ℕ, (∑ i, w i (a + j * d)) = ∑ i, w i a) :
    ∀ i j, w i (a + j * d) = w i a := by
  classical
  intro i j
  let target : I → ℕ := fun l => if l = i then j else 0
  have hpositive : ∀ l ∈ (Finset.univ : Finset I), r l ≠ 0 := by
    intro l _
    exact (hr l).ne'
  have hpairs : (↑(Finset.univ : Finset I) : Set I).Pairwise
      (Function.onFun Nat.Coprime r) := by
    intro x _ y _ hxy
    exact hc hxy
  let t := (Nat.chineseRemainderOfFinset target r Finset.univ hpositive hpairs).val
  have ht (l : I) : t ≡ target l [MOD r l] :=
    (Nat.chineseRemainderOfFinset target r Finset.univ hpositive hpairs).property
      l (Finset.mem_univ l)
  have heq (l : I) : w l (a + t * d) = w l (a + target l * d) :=
    periodic_of_modEq (hp l) (((ht l).mul_right d).add_left a)
  have hothers : (∑ l ∈ (Finset.univ : Finset I).erase i, w l (a + t * d)) =
      ∑ l ∈ (Finset.univ : Finset I).erase i, w l a := by
    apply Finset.sum_congr rfl
    intro l hl
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    simpa [target, hli] using heq l
  have hmain := hconstant t
  rw [← Finset.sum_erase_add Finset.univ (fun l => w l (a + t * d))
      (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun l => w l a) (Finset.mem_univ i),
    hothers] at hmain
  have hi : w i (a + t * d) = w i a := add_left_cancel hmain
  simpa [target] using (heq i).symm.trans hi

/-- Pairwise coprime split-orbit factors have a split product orbit, even
    though the individual colors are added and may cancel locally. -/
theorem product_orbit_splits
    {I G : Type*} [Fintype I] [AddCommGroup G]
    (r : I → ℕ) (w : I → ℕ → G)
    (hr : ∀ i, 0 < r i)
    (hc : Pairwise (fun i j => Nat.Coprime (r i) (r j)))
    (hp : ∀ i, Function.Periodic (w i) (r i))
    (hsplit : ∀ i a d, 0 < d → d < r i →
      ∃ j : ℕ, w i (a + j * d) ≠ w i a)
    (a d : ℕ) (hd : 0 < d) (hdprod : d < ∏ i, r i) :
    ∃ j : ℕ, (∑ i, w i (a + j * d)) ≠ ∑ i, w i a := by
  classical
  have hactive : ∃ i, ¬r i ∣ d := by
    by_contra hn
    push Not at hn
    have hprodint : (∏ i, (r i : ℤ)) ∣ (d : ℤ) := Fintype.prod_dvd_of_coprime
      (fun i j hij => Nat.isCoprime_iff_coprime.mpr (hc hij))
      (fun i => Int.natCast_dvd_natCast.mpr (hn i))
    have hprod : (∏ i, r i) ∣ d := by exact_mod_cast hprodint
    have hle : (∏ i, r i) ≤ d := Nat.le_of_dvd hd hprod
    omega
  obtain ⟨i, hi⟩ := hactive
  have hmodpos : 0 < d % r i := by
    have hne : d % r i ≠ 0 := by
      intro hzero
      exact hi (Nat.dvd_of_mod_eq_zero hzero)
    omega
  obtain ⟨j, hj⟩ := hsplit i a (d % r i) hmodpos (Nat.mod_lt _ (hr i))
  by_contra hn
  push Not at hn
  have hconst := product_orbit_isolates r w hr hc hp a d hn i j
  have hmod := periodic_of_modEq (hp i)
    (((Nat.mod_modEq d (r i)).mul_left j).add_left a)
  exact hj (hmod.trans hconst)

/-- Sums of affine finite-state outputs inherit a sharp common recurrence.
    The constant coordinate is shared by every factor, so the required number
    of observations is `1 + ∑ dim(V i)`, not the sum of augmented dimensions. -/
theorem affine_sum_constant_forever
    {K I : Type*} [Field K] [Fintype I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)]
    (state : ∀ i, ℕ → V i) (A : ∀ i, V i →ₗ[K] V i) (u : ∀ i, V i)
    (out : ∀ i, V i →ₗ[K] K)
    (hstep : ∀ i n, state i (n + 1) = A i (state i n) + u i)
    (a d : ℕ)
    (hshort : ∀ j : ℕ, j < 1 + ∑ i, finrank K (V i) →
      (∑ i, out i (state i (a + j * d))) = ∑ i, out i (state i a)) :
    ∀ j : ℕ, (∑ i, out i (state i (a + j * d))) = ∑ i, out i (state i a) := by
  classical
  let W := K × (∀ i, V i)
  let T : W →ₗ[K] W :=
    { toFun := fun x => (x.1, fun i => A i (x.2 i) + x.1 • u i)
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · funext i
          change A i (x.2 i + y.2 i) + (x.1 + y.1) • u i =
            (A i (x.2 i) + x.1 • u i) + (A i (y.2 i) + y.1 • u i)
          rw [map_add, add_smul]
          abel
      map_smul' := by
        intro c x
        apply Prod.ext
        · rfl
        · funext i
          change A i (c • x.2 i) + (c * x.1) • u i =
            c • (A i (x.2 i) + x.1 • u i)
          rw [map_smul, smul_add, smul_smul] }
  let b : K := ∑ i, out i (state i a)
  let O : W →ₗ[K] K :=
    { toFun := fun x => (∑ i, out i (x.2 i)) - x.1 * b
      map_add' := by
        intro x y
        change (∑ i, out i (x.2 i + y.2 i)) - (x.1 + y.1) * b =
          ((∑ i, out i (x.2 i)) - x.1 * b) + ((∑ i, out i (y.2 i)) - y.1 * b)
        simp only [map_add, Finset.sum_add_distrib, add_mul]
        abel
      map_smul' := by
        intro c x
        change (∑ i, out i (c • x.2 i)) - (c * x.1) * b =
          c * ((∑ i, out i (x.2 i)) - x.1 * b)
        simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, mul_sub, mul_assoc] }
  let x : ℕ → W := fun n => (1, fun i => state i n)
  have hT (n : ℕ) : T (x n) = x (n + 1) := by
    apply Prod.ext
    · rfl
    · funext i
      simpa [T, x] using (hstep i n).symm
  have hpow (n : ℕ) : (T ^ n) (x a) = x (a + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hT]
      congr 1
  have hstride (j : ℕ) : ((T ^ d) ^ j) (x a) = x (a + j * d) := by
    rw [← pow_mul]
    simpa [Nat.mul_comm] using hpow (d * j)
  have hrank : finrank K W = 1 + ∑ i, finrank K (V i) := by
    simp only [W, Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  have hO (n : ℕ) : O (x n) = (∑ i, out i (state i n)) - b := by
    simp [O, x]
  have hzero : ∀ j : ℕ, O (((T ^ d) ^ j) (x a)) = 0 := by
    apply linear_observation_zero (T ^ d) O (x a)
    intro j hj
    rw [hrank] at hj
    rw [hstride, hO]
    exact sub_eq_zero.mpr (hshort j hj)
  intro j
  have hj := hzero j
  rw [hstride, hO] at hj
  exact sub_eq_zero.mp hj

/-- A product of affine binary state machines is a cyclic template of length
    `1 + ∑ dim(V i)`. Each factor may have its own finite-dimensional state
    space; all factors share the one homogenizing coordinate. -/
theorem affine_product_template
    {I : Type*} [Fintype I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
    [∀ i, FiniteDimensional (ZMod 2) (V i)]
    (state : ∀ i, ℕ → V i) (A : ∀ i, V i →ₗ[ZMod 2] V i) (u : ∀ i, V i)
    (out : ∀ i, V i →ₗ[ZMod 2] ZMod 2)
    (hstep : ∀ i n, state i (n + 1) = A i (state i n) + u i)
    (r : I → ℕ) (hr : ∀ i, 0 < r i)
    (hc : Pairwise (fun i j => Nat.Coprime (r i) (r j)))
    (hp : ∀ i, Function.Periodic (fun n => out i (state i n)) (r i))
    (hsplit : ∀ i a d, 0 < d → d < r i →
      ∃ j : ℕ, out i (state i (a + j * d)) ≠ out i (state i a)) :
    ∃ χ : ℕ → Fin 2, (∀ n, χ n = ∑ i, out i (state i n)) ∧
      Function.Periodic χ (∏ i, r i) ∧
      ∀ a d, 0 < d → d < ∏ i, r i →
        ∃ j : ℕ, j < 1 + ∑ i, finrank (ZMod 2) (V i) ∧
          χ (a + j * d) ≠ χ a := by
  classical
  let χ : ℕ → Fin 2 := fun n => ∑ i, out i (state i n)
  refine ⟨χ, (fun _ => rfl), ?_, ?_⟩
  · intro n
    dsimp [χ]
    apply Finset.sum_congr rfl
    intro i hi
    have hdiv : r i ∣ ∏ j, r j := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hdiv
    have hper : Function.Periodic (fun n => out i (state i n)) (∏ j, r j) := by
      simpa [ht, Nat.mul_comm] using (hp i).nat_mul t
    exact hper n
  · intro a d hd hdprod
    by_contra hn
    push Not at hn
    have hshort : ∀ j : ℕ, j < 1 + ∑ i, finrank (ZMod 2) (V i) →
        (∑ i, out i (state i (a + j * d))) = ∑ i, out i (state i a) := by
      intro j hj
      exact hn j hj
    have hconstant := affine_sum_constant_forever V state A u out hstep a d hshort
    obtain ⟨j, hj⟩ := product_orbit_splits r (fun i n => out i (state i n))
      hr hc hp hsplit a d hd hdprod
    exact hj (hconstant j)

/-- The cyclic product template gives an ordinary interval lower bound for the
    exact `Erdos138.W` from the problem specification. -/
theorem affine_product_bound
    {I : Type*} [Fintype I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
    [∀ i, FiniteDimensional (ZMod 2) (V i)]
    (state : ∀ i, ℕ → V i) (A : ∀ i, V i →ₗ[ZMod 2] V i) (u : ∀ i, V i)
    (out : ∀ i, V i →ₗ[ZMod 2] ZMod 2)
    (hstep : ∀ i n, state i (n + 1) = A i (state i n) + u i)
    (r : I → ℕ) (hr : ∀ i, 0 < r i)
    (hc : Pairwise (fun i j => Nat.Coprime (r i) (r j)))
    (hp : ∀ i, Function.Periodic (fun n => out i (state i n)) (r i))
    (hsplit : ∀ i a d, 0 < d → d < r i →
      ∃ j : ℕ, out i (state i (a + j * d)) ≠ out i (state i a))
    (hk : 2 ≤ 1 + ∑ i, finrank (ZMod 2) (V i)) :
    ((∑ i, finrank (ZMod 2) (V i)) * ∏ i, r i) <
      Erdos138.W (1 + ∑ i, finrank (ZMod 2) (V i)) := by
  obtain ⟨χ, _, _, hχ⟩ := affine_product_template V state A u out hstep r hr hc hp hsplit
  have hb := Erdos138Investigation.template_bound (q := ∏ i, r i) hk χ hχ
  simpa using hb

/-- Distinct prime degrees yield pairwise coprime Mersenne periods. -/
theorem mersenne_prime_periods_coprime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime (2 ^ p - 1) (2 ^ q - 1) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  change Nat.gcd (2 ^ p - 1) (2 ^ q - 1) = 1
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hc.gcd_eq_one]
  norm_num

/-- The even periods `2^s` are coprime to every positive-degree Mersenne period. -/
theorem power_two_mersenne_coprime {p : ℕ} (hp : p ≠ 0) (s : ℕ) :
    Nat.Coprime (2 ^ s) (2 ^ p - 1) := by
  have hpow : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
  have hc : Nat.Coprime (2 ^ p) (2 ^ p - 1) := by
    rw [Nat.coprime_self_sub_right hpow]
    exact Nat.coprime_one_right _
  have htwo : Nat.Coprime 2 (2 ^ p - 1) :=
    Nat.Coprime.of_dvd_left (dvd_pow_self 2 hp) hc
  exact htwo.pow_left s

/-- A prime-degree binary field supplies one affine-linear factor. The field
    functional need only be nonzero; it need not be the trace functional. -/
theorem prime_field_factor (p : ℕ) (hp : p.Prime) :
    ∃ (g : (GaloisField 2 p)ˣ) (L : GaloisField 2 p →ₗ[ZMod 2] ZMod 2),
      orderOf g = 2 ^ p - 1 ∧ L ≠ 0 ∧
      Function.Periodic (fun n => L ((g : GaloisField 2 p) ^ n)) (2 ^ p - 1) ∧
      ∀ a d : ℕ, 0 < d → d < 2 ^ p - 1 →
        ∃ j : ℕ, L ((g : GaloisField 2 p) ^ (a + j * d)) ≠ L ((g : GaloisField 2 p) ^ a) := by
  classical
  let E := GaloisField 2 p
  have hfin : Module.finrank (ZMod 2) E = p := GaloisField.finrank 2 hp.ne_zero
  obtain ⟨L, hL1⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : E) ≠ 0)
  have hL : L ≠ 0 := by
    intro heq
    apply hL1
    simp [heq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have horder : orderOf g = 2 ^ p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 p hp.ne_zero]
  have hperiod : (g : E) ^ (2 ^ p - 1) = 1 := by
    have hh := pow_orderOf_eq_one g
    rw [horder] at hh
    simpa using congrArg (fun z : Eˣ => (z : E)) hh
  refine ⟨g, L, horder, hL, ?_, ?_⟩
  · intro a
    dsimp
    rw [pow_add, hperiod, mul_one]
  · intro a d hd hdq
    let α : E := (g : E) ^ a
    let β : E := (g : E) ^ d
    have hα : α ≠ 0 := pow_ne_zero _ g.ne_zero
    have hβ0 : β ≠ 0 := pow_ne_zero _ g.ne_zero
    have hgu : g ^ d ≠ 1 := pow_ne_one_of_lt_orderOf hd.ne' (by rw [horder]; exact hdq)
    have hβ1 : β ≠ 1 := by
      intro heq
      apply hgu
      apply Units.ext
      simpa [β] using heq
    have hpow : LinearIndependent (ZMod 2) (fun i : Fin p => β ^ (i : ℕ)) :=
      IndependentBerlekamp.prime_dimension_power_independent hfin hp
        (IndependentBerlekamp.not_mem_f2 hβ0 hβ1)
    obtain ⟨i, hi⟩ := IndependentBerlekamp.geometric_orbit_nonconstant hfin L hL hα hβ1 hpow
    by_contra hn
    push Not at hn
    apply hi
    have h0 := hn i.val
    have h1 := hn (i.val + 1)
    have hg0 : L ((g : E) ^ (a + i.val * d)) = L (α * β ^ i.val) := by
      dsimp [α, β]
      rw [pow_add, ← pow_mul, Nat.mul_comm]
    have hg1 : L ((g : E) ^ (a + (i.val + 1) * d)) = L (α * β ^ (i.val + 1)) := by
      dsimp [α, β]
      rw [pow_add, ← pow_mul, Nat.mul_comm]
    rw [hg0] at h0
    rw [hg1] at h1
    exact h1.trans h0.symm

/-- A finite set of prime-field factors can be combined with any one
    coprime affine factor. The theorem exposes the periodic template itself,
    including its finite avoidance length. -/
theorem prime_product_with_factor_template
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (eState : ℕ → E) (eA : E →ₗ[ZMod 2] E) (eu : E)
    (eout : E →ₗ[ZMod 2] ZMod 2)
    (estep : ∀ n, eState (n + 1) = eA (eState n) + eu)
    (R : ℕ) (hR : 0 < R)
    (eperiod : Function.Periodic (fun n => eout (eState n)) R)
    (esplit : ∀ a d, 0 < d → d < R →
      ∃ j : ℕ, eout (eState (a + j * d)) ≠ eout (eState a))
    (hcop : ∀ p ∈ P, Nat.Coprime R (2 ^ p - 1)) :
    ∃ (g : ∀ p : {p : ℕ // p ∈ P}, (GaloisField 2 p.val)ˣ)
      (L : ∀ p : {p : ℕ // p ∈ P}, GaloisField 2 p.val →ₗ[ZMod 2] ZMod 2)
      (χ : ℕ → Fin 2),
      (∀ p, orderOf (g p) = 2 ^ p.val - 1 ∧ L p ≠ 0) ∧
      (∀ n, χ n = eout (eState n) +
        ∑ p : {p : ℕ // p ∈ P}, L p ((g p : GaloisField 2 p.val) ^ n)) ∧
      Function.Periodic χ (R * ∏ p ∈ P, (2 ^ p - 1)) ∧
      ∀ a d, 0 < d → d < R * ∏ p ∈ P, (2 ^ p - 1) →
        ∃ j : ℕ, j < 1 + finrank (ZMod 2) E + ∑ p ∈ P, p ∧
          χ (a + j * d) ≠ χ a := by
  classical
  let I := {p : ℕ // p ∈ P}
  have hpi (i : I) : i.val.Prime := hprime i.val i.property
  choose g L hgorder hgL hgperiod hgsplit using
    (fun i : I => prime_field_factor i.val (hpi i))
  let V : Option I → Type := fun x => match x with
    | none => E
    | some i => GaloisField 2 i.val
  let : ∀ x, AddCommGroup (V x) := fun x => by
    cases x <;> dsimp [V] <;> infer_instance
  let : ∀ x, Module (ZMod 2) (V x) := fun x => by
    cases x <;> dsimp [V] <;> infer_instance
  let : ∀ x, FiniteDimensional (ZMod 2) (V x) := fun x => by
    cases x <;> dsimp [V] <;> infer_instance
  let state : (x : Option I) → ℕ → V x := fun x => match x with
    | none => eState
    | some i => fun n => (g i : GaloisField 2 i.val) ^ n
  let A : (x : Option I) → V x →ₗ[ZMod 2] V x := fun x => match x with
    | none => eA
    | some i => (Algebra.lmul (ZMod 2) (GaloisField 2 i.val)) (g i)
  let u : (x : Option I) → V x := fun x => match x with
    | none => eu
    | some _ => 0
  let out : (x : Option I) → V x →ₗ[ZMod 2] ZMod 2 := fun x => match x with
    | none => eout
    | some i => L i
  let r : Option I → ℕ := fun x => match x with
    | none => R
    | some i => 2 ^ i.val - 1
  have hstep : ∀ x n, state x (n + 1) = A x (state x n) + u x := by
    intro x n
    cases x with
    | none => exact estep n
    | some i =>
      change (g i : GaloisField 2 i.val) ^ (n + 1) =
        (g i : GaloisField 2 i.val) * (g i : GaloisField 2 i.val) ^ n + 0
      simp [pow_succ, mul_comm]
  have hr : ∀ x, 0 < r x := by
    intro x
    cases x with
    | none => exact hR
    | some i =>
      change 0 < 2 ^ i.val - 1
      have h := Nat.one_lt_pow (hpi i).ne_zero (by decide : 1 < 2)
      omega
  have hc : Pairwise (fun x y => Nat.Coprime (r x) (r y)) := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hxy rfl)
      | some j => exact hcop j.val j.property
    | some i =>
      cases y with
      | none => exact (hcop i.val i.property).symm
      | some j =>
        have hij : i.val ≠ j.val := by
          intro hh
          apply hxy
          exact congrArg some (Subtype.ext hh)
        exact mersenne_prime_periods_coprime (hpi i) (hpi j) hij
  have hp : ∀ x, Function.Periodic (fun n => out x (state x n)) (r x) := by
    intro x
    cases x with
    | none => exact eperiod
    | some i => exact hgperiod i
  have hsplit : ∀ x a d, 0 < d → d < r x →
      ∃ j : ℕ, out x (state x (a + j * d)) ≠ out x (state x a) := by
    intro x a d hd hdr
    cases x with
    | none => exact esplit a d hd hdr
    | some i => exact hgsplit i a d hd hdr
  have hsum : (∑ x, finrank (ZMod 2) (V x)) = finrank (ZMod 2) E + ∑ p ∈ P, p := by
    rw [Fintype.sum_option]
    change finrank (ZMod 2) E + ∑ i : I, finrank (ZMod 2) (GaloisField 2 i.val) = _
    congr 1
    rw [show (∑ i : I, finrank (ZMod 2) (GaloisField 2 i.val)) = ∑ i : I, i.val by
      apply Finset.sum_congr rfl
      intro i hi
      exact GaloisField.finrank 2 (hpi i).ne_zero]
    exact (Finset.sum_subtype P (fun _ => Iff.rfl) id).symm
  have hprod : (∏ x, r x) = R * ∏ p ∈ P, (2 ^ p - 1) := by
    rw [Fintype.prod_option]
    change R * ∏ i : I, (2 ^ i.val - 1) = _
    congr 1
    exact (Finset.prod_subtype P (fun _ => Iff.rfl) (fun p => 2 ^ p - 1)).symm
  obtain ⟨χ, hχformula, hχperiod, hχavoid⟩ :=
    affine_product_template V state A u out hstep r hr hc hp hsplit
  have hformula (n : ℕ) : χ n = eout (eState n) +
      ∑ i : I, L i ((g i : GaloisField 2 i.val) ^ n) := by
    have hh := hχformula n
    rw [Fintype.sum_option] at hh
    exact hh
  rw [hprod] at hχperiod hχavoid
  rw [hsum] at hχavoid
  refine ⟨g, L, χ, (fun i => ⟨hgorder i, hgL i⟩), hformula, hχperiod, ?_⟩
  simpa [Nat.add_assoc] using hχavoid

/-- Lower bound associated with a prime product and a coprime affine factor. -/
theorem prime_product_with_factor_bound
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (eState : ℕ → E) (eA : E →ₗ[ZMod 2] E) (eu : E)
    (eout : E →ₗ[ZMod 2] ZMod 2)
    (estep : ∀ n, eState (n + 1) = eA (eState n) + eu)
    (R : ℕ) (hR : 0 < R)
    (eperiod : Function.Periodic (fun n => eout (eState n)) R)
    (esplit : ∀ a d, 0 < d → d < R →
      ∃ j : ℕ, eout (eState (a + j * d)) ≠ eout (eState a))
    (hcop : ∀ p ∈ P, Nat.Coprime R (2 ^ p - 1)) :
    (finrank (ZMod 2) E + ∑ p ∈ P, p) * (R * ∏ p ∈ P, (2 ^ p - 1)) <
      Erdos138.W (1 + finrank (ZMod 2) E + ∑ p ∈ P, p) := by
  obtain ⟨g, L, χ, _, _, _, hχ⟩ := prime_product_with_factor_template P hprime E eState eA eu eout
    estep R hR eperiod esplit hcop
  by_cases hk : 2 ≤ 1 + finrank (ZMod 2) E + ∑ p ∈ P, p
  · have h := Erdos138Investigation.template_bound hk χ hχ
    simpa [Nat.add_assoc] using h
  · have hzero : finrank (ZMod 2) E + ∑ p ∈ P, p = 0 := by omega
    have hkone : 1 + finrank (ZMod 2) E + ∑ p ∈ P, p = 1 := by omega
    rw [hzero, hkone, Erdos138Investigation.W_one]
    simp

/-- An affine finite-dimensional binary factor and its cyclic orbit certificate. -/
structure BinaryAffineFactor where
  V : Type
  [addV : AddCommGroup V]
  [moduleV : Module (ZMod 2) V]
  [finiteV : FiniteDimensional (ZMod 2) V]
  state : ℕ → V
  stepMap : V →ₗ[ZMod 2] V
  increment : V
  output : V →ₗ[ZMod 2] ZMod 2
  step : ∀ n, state (n + 1) = stepMap (state n) + increment
  period : ℕ
  period_pos : 0 < period
  periodic : Function.Periodic (fun n => output (state n)) period
  splits : ∀ a d, 0 < d → d < period →
    ∃ j : ℕ, output (state (a + j * d)) ≠ output (state a)

/-- The number of nonconstant state coordinates of a binary affine factor. -/
noncomputable def BinaryAffineFactor.cost (f : BinaryAffineFactor) : ℕ := by
  let := f.addV
  let := f.moduleV
  exact finrank (ZMod 2) f.V

/-- Prime products can be combined with any certified coprime affine factor. -/
theorem prime_product_factor_bound (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (f : BinaryAffineFactor) (hcop : ∀ p ∈ P, Nat.Coprime f.period (2 ^ p - 1)) :
    (f.cost + ∑ p ∈ P, p) * (f.period * ∏ p ∈ P, (2 ^ p - 1)) <
      Erdos138.W (1 + f.cost + ∑ p ∈ P, p) := by
  let := f.addV
  let := f.moduleV
  let := f.finiteV
  simpa [BinaryAffineFactor.cost] using prime_product_with_factor_bound P hprime f.V
    f.state f.stepMap f.increment f.output f.step f.period f.period_pos f.periodic f.splits hcop

/-- The same combination exposes a periodic binary template, not just a bound. -/
theorem prime_product_factor_template (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (f : BinaryAffineFactor) (hcop : ∀ p ∈ P, Nat.Coprime f.period (2 ^ p - 1)) :
    ∃ χ : ℕ → Fin 2, Function.Periodic χ (f.period * ∏ p ∈ P, (2 ^ p - 1)) ∧
      ∀ a d, 0 < d → d < f.period * ∏ p ∈ P, (2 ^ p - 1) →
        ∃ j : ℕ, j < 1 + f.cost + ∑ p ∈ P, p ∧ χ (a + j * d) ≠ χ a := by
  let := f.addV
  let := f.moduleV
  let := f.finiteV
  obtain ⟨g, L, χ, _, _, hperiod, havoid⟩ :=
    prime_product_with_factor_template P hprime f.V f.state f.stepMap f.increment f.output
      f.step f.period f.period_pos f.periodic f.splits hcop
  refine ⟨χ, hperiod, ?_⟩
  simpa [BinaryAffineFactor.cost] using havoid

/-- The neutral one-period factor has zero state dimensions. -/
def evenZero : BinaryAffineFactor where
  V := Fin 0 → ZMod 2
  state := fun _ => 0
  stepMap := 0
  increment := 0
  output := 0
  step := by intro n; simp
  period := 1
  period_pos := by decide
  periodic := by intro n; rfl
  splits := by intro a d hd hdr; omega

/-- The factor `01` has period two and one state dimension. -/
def evenOne : BinaryAffineFactor where
  V := ZMod 2
  state := fun n => (n : ZMod 2)
  stepMap := LinearMap.id
  increment := 1
  output := LinearMap.id
  step := by intro n; simp
  period := 2
  period_pos := by decide
  periodic := by
    intro n
    change ((n + 2 : ℕ) : ZMod 2) = (n : ZMod 2)
    rw [Nat.cast_add]
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]
  splits := by
    intro a d hd hdr
    have hd1 : d = 1 := by omega
    subst d
    refine ⟨1, ?_⟩
    simp

@[simp] theorem evenZero_cost : evenZero.cost = 0 := by
  change finrank (ZMod 2) (Fin 0 → ZMod 2) = 0
  exact Module.finrank_fin_fun (ZMod 2)

@[simp] theorem evenOne_cost : evenOne.cost = 1 := by
  change finrank (ZMod 2) (ZMod 2) = 1
  exact Module.finrank_self (ZMod 2)

/-- State bits for the four-periodic word `0011`. -/
def evenFourState (n : ℕ) : (ZMod 2) × (ZMod 2) :=
  if n % 4 = 0 then (0, 0)
  else if n % 4 = 1 then (1, 0)
  else if n % 4 = 2 then (0, 1)
  else (1, 1)

/-- The binary carry is affine; its homogeneous linear part is `(x,y) ↦ (x,y+x)`. -/
def evenFourMap : ((ZMod 2) × (ZMod 2)) →ₗ[ZMod 2] ((ZMod 2) × (ZMod 2)) :=
  (LinearMap.fst _ _ _).prod (LinearMap.snd _ _ _ + LinearMap.fst _ _ _)

lemma evenFourState_step (n : ℕ) :
    evenFourState (n + 1) = evenFourMap (evenFourState n) + (1, 0) := by
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hc with h | h | h | h <;>
    simp [evenFourState, evenFourMap, Nat.add_mod, h] <;> decide

lemma evenFour_periodic : Function.Periodic (fun n => (evenFourState n).2) 4 := by
  intro n
  simp [evenFourState]

lemma evenFour_split_finite (a d : ℕ) (ha : a < 4) (hd : 0 < d) (hD : d < 4) :
    ∃ j : ℕ, (evenFourState (a + j * d)).2 ≠ (evenFourState a).2 := by
  interval_cases a <;> interval_cases d <;>
    first
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩

lemma evenFour_splits (a d : ℕ) (hd : 0 < d) (hD : d < 4) :
    ∃ j : ℕ, (evenFourState (a + j * d)).2 ≠ (evenFourState a).2 := by
  obtain ⟨j, hj⟩ := evenFour_split_finite (a % 4) d (Nat.mod_lt _ (by decide)) hd hD
  refine ⟨j, ?_⟩
  intro heq
  apply hj
  calc
    (evenFourState (a % 4 + j * d)).2 = (evenFourState (a + j * d)).2 :=
      periodic_of_modEq evenFour_periodic ((Nat.mod_modEq a 4).add_right (j * d))
    _ = (evenFourState a).2 := heq
    _ = (evenFourState (a % 4)).2 := (evenFour_periodic.map_mod_nat a).symm

/-- The factor `0011` has period four and two nonconstant state dimensions. -/
def evenTwo : BinaryAffineFactor where
  V := (ZMod 2) × (ZMod 2)
  state := evenFourState
  stepMap := evenFourMap
  increment := (1, 0)
  output := LinearMap.snd _ _ _
  step := evenFourState_step
  period := 4
  period_pos := by decide
  periodic := evenFour_periodic
  splits := evenFour_splits

@[simp] theorem evenTwo_cost : evenTwo.cost = 2 := by
  change finrank (ZMod 2) ((ZMod 2) × (ZMod 2)) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- Uniform choice of the even factor, for `s = 0, 1, 2`. -/
def evenFactor : ℕ → BinaryAffineFactor
  | 0 => evenZero
  | 1 => evenOne
  | _ + 2 => evenTwo

theorem evenFactor_cost (s : ℕ) (hs : s ≤ 2) : (evenFactor s).cost = s := by
  interval_cases s <;> simp [evenFactor]

theorem evenFactor_period (s : ℕ) (hs : s ≤ 2) : (evenFactor s).period = 2 ^ s := by
  interval_cases s <;> rfl

/-- The even-factor words are the zero word, `01`, and `0011`. -/
def evenWord : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | 1, n => (n : ZMod 2)
  | _ + 2, n => if n % 4 < 2 then 0 else 1

lemma evenFactor_output (s : ℕ) (hs : s ≤ 2) (n : ℕ) :
    (evenFactor s).output ((evenFactor s).state n) = evenWord s n := by
  interval_cases s
  · rfl
  · rfl
  · have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
    have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hc with h | h | h | h <;>
      simp [evenFactor, evenTwo, evenWord, evenFourState, h] <;> rfl

/-- The cyclic coloring is explicitly the XOR of the stated even word and
    one nonzero linear-functional word on each binary prime-degree field.
    Each chosen field unit has the full multiplicative order `2^p-1`. -/
theorem prime_product_field_formula (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    ∃ (g : ∀ p : {p : ℕ // p ∈ P}, (GaloisField 2 p.val)ˣ)
      (L : ∀ p : {p : ℕ // p ∈ P}, GaloisField 2 p.val →ₗ[ZMod 2] ZMod 2)
      (χ : ℕ → Fin 2),
      (∀ p, orderOf (g p) = 2 ^ p.val - 1 ∧ L p ≠ 0) ∧
      (∀ n, χ n = evenWord s n +
        ∑ p : {p : ℕ // p ∈ P}, L p ((g p : GaloisField 2 p.val) ^ n)) ∧
      Function.Periodic χ (2 ^ s * ∏ p ∈ P, (2 ^ p - 1)) ∧
      ∀ a d, 0 < d → d < 2 ^ s * ∏ p ∈ P, (2 ^ p - 1) →
        ∃ j : ℕ, j < 1 + s + ∑ p ∈ P, p ∧ χ (a + j * d) ≠ χ a := by
  let f := evenFactor s
  let := f.addV
  let := f.moduleV
  let := f.finiteV
  have hc : ∀ p ∈ P, Nat.Coprime f.period (2 ^ p - 1) := by
    intro p hp
    change Nat.Coprime (evenFactor s).period (2 ^ p - 1)
    rw [evenFactor_period s hs]
    exact power_two_mersenne_coprime (hprime p hp).ne_zero s
  obtain ⟨g, L, χ, hg, hformula, hperiod, havoid⟩ :=
    prime_product_with_factor_template P hprime f.V f.state f.stepMap f.increment f.output
      f.step f.period f.period_pos f.periodic f.splits hc
  have hdim : finrank (ZMod 2) f.V = s := by
    change f.cost = s
    exact evenFactor_cost s hs
  have hper : f.period = 2 ^ s := evenFactor_period s hs
  rw [hper] at hperiod havoid
  rw [hdim] at havoid
  refine ⟨g, L, χ, hg, ?_, hperiod, havoid⟩
  intro n
  rw [hformula n, evenFactor_output s hs n]

/-- Prime-product cyclic template. Its binary word has period `2^s ∏ (2^p-1)`
    and splits every nonzero cyclic step in fewer than `1+s+∑p` observations. -/
theorem prime_product_template (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    ∃ χ : ℕ → Fin 2,
      Function.Periodic χ (2 ^ s * ∏ p ∈ P, (2 ^ p - 1)) ∧
      ∀ a d, 0 < d → d < 2 ^ s * ∏ p ∈ P, (2 ^ p - 1) →
        ∃ j : ℕ, j < 1 + s + ∑ p ∈ P, p ∧ χ (a + j * d) ≠ χ a := by
  have hc : ∀ p ∈ P, Nat.Coprime (evenFactor s).period (2 ^ p - 1) := by
    intro p hp
    rw [evenFactor_period s hs]
    exact power_two_mersenne_coprime (hprime p hp).ne_zero s
  have h := prime_product_factor_template P hprime (evenFactor s) hc
  simpa only [evenFactor_cost s hs, evenFactor_period s hs] using h

/-- Prime-product lower bound for the ordinary classical two-color number.
    This holds also for `P = ∅` and `s = 0`. -/
theorem prime_product_bound (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    (s + ∑ p ∈ P, p) * (2 ^ s * ∏ p ∈ P, (2 ^ p - 1)) <
      Erdos138.W (1 + s + ∑ p ∈ P, p) := by
  have hc : ∀ p ∈ P, Nat.Coprime (evenFactor s).period (2 ^ p - 1) := by
    intro p hp
    rw [evenFactor_period s hs]
    exact power_two_mersenne_coprime (hprime p hp).ne_zero s
  have h := prime_product_factor_bound P hprime (evenFactor s) hc
  simpa only [evenFactor_cost s hs, evenFactor_period s hs] using h

/-- The repeated cyclic template itself colors the entire interval without
    a monochromatic progression. Steps divisible by the period cannot fit. -/
theorem template_interval_avoids {q k : ℕ} (hk : 2 ≤ k) (χ : ℕ → Fin 2)
    (havoid : ∀ a d : ℕ, 0 < d → d < q →
      ∃ j : ℕ, j < k ∧ χ (a + j * d) ≠ χ a) :
    ¬ ContainsMonoAPofLength (fun x : Finset.Icc 1 ((k - 1) * q) => χ x.val) k := by
  intro h
  obtain ⟨c, ap, ⟨a, d, hcard, heq⟩, hc⟩ := h
  have hdpos : 0 < d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    have hsub : ((fun x => x.1) '' ap) ⊆ ({a} : Set ℕ) := by
      rw [heq]
      rintro x ⟨i, hi, rfl⟩
      simp [hd0]
    have hle := Set.encard_le_encard hsub
    have hcard' : ((fun x => x.1) '' ap).encard = (k : ℕ∞) := hcard
    rw [hcard'] at hle
    have hk1 : k ≤ 1 := by
      have : (k : ℕ∞) ≤ (1 : ℕ∞) := by simpa using hle
      exact_mod_cast this
    omega
  have hterm (i : ℕ) (hi : i < k) : a + i * d ∈ ((fun x => x.1) '' ap) := by
    rw [heq]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
  obtain ⟨x0, hx0, hval0⟩ := hterm 0 (by omega)
  have hval0' : x0.val = a := by simpa using hval0
  have ha : 1 ≤ a := hval0' ▸ (Finset.mem_Icc.mp x0.property).1
  obtain ⟨x1, hx1, hval1⟩ := hterm (k - 1) (by omega)
  have hN : a + (k - 1) * d ≤ (k - 1) * q :=
    hval1 ▸ (Finset.mem_Icc.mp x1.property).2
  have hdq : d < q := by
    by_contra hnot
    have hm : (k - 1) * q ≤ (k - 1) * d :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_gt hnot)
    omega
  obtain ⟨i, hi, hneq⟩ := havoid a d hdpos hdq
  obtain ⟨xi, hxi, hvali⟩ := hterm i hi
  have hci := hc xi hxi
  have hc0 := hc x0 hx0
  change χ xi.val = c at hci
  change χ x0.val = c at hc0
  apply hneq
  calc
    χ (a + i * d) = χ xi.val := congrArg χ hvali.symm
    _ = c := hci
    _ = χ x0.val := hc0.symm
    _ = χ a := congrArg χ hval0'

/-- The explicit field XOR word itself is AP-free on the full interval. -/
theorem prime_product_field_coloring (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    ∃ (g : ∀ p : {p : ℕ // p ∈ P}, (GaloisField 2 p.val)ˣ)
      (L : ∀ p : {p : ℕ // p ∈ P}, GaloisField 2 p.val →ₗ[ZMod 2] ZMod 2)
      (χ : ℕ → Fin 2),
      (∀ p, orderOf (g p) = 2 ^ p.val - 1 ∧ L p ≠ 0) ∧
      (∀ n, χ n = evenWord s n +
        ∑ p : {p : ℕ // p ∈ P}, L p ((g p : GaloisField 2 p.val) ^ n)) ∧
      Function.Periodic χ (2 ^ s * ∏ p ∈ P, (2 ^ p - 1)) ∧
      ¬ ContainsMonoAPofLength
        (fun x : Finset.Icc 1 ((s + ∑ p ∈ P, p) * (2 ^ s * ∏ p ∈ P, (2 ^ p - 1))) =>
          χ x.val) (1 + s + ∑ p ∈ P, p) := by
  obtain ⟨g, L, χ, hg, hformula, hperiod, havoid⟩ :=
    prime_product_field_formula P hprime s hs
  refine ⟨g, L, χ, hg, hformula, hperiod, ?_⟩
  by_cases hk : 2 ≤ 1 + s + ∑ p ∈ P, p
  · have h := template_interval_avoids hk χ havoid
    have hminus : (1 + s + ∑ p ∈ P, p) - 1 = s + ∑ p ∈ P, p := by omega
    rw [hminus] at h
    exact h
  · have hzero : s + ∑ p ∈ P, p = 0 := by omega
    intro h
    have hh := Erdos138Investigation.mono_length_le (fun x => χ x.val) h
    rw [hzero] at hh
    simp only [zero_mul] at hh
    omega

/-- The same periodic prime-product word, restricted to the interval, is
    AP-free in the exact `ContainsMonoAPofLength` sense of the specification. -/
theorem prime_product_explicit_coloring (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    ∃ χ : ℕ → Fin 2,
      Function.Periodic χ (2 ^ s * ∏ p ∈ P, (2 ^ p - 1)) ∧
      ¬ ContainsMonoAPofLength
        (fun x : Finset.Icc 1 ((s + ∑ p ∈ P, p) * (2 ^ s * ∏ p ∈ P, (2 ^ p - 1))) =>
          χ x.val) (1 + s + ∑ p ∈ P, p) := by
  obtain ⟨g, L, χ, _, _, hperiod, havoid⟩ :=
    prime_product_field_coloring P hprime s hs
  exact ⟨χ, hperiod, havoid⟩

/-- In the exact specification there exists an ordinary AP-free coloring of
    the full prime-product length. -/
theorem prime_product_coloring (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    ∃ C : Finset.Icc 1 ((s + ∑ p ∈ P, p) * (2 ^ s * ∏ p ∈ P, (2 ^ p - 1))) → Fin 2,
      ¬ ContainsMonoAPofLength C (1 + s + ∑ p ∈ P, p) := by
  obtain ⟨χ, _, hχ⟩ := prime_product_explicit_coloring P hprime s hs
  exact ⟨fun x => χ x.val, hχ⟩

/-- Exact prime-product construction in the problem's notation. With
    `k = 1+s+∑p` and `M = 2^s∏(2^p-1)`, the displayed periodic coloring is
    `k`-AP-free on `[1,(k-1)M]`, and that length is strictly below `W k`. -/
theorem prime_product_construction (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (s : ℕ) (hs : s ≤ 2) :
    let k := 1 + s + ∑ p ∈ P, p
    let M := 2 ^ s * ∏ p ∈ P, (2 ^ p - 1)
    (k - 1) * M < Erdos138.W k ∧
      ∃ χ : ℕ → Fin 2, Function.Periodic χ M ∧
        ¬ ContainsMonoAPofLength (fun x : Finset.Icc 1 ((k - 1) * M) => χ x.val) k := by
  dsimp
  have hminus : (1 + s + ∑ p ∈ P, p) - 1 = s + ∑ p ∈ P, p := by omega
  rw [hminus]
  exact ⟨prime_product_bound P hprime s hs, prime_product_explicit_coloring P hprime s hs⟩

/-- A sample of three distinct prime degrees from the product construction. -/
def primeTriple : Finset ℕ := {3, 5, 7}

lemma primeTriple_prime : ∀ p ∈ primeTriple, p.Prime := by
  intro p hp
  simp only [primeTriple, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- The concrete period is `7 * 31 * 127 = 27559`, repeated 15 times. -/
theorem W_sixteen_gt_413385 : 413385 < Erdos138.W 16 := by
  have h := prime_product_bound primeTriple primeTriple_prime 0 (by decide)
  norm_num [primeTriple] at h ⊢
  exact h

/-- The same three prime factors, with the period-two affine word. -/
theorem W_seventeen_gt_881888 : 881888 < Erdos138.W 17 := by
  have h := prime_product_bound primeTriple primeTriple_prime 1 (by decide)
  norm_num [primeTriple] at h ⊢
  exact h

/-- The same three prime factors, with the period-four affine word. -/
theorem W_eighteen_gt_1874012 : 1874012 < Erdos138.W 18 := by
  have h := prime_product_bound primeTriple primeTriple_prime 2 (by decide)
  norm_num [primeTriple] at h ⊢
  exact h

/-- The actual interval coloring of length 413385, not merely the numerical bound. -/
theorem coloring_sixteen_413385 :
    ∃ C : Finset.Icc 1 413385 → Fin 2, ¬ ContainsMonoAPofLength C 16 := by
  have h := prime_product_coloring primeTriple primeTriple_prime 0 (by decide)
  norm_num [primeTriple] at h ⊢
  exact h

/-- A prime-sum representation with all prime summands between `lo` and `cap`.
    The Finset guarantees that no prime is repeated. -/
def BoundedPrimeSum (lo cap n : ℕ) : Prop :=
  ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ lo ≤ p ∧ p ≤ cap) ∧ n = s + ∑ p ∈ P, p

lemma boundedPrimeSum_mono {lo p q n : ℕ} (hpq : p ≤ q)
    (h : BoundedPrimeSum lo p n) : BoundedPrimeSum lo q n := by
  obtain ⟨s, hs, P, hP, hn⟩ := h
  refine ⟨s, hs, P, ?_, hn⟩
  intro r hr
  obtain ⟨hprime, hlo, hcap⟩ := hP r hr
  exact ⟨hprime, hlo, hcap.trans hpq⟩

/-- Bertrand extension of a covering interval. Given a seed window at least
    twice as long as its largest allowed prime, the window can be extended
    indefinitely while keeping distinct prime summands. -/
theorem prime_sum_window_extend (lo a b cap : ℕ)
    (hcap : cap ≠ 0) (hlo : lo ≤ cap) (hab : a ≤ b)
    (hlen : a + 2 * cap ≤ b + 1) (hwindow : ∀ n, a ≤ n → n ≤ b → BoundedPrimeSum lo cap n) :
    ∀ n, a ≤ n → ∃ newCap, BoundedPrimeSum lo newCap n := by
  have extend : ∀ t : ℕ, ∀ n b cap : ℕ, n - b = t → a ≤ b → cap ≠ 0 →
      lo ≤ cap → a + 2 * cap ≤ b + 1 →
      (∀ m, a ≤ m → m ≤ b → BoundedPrimeSum lo cap m) → a ≤ n →
      ∃ newCap, BoundedPrimeSum lo newCap n := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro n b cap hdiff hab hcap hlo hlen hwindow han
      by_cases hnb : n ≤ b
      · exact ⟨cap, hwindow n han hnb⟩
      · obtain ⟨q, hq, hcapq, hqbound⟩ := Nat.exists_prime_lt_and_le_two_mul cap hcap
        have hqpos : 0 < q := hq.pos
        have hloq : lo ≤ q := hlo.trans (Nat.le_of_lt hcapq)
        have hnewwindow : ∀ m, a ≤ m → m ≤ b + q → BoundedPrimeSum lo q m := by
          intro m ham hmb
          by_cases hmbold : m ≤ b
          · exact boundedPrimeSum_mono (Nat.le_of_lt hcapq) (hwindow m ham hmbold)
          · have hamq : a ≤ m - q := by omega
            have hmqb : m - q ≤ b := by omega
            obtain ⟨s, hs, P, hP, hm⟩ := hwindow (m - q) hamq hmqb
            have hnot : q ∉ P := by
              intro hmem
              have hh := (hP q hmem).2.2
              omega
            refine ⟨s, hs, insert q P, ?_, ?_⟩
            · intro p hp
              rcases Finset.mem_insert.mp hp with hpq | hp
              · subst p
                exact ⟨hq, hloq, le_rfl⟩
              · obtain ⟨hpprime, hlo, hpbound⟩ := hP p hp
                exact ⟨hpprime, hlo, hpbound.trans (Nat.le_of_lt hcapq)⟩
            · rw [Finset.sum_insert hnot]
              omega
        have hlt : n - (b + q) < t := by omega
        apply ih (n - (b + q)) hlt n (b + q) q rfl
        · omega
        · exact hq.ne_zero
        · exact hloq
        · omega
        · exact hnewwindow
        · exact han
  intro n hn
  exact extend (n - b) n b cap rfl hab hcap hlo hlen hwindow hn

/-- The four subsets of the seed primes `{2,3}`. -/
def primeSeed23 (i : Fin 4) : Finset ℕ :=
  match i.val with
  | 0 => ∅
  | 1 => {2}
  | 2 => {3}
  | _ => {2, 3}

lemma primeSeed23_valid (i : Fin 4) :
    ∀ p ∈ primeSeed23 i, p.Prime ∧ 2 ≤ p ∧ p ≤ 3 := by
  intro p hp
  fin_cases i
  · simp [primeSeed23] at hp
  · have hp2 : p = 2 := by simpa [primeSeed23] using hp
    subst p
    norm_num
  · have hp3 : p = 3 := by simpa [primeSeed23] using hp
    subst p
    norm_num
  · have hp23 : p = 2 ∨ p = 3 := by simpa [primeSeed23] using hp
    rcases hp23 with rfl | rfl <;> norm_num

/-- Finite seed certificate: every number 0..7 is a subset sum of 2,3
    plus one of the three even-factor costs 0,1,2. -/
lemma primeSeed23_certificate : ∀ n : Fin 8, ∃ s : Fin 3, ∃ i : Fin 4,
    n.val = s.val + ∑ p ∈ primeSeed23 i, p := by
  decide

lemma primeSeed23_window (n : ℕ) (hn : n ≤ 7) : BoundedPrimeSum 2 3 n := by
  obtain ⟨s, i, hi⟩ := primeSeed23_certificate ⟨n, by omega⟩
  exact ⟨s.val, by omega, primeSeed23 i, primeSeed23_valid i, hi⟩

/-- Every natural number is a sum of distinct primes and an offset in `{0,1,2}`.
    This follows from the small checked seed and Bertrand's postulate. -/
theorem all_nat_prime_sum (n : ℕ) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ n = s + ∑ p ∈ P, p := by
  obtain ⟨cap, hrep⟩ := prime_sum_window_extend 2 0 7 3 (by decide) (by decide)
    (by decide) (by decide) (fun m _ hm => primeSeed23_window m hm) n (by omega)
  obtain ⟨s, hs, P, hP, hn⟩ := hrep
  exact ⟨s, hs, P, fun p hp => (hP p hp).1, hn⟩

/-- Elementary finite union bound for products: no independence hypothesis
    is needed beyond nonnegativity of the factors. -/
theorem prod_one_sub_ge_one_sub_sum {I : Type*} (S : Finset I) (f : I → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) :
    1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 - f i) := by
  classical
  revert h0 h1
  induction S using Finset.induction_on with
  | empty =>
    intro h0 h1
    simp
  | @insert a S ha ih =>
    intro h0 h1
    have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a S)
    have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a S)
    have hs0 : ∀ i ∈ S, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ S, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg hs0
    have hmul := mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr hfa1)
    have hcross : 0 ≤ f a * ∑ i ∈ S, f i := mul_nonneg hfa0 hsum
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

/-- A finite set of distinct integers at least `lo` takes at most the geometric
    tail `2(1/2)^lo` from the product. -/
theorem reciprocal_pow_sum_le (P : Finset ℕ) (lo : ℕ)
    (hlo : ∀ p ∈ P, lo ≤ p) :
    ∑ p ∈ P, (1 / 2 : ℝ) ^ p ≤ 2 * (1 / 2 : ℝ) ^ lo := by
  let n := P.sup id + 1
  have hsub : P ⊆ Finset.Ico lo n := by
    intro p hp
    apply Finset.mem_Ico.mpr
    refine ⟨hlo p hp, ?_⟩
    have h := Finset.le_sup (f := id) hp
    change p ≤ P.sup id at h
    dsimp [n]
    omega
  calc
    (∑ p ∈ P, (1 / 2 : ℝ) ^ p) ≤ ∑ p ∈ Finset.Ico lo n, (1 / 2 : ℝ) ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i hi his; positivity)
    _ ≤ (1 / 2 : ℝ) ^ lo / (1 - 1 / 2) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 2 * (1 / 2 : ℝ) ^ lo := by norm_num; ring

/-- Quantitative lower estimate for any distinct Mersenne factors of degree at
    least `lo`; the statement is independent of primality. -/
theorem mersenne_product_lower_real (P : Finset ℕ) (lo : ℕ)
    (hlo : ∀ p ∈ P, lo ≤ p) :
    (2 : ℝ) ^ (∑ p ∈ P, p) * (1 - 2 * (1 / 2 : ℝ) ^ lo) ≤
      ∏ p ∈ P, (((2 : ℕ) ^ p - 1 : ℕ) : ℝ) := by
  have h0 : ∀ p ∈ P, 0 ≤ (1 / 2 : ℝ) ^ p := by
    intro p hp
    positivity
  have h1 : ∀ p ∈ P, (1 / 2 : ℝ) ^ p ≤ 1 := by
    intro p hp
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hprod := prod_one_sub_ge_one_sub_sum P (fun p => (1 / 2 : ℝ) ^ p) h0 h1
  have hsum := reciprocal_pow_sum_le P lo hlo
  have hratio : 1 - 2 * (1 / 2 : ℝ) ^ lo ≤ ∏ p ∈ P, (1 - (1 / 2 : ℝ) ^ p) := by
    linarith
  have hfactor (p : ℕ) : (((2 : ℕ) ^ p - 1 : ℕ) : ℝ) =
      (2 : ℝ) ^ p * (1 - (1 / 2 : ℝ) ^ p) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_pow, one_pow]
    have hne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp
  have hident : (∏ p ∈ P, (((2 : ℕ) ^ p - 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (∑ p ∈ P, p) * ∏ p ∈ P, (1 - (1 / 2 : ℝ) ^ p) := by
    calc
      _ = ∏ p ∈ P, ((2 : ℝ) ^ p * (1 - (1 / 2 : ℝ) ^ p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact hfactor p
      _ = (∏ p ∈ P, (2 : ℝ) ^ p) * ∏ p ∈ P, (1 - (1 / 2 : ℝ) ^ p) :=
        Finset.prod_mul_distrib
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  rw [hident]
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- For any distinct degrees at least 2, the Mersenne product retains at
    least half of the corresponding power of two. -/
theorem mersenne_product_half (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (2 : ℕ) ^ (∑ p ∈ P, p) ≤ 2 * ∏ p ∈ P, ((2 : ℕ) ^ p - 1) := by
  have h := mersenne_product_lower_real P 2 hP
  have hh : (2 : ℝ) ^ (∑ p ∈ P, p) ≤
      2 * ∏ p ∈ P, (((2 : ℕ) ^ p - 1 : ℕ) : ℝ) := by
    have hconstant : (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    rw [hconstant] at h
    linarith
  have hn : (((2 : ℕ) ^ (∑ p ∈ P, p) : ℕ) : ℝ) ≤
      ((2 * ∏ p ∈ P, ((2 : ℕ) ^ p - 1) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_prod] using hh
  exact_mod_cast hn

/-- An explicit ordinary exponential lower bound at every length at least two.
    The preceding prime-sum theorem removes the prime-length restriction. -/
theorem all_length_prime_product_bound {k : ℕ} (hk : 2 ≤ k) :
    (k - 1) * 2 ^ (k - 2) < Erdos138.W k := by
  let n := k - 1
  obtain ⟨s, hs, P, hp, hsum⟩ := all_nat_prime_sum n
  let M := 2 ^ s * ∏ p ∈ P, ((2 : ℕ) ^ p - 1)
  have hW : n * M < Erdos138.W k := by
    have h := prime_product_bound P hp s hs
    change (s + ∑ p ∈ P, p) * M < Erdos138.W (1 + s + ∑ p ∈ P, p) at h
    have hkval : 1 + n = k := by dsimp [n]; omega
    have htarget : 1 + s + ∑ p ∈ P, p = k := by omega
    rw [← hsum, htarget] at h
    exact h
  have hmers := mersenne_product_half P (fun p hp' => (hp p hp').two_le)
  have hper : (2 : ℕ) ^ n ≤ 2 * M := by
    calc
      (2 : ℕ) ^ n = 2 ^ s * 2 ^ (∑ p ∈ P, p) := by rw [hsum, pow_add]
      _ ≤ 2 ^ s * (2 * ∏ p ∈ P, ((2 : ℕ) ^ p - 1)) :=
        Nat.mul_le_mul_left (2 ^ s) hmers
      _ = 2 * M := by dsimp [M]; ac_rfl
  have hdouble : n * (2 : ℕ) ^ n < 2 * Erdos138.W k := by
    have hm := Nat.mul_le_mul_left n hper
    have hw := Nat.mul_lt_mul_of_pos_left hW (by decide : 0 < 2)
    nlinarith
  have hn : n = (k - 2) + 1 := by dsimp [n]; omega
  have hpow : (2 : ℕ) ^ n = 2 * 2 ^ (k - 2) := by rw [hn, pow_succ]; ac_rfl
  rw [hpow] at hdouble
  have hresult : n * (2 : ℕ) ^ (k - 2) < Erdos138.W k := by nlinarith [hdouble]
  simpa [n] using hresult

/-- The proved lower bounds imply that every real number below 2 is an
    eventual lower bound for the `k`th root of the ordinary `W k`. This is
    exponential growth and does not prove the conjectured divergence. -/
theorem root_eventually_above_two {b : ℝ} (hb : b < 2) :
    ∀ᶠ k : ℕ in atTop, b < (Erdos138.W k : ℝ) ^ (1 / (k : ℝ)) := by
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun k : ℕ => (1 : ℝ) - 2 * (k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hpowt : Tendsto (fun k : ℕ => (2 : ℝ) ^ (1 - 2 * (k : ℝ)⁻¹))
      atTop (𝓝 2) := by
    have hc := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := 1) (by norm_num)).tendsto
    simpa [Function.comp_def] using hc.comp hexp
  filter_upwards [hpowt.eventually_const_lt hb, eventually_ge_atTop (2 : ℕ)] with k hk hk2
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdiv : (1 : ℝ) - 2 * (k : ℝ)⁻¹ = ((k - 2 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub hk2]
    push_cast
    field_simp
  have hW : ((2 : ℝ) ^ (k - 2)) ≤ (Erdos138.W k : ℝ) := by
    have hn : 1 ≤ k - 1 := by omega
    have hmul : (2 : ℕ) ^ (k - 2) ≤ (k - 1) * 2 ^ (k - 2) := by
      simpa using Nat.mul_le_mul_right (2 ^ (k - 2)) hn
    exact_mod_cast (hmul.trans (Nat.le_of_lt (all_length_prime_product_bound hk2)))
  calc
    b < (2 : ℝ) ^ (1 - 2 * (k : ℝ)⁻¹) := hk
    _ = (2 : ℝ) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) := by rw [hdiv]
    _ = ((2 : ℝ) ^ (k - 2)) ^ (1 / (k : ℝ)) := by
      rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (Erdos138.W k : ℝ) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hW (by positivity)

/-- A higher-cutoff seed of eight prime degrees. -/
def primeSeed31 : Finset ℕ := {31, 37, 41, 43, 47, 53, 59, 61}

def primeSeed31Representations : Finset ℕ :=
  (primeSeed31.powerset.product (Finset.range 3)).image
    (fun x => x.2 + ∑ p ∈ x.1, p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel-evaluated finite subset-sum certificate for `[125,249]`. -/
lemma primeSeed31_certificate : Finset.Icc 125 249 ⊆ primeSeed31Representations := by
  decide

lemma primeSeed31_valid : ∀ p ∈ primeSeed31, p.Prime ∧ 31 ≤ p ∧ p ≤ 61 := by
  intro p hp
  simp only [primeSeed31, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma primeSeed31_window (n : ℕ) (hn : 125 ≤ n) (hm : n ≤ 249) :
    BoundedPrimeSum 31 61 n := by
  have hrep : n ∈ primeSeed31Representations :=
    primeSeed31_certificate (Finset.mem_Icc.mpr ⟨hn, hm⟩)
  obtain ⟨⟨P, s⟩, hmem, heq⟩ := Finset.mem_image.mp hrep
  obtain ⟨hP, hs⟩ := Finset.mem_product.mp hmem
  have hsub : P ⊆ primeSeed31 := Finset.mem_powerset.mp hP
  have hslt : s < 3 := Finset.mem_range.mp hs
  refine ⟨s, by omega, P, ?_, ?_⟩
  · intro p hp
    exact primeSeed31_valid p (hsub hp)
  · exact heq.symm

/-- Every `n ≥ 125` is a sum of distinct primes at least 31 and an offset
    of 0, 1, or 2. The finite seed is extended using Bertrand's postulate. -/
theorem large_prime_sum (n : ℕ) (hn : 125 ≤ n) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 31 ≤ p) ∧ n = s + ∑ p ∈ P, p := by
  obtain ⟨cap, hrep⟩ := prime_sum_window_extend 31 125 249 61
    (by decide) (by decide) (by decide) (by decide) primeSeed31_window n hn
  obtain ⟨s, hs, P, hP, heq⟩ := hrep
  exact ⟨s, hs, P, fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩, heq⟩

/-- Quantitative real form of the prime-product bound, valid for any lower
    cutoff on the degrees. -/
theorem prime_product_near_power (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (lo : ℕ) (hlo : ∀ p ∈ P, lo ≤ p) (s : ℕ) (hs : s ≤ 2) :
    (1 - 2 * (1 / 2 : ℝ) ^ lo) * ((s + ∑ p ∈ P, p : ℕ) : ℝ) *
      (2 : ℝ) ^ (s + ∑ p ∈ P, p) < (Erdos138.W (1 + s + ∑ p ∈ P, p) : ℝ) := by
  let n := s + ∑ p ∈ P, p
  let M := 2 ^ s * ∏ p ∈ P, ((2 : ℕ) ^ p - 1)
  let c : ℝ := 1 - 2 * (1 / 2 : ℝ) ^ lo
  have hnat : n * M < Erdos138.W (1 + n) := by
    dsimp [n, M]
    simpa [Nat.add_assoc] using prime_product_bound P hprime s hs
  have hprod : (2 : ℝ) ^ (∑ p ∈ P, p) * c ≤
      ((∏ p ∈ P, ((2 : ℕ) ^ p - 1) : ℕ) : ℝ) := by
    dsimp [c]
    simpa only [Nat.cast_prod] using mersenne_product_lower_real P lo hlo
  have hlower : c * (n : ℝ) * (2 : ℝ) ^ n ≤ ((n * M : ℕ) : ℝ) := by
    calc
      c * (n : ℝ) * (2 : ℝ) ^ n =
          (n : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ (∑ p ∈ P, p) * c)) := by
        dsimp [n]
        rw [pow_add]
        ring
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ s *
          ((∏ p ∈ P, ((2 : ℕ) ^ p - 1) : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((n * M : ℕ) : ℝ) := by
        dsimp [M]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hreal : ((n * M : ℕ) : ℝ) < (Erdos138.W (1 + n) : ℝ) := by
    exact_mod_cast hnat
  have h := hlower.trans_lt hreal
  simpa [n, c, Nat.add_assoc] using h

/-- For every `k ≥ 126`, a checked prime product gives the near-optimal-for-
    this-method bound `W(k) > (1 - 2^(-30)) (k-1) 2^(k-1)`. -/
theorem all_large_near_power_bound {k : ℕ} (hk : 126 ≤ k) :
    (1 - (1 / 2 : ℝ) ^ 30) * ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) <
      (Erdos138.W k : ℝ) := by
  have hn : 125 ≤ k - 1 := by omega
  obtain ⟨s, hs, P, hP, hsum⟩ := large_prime_sum (k - 1) hn
  have h := prime_product_near_power P (fun p hp => (hP p hp).1) 31
    (fun p hp => (hP p hp).2) s hs
  have hcoef : (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ 31 = 1 - (1 / 2 : ℝ) ^ 30 := by norm_num
  rw [hcoef] at h
  have hlen : 1 + s + ∑ p ∈ P, p = k := by omega
  rw [hlen, ← hsum] at h
  exact h

/-- The higher-cutoff seed from the explicit section-2 construction. -/
def primeSeed127 : Finset ℕ := {127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181}

/-- A bit position for each of the twelve distinct seed primes. -/
def primeSeed127Index : ℕ → ℕ
  | 127 => 0
  | 131 => 1
  | 137 => 2
  | 139 => 3
  | 149 => 4
  | 151 => 5
  | 157 => 6
  | 163 => 7
  | 167 => 8
  | 173 => 9
  | 179 => 10
  | 181 => 11
  | _ => 0

/-- Interpret the low twelve bits as a subset of the twelve seed primes. -/
def primeSeed127Selected (word : ℕ) : Finset ℕ :=
  primeSeed127.filter (fun p => word.testBit (primeSeed127Index p))

/-
The following natural is a compact, finite table of 467 proposed witnesses.
In 14-bit word number `i`, the low 12 bits select prime summands and the
upper two bits specify the offset. The theorem immediately below checks every
row against the actual Finset sums; the table itself is not trusted.
-/
def primeSeed127Packed : ℕ := 0x2fc87f20fc805fcf7083fd0ff03fcef07e60f987e50f9477c0df07d60f587ba0ee86fc0bf05fc07f077a0de87760dd87750dd46fa0be85fa07e85f607d85f507d46ee0bb85ee07b85ed07b45f847e15de07785dd07745be06f85bd06f45dc877257e05f857d05f45d7075c4fe03f84fd03f45cf073c57b05ec4fc83f25b586d64fb03ec4f703dc57585d64fa83ea4ef03bc4f583d64f643d94df037c4ed83b64bf02fc4de837a4dd837647f01fc4bd82f64be42f947e81fa47d81f647e41f947d41f54b782de4bb42ed47b81ee47781de47b41ed47741dd46f81be47ac1eb46f41bd45f817e547c51f43f80fe46dc1b743f40fd45ec17b3f0017743ec0fb43dc0f73e8019f3e4216f45bc16f3d8015f3d400ef3b800df3b4013f3cc1de037800bf3741f443d11be02f8007f1f817d01f41dc83721bb02ec17b01ec1bc82f217c81f217701dc1af02bc16f01bc17981e617941e515f017c17581d616e81ba13f00fc16d41b515e817a15d817615d417513e80fa13d80f613d40f515e117853b80ee13b40ed13e10f853780de13740dd12f80be12f40bd13720dc91f807e11f407d135c0d712ec0bb11f207c933c0cf11ec07b11dc07712d60b591ea07a91bc06f11d607591d9076517c05f11b606d90fc03f117a05e917605d90fa03e90f603d90f903e50f503d516e05b915e05790ee03b90de03790ed03b50dd03750be02f90eb03ad0bd02f507e01f8f8004dd07d01f50b702dcf40087d07b01ecec001dcf20047cf1002bcdc0027ce9081bd06f01bcbc0017c7c07c10f046e80ba000fc7a05e407906d80b605d807605d407505b806e05b406d05cc073057805e057405d05d107444f803e04f403d05c6071857205c84ec03b05a506944f203c84dc037056505944bc02f04e603984e5039447c01f04d603584ba02e84b602d84b502d447a01e847601d847501d44b842e146e01b846d01b447841e145e017845d017443e00f843d00f445c817247241c943c80f2457015c43b00ec43700dc44f013c43a80ea42f00bc43580d643640d941f007c42d80b642e40b941e807a41d807641e407941d4075427809e42b40ad41b806e417805e41b406d417405d40f803e41ac06b40f403d415c0573c0203b40ec03b3a00037

def primeSeed127Word (i : ℕ) : ℕ := (primeSeed127Packed >>> (14 * i)) % 16384

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each integer from 695 through 1161 has a checked distinct-prime witness. -/
lemma primeSeed127_certificate : ∀ i : Fin 467,
    primeSeed127Word i.val / 4096 ≤ 2 ∧
    695 + i.val = primeSeed127Word i.val / 4096 +
      ∑ p ∈ primeSeed127Selected (primeSeed127Word i.val), p := by
  decide

lemma primeSeed127_valid : ∀ p ∈ primeSeed127, p.Prime ∧ 127 ≤ p ∧ p ≤ 181 := by
  intro p hp
  simp only [primeSeed127, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma primeSeed127_window (n : ℕ) (hn : 695 ≤ n) (hm : n ≤ 1161) :
    BoundedPrimeSum 127 181 n := by
  let i : Fin 467 := ⟨n - 695, by omega⟩
  let w := primeSeed127Word i.val
  have hc := primeSeed127_certificate i
  refine ⟨w / 4096, hc.1, primeSeed127Selected w, ?_, ?_⟩
  · intro p hp
    exact primeSeed127_valid p (Finset.mem_filter.mp hp).1
  · have hs := hc.2
    dsimp [i, w] at hs ⊢
    omega

/-- Every integer from 695 onward uses distinct primes at least 127, with
    one of the offsets 0, 1, 2. -/
theorem large_prime_sum_127 (n : ℕ) (hn : 695 ≤ n) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 127 ≤ p) ∧ n = s + ∑ p ∈ P, p := by
  obtain ⟨cap, hrep⟩ := prime_sum_window_extend 127 695 1161 181
    (by decide) (by decide) (by decide) (by decide) primeSeed127_window n hn
  obtain ⟨s, hs, P, hP, heq⟩ := hrep
  exact ⟨s, hs, P, fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩, heq⟩

/-- The explicit section-2 estimate: for every `k ≥ 696`,
    `W(k) > (1 - 2^(-126)) (k-1) 2^(k-1)`. -/
theorem all_large_near_power_127 {k : ℕ} (hk : 696 ≤ k) :
    (1 - (1 / 2 : ℝ) ^ 126) * ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) <
      (Erdos138.W k : ℝ) := by
  have hn : 695 ≤ k - 1 := by omega
  obtain ⟨s, hs, P, hP, hsum⟩ := large_prime_sum_127 (k - 1) hn
  have h := prime_product_near_power P (fun p hp => (hP p hp).1) 127
    (fun p hp => (hP p hp).2) s hs
  have hcoef : (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ 127 = 1 - (1 / 2 : ℝ) ^ 126 := by norm_num
  rw [hcoef] at h
  have hlen : 1 + s + ∑ p ∈ P, p = k := by omega
  rw [hlen, ← hsum] at h
  exact h

/-- For all `k ≥ 5`, the product construction beats the base-two exponential. -/
theorem power_two_bound {k : ℕ} (hk : 5 ≤ k) : (2 : ℕ) ^ k < Erdos138.W k := by
  have h4 : 4 ≤ k - 1 := by omega
  have hp : (2 : ℕ) ^ k = 4 * 2 ^ (k - 2) := by
    have heq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [heq, pow_add]
    norm_num
    ring
  rw [hp]
  exact (Nat.mul_le_mul_right _ h4).trans_lt
    (all_length_prime_product_bound (by omega))

/-- The roots are eventually strictly greater than two; this is still weaker
    than the conjectured divergence. -/
theorem root_eventually_gt_two :
    ∀ᶠ k : ℕ in atTop, (2 : ℝ) < (Erdos138.W k : ℝ) ^ (1 / (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hW : (2 : ℝ) ^ k < (Erdos138.W k : ℝ) := by exact_mod_cast power_two_bound hk
  have hroot : ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have he : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    rw [he, Real.rpow_one]
  rw [← hroot]
  exact Real.rpow_lt_rpow (by positivity) hW (by positivity)

#print axioms power_two_bound
#print axioms root_eventually_gt_two
#print axioms primeSeed127_certificate
#print axioms large_prime_sum_127
#print axioms all_large_near_power_127
#print axioms prime_product_near_power
#print axioms all_large_near_power_bound
#print axioms primeSeed31_certificate
#print axioms large_prime_sum
#print axioms root_eventually_above_two
#print axioms mersenne_product_half
#print axioms all_length_prime_product_bound
#print axioms prod_one_sub_ge_one_sub_sum
#print axioms reciprocal_pow_sum_le
#print axioms mersenne_product_lower_real
#print axioms primeSeed23_certificate
#print axioms all_nat_prime_sum
#print axioms prime_sum_window_extend
#print axioms prime_product_field_coloring
#print axioms prime_product_field_formula
#print axioms prime_product_construction
#print axioms W_sixteen_gt_413385
#print axioms W_seventeen_gt_881888
#print axioms W_eighteen_gt_1874012
#print axioms coloring_sixteen_413385
#print axioms template_interval_avoids
#print axioms prime_product_explicit_coloring
#print axioms prime_product_template
#print axioms prime_product_bound
#print axioms prime_product_coloring
#print axioms evenFourState_step
#print axioms evenFour_splits
#print axioms evenTwo_cost
#print axioms prime_product_with_factor_template
#print axioms prime_product_with_factor_bound
#print axioms mersenne_prime_periods_coprime
#print axioms power_two_mersenne_coprime
#print axioms prime_field_factor
#print axioms affine_product_template
#print axioms affine_product_bound
#print axioms affine_sum_constant_forever
#print axioms linear_observation_zero
#print axioms product_orbit_isolates
#print axioms product_orbit_splits

end Product138Checked
