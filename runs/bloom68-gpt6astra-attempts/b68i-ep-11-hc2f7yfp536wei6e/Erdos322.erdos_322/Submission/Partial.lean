import Mathlib

/-!
# Unbounded representation counts at the critical number of variables

The auxiliary definition below agrees definitionally with the specification.
No theorem from the specification is imported or used.

For every `k ≥ 2` and every natural threshold `M`, there are infinitely many `n`
with `M < representationCount k n`. This is only an unboundedness result, not the
positive-power growth assertion in the original problem.

The proof uses the explicit, not necessarily prime, modulus `b = k^k + 1`.
The zero `(k,1,0,...,0)` has first partial derivative `-1` modulo `b`, so an
elementary finite lifting argument applies. At modulus `q = b^(k*J+1)`, each of
`J+1` disjoint common-divisibility strata supplies `b^((k-1)*k*J)` positive
modular zeros. Their sums occupy at most `k*q^(k-1)+1` multiples of `q`.
Pigeonhole with `J = (k+1)*b^(k-1)*M` proves unboundedness; an elementary finite
set argument then gives infinitely many outputs above every fixed threshold.
-/

namespace Erdos322Aux

/-- Ordered representations with positive bases, exactly as in the specification. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

/-- An injective finite family of positive representations gives a count bound. -/
theorem count_ge_of_family {k n : ℕ} (hk : k ≠ 0)
    {α : Type*} [Fintype α] (a : α → Fin k → ℕ)
    (hpos : ∀ u i, 0 < a u i)
    (hsum : ∀ u, ∑ i, a u i ^ k = n)
    (hinj : Function.Injective a) :
    Fintype.card α ≤ representationCount k n := by
  classical
  have hbound (u : α) (i : Fin k) : a u i ≤ n := by
    calc
      a u i ≤ a u i ^ k := Nat.le_self_pow hk _
      _ ≤ ∑ j, a u j ^ k := Finset.single_le_sum
        (f := fun j : Fin k ↦ a u j ^ k) (by intro j _; exact Nat.zero_le _) (Finset.mem_univ _)
      _ = n := hsum u
  let f (u : α) : Fin k → Fin (n + 1) := fun i ↦
    ⟨a u i, Nat.lt_succ_iff.mpr (hbound u i)⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply hinj
    funext i
    exact congrArg Fin.val (congrFun huv i)
  have hm := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
      (fun b ↦ (∀ i, 0 < (b i : ℕ)) ∧ ∑ i, (b i : ℕ) ^ k = n))
    f (by
      intro u _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpos u, hsum u⟩) hf.injOn
  simpa [representationCount] using hm

/-- Finite modular pigeonhole criterion, with a harmless extra box for zero. -/
theorem exists_large_count_of_modular_family {k q M : ℕ} (hk : k ≠ 0) (hq : 0 < q)
    {α : Type*} [Fintype α] (a : α → Fin k → ℕ)
    (hpos : ∀ u i, 0 < a u i) (hbound : ∀ u i, a u i ≤ q)
    (hmod : ∀ u, q ∣ ∑ i, a u i ^ k) (hinj : Function.Injective a)
    (hcard : (k * q ^ (k - 1) + 1) * M < Fintype.card α) :
    ∃ n, M < representationCount k n := by
  classical
  let f (u : α) := (∑ i, a u i ^ k) / q
  have hqpow : q ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ]
    congr 1
    omega
  have hf (u : α) : f u ≤ k * q ^ (k - 1) := by
    have hs : ∑ i, a u i ^ k ≤ k * q ^ k := by
      calc
        ∑ i, a u i ^ k ≤ ∑ _i : Fin k, q ^ k := by
          exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hbound u i) k
        _ = k * q ^ k := by simp
    have := Nat.div_le_div_right (c := q) hs
    simpa [f, hqpow, ← mul_assoc, Nat.mul_div_cancel _ hq] using this
  obtain ⟨t, _, ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset α))
    (t := Finset.range (k * q ^ (k - 1) + 1)) (f := f)
    (by intro u _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf u)))
    (by simpa using hcard)
  refine ⟨q * t, ht.trans_le ?_⟩
  have h := count_ge_of_family (n := q * t) hk (fun u : {u : α // f u = t} ↦ a u.val)
    (fun u i ↦ hpos u.val i) (fun u ↦ ?_) (fun u v huv ↦ Subtype.ext (hinj huv))
  · simpa [Fintype.card_subtype] using h
  · exact (Nat.mul_div_cancel' (hmod u.val)).symm.trans
      (congrArg (fun z ↦ q * z) u.property)

/-- A first-order expansion, over the natural numbers, with a nonnegative remainder. -/
lemma power_expansion (k x y : ℕ) :
    ∃ c : ℕ, (x + y) ^ k = x ^ k + (k * x ^ (k - 1)) * y + c * y ^ 2 := by
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add
    (Polynomial.X ^ k : Polynomial ℕ) x y
  refine ⟨c, ?_⟩
  simpa [Polynomial.derivative_X_pow, add_comm, add_left_comm, add_assoc, mul_comm] using hc.symm

/-- Elementary finite Hensel lifting when the derivative is `-1` modulo the base.
The modulus need not be prime. -/
theorem finite_hensel_minus_one {b k a C : ℕ}
    (hroot : b ∣ a ^ k + C) (hder : b ∣ k * a ^ (k - 1) + 1) (r : ℕ) :
    ∃ x : ℕ, x ≡ a [MOD b] ∧ b ^ (r + 1) ∣ x ^ k + C := by
  induction r with
  | zero => exact ⟨a, Nat.ModEq.refl _, by simpa using hroot⟩
  | succ r ih =>
    obtain ⟨x, hx, d, hd⟩ := ih
    have hderx : b ∣ k * x ^ (k - 1) + 1 := by
      apply (Nat.ModEq.dvd_iff
        ((hx.pow (k - 1)).mul_left k |>.add (Nat.ModEq.refl 1)) dvd_rfl).mpr
      exact hder
    refine ⟨x + b ^ (r + 1) * d, ?_, ?_⟩
    · exact (Nat.ModEq.add_left _
        (dvd_mul_of_dvd_left (dvd_pow_self b (by omega : r + 1 ≠ 0)) d).modEq_zero_nat).trans
        (by simpa using hx)
    · obtain ⟨c, hc⟩ := power_expansion k x (b ^ (r + 1) * d)
      have heq : (x + b ^ (r + 1) * d) ^ k + C =
          c * (b ^ (r + 1) * d) ^ 2 + b ^ (r + 1) * (d * (k * x ^ (k - 1) + 1)) := by
        rw [hc]
        calc
          x ^ k + k * x ^ (k - 1) * (b ^ (r + 1) * d) +
                c * (b ^ (r + 1) * d) ^ 2 + C =
              (x ^ k + C) + k * x ^ (k - 1) * (b ^ (r + 1) * d) +
                c * (b ^ (r + 1) * d) ^ 2 := by ring
          _ = _ := by rw [hd]; ring
      rw [heq]
      apply dvd_add
      · have hpow : b ^ (r + 1 + 1) ∣ (b ^ (r + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_dvd_pow b (by omega)
        exact dvd_mul_of_dvd_right
          (by rw [mul_pow]; exact dvd_mul_of_dvd_left hpow (d ^ 2)) c
      · rw [pow_succ]
        exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hderx d)

/-- Bounded residues version of the finite lifting lemma. -/
theorem finite_hensel_bounded {b k a C m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (hroot : b ∣ a ^ k + C) (hder : b ∣ k * a ^ (k - 1) + 1) :
    ∃ x : ℕ, x < b ^ m ∧ x ≡ a [MOD b] ∧ b ^ m ∣ x ^ k + C := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨x, hx, hxm⟩ := finite_hensel_minus_one hroot hder r
  refine ⟨x % b ^ (r + 1), Nat.mod_lt _ (pow_pos hb _), ?_, ?_⟩
  · exact ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self b (by omega))).trans hx
  · exact Nat.modEq_zero_iff_dvd.mp
      (((Nat.mod_modEq x (b ^ (r + 1))).pow k |>.add (Nat.ModEq.refl C)).trans
        hxm.modEq_zero_nat)

/-- An explicit modulus with a nonsingular zero `(k,1,0,...,0)`. -/
def base (k : ℕ) : ℕ := k ^ k + 1

lemma base_pos (k : ℕ) : 0 < base k := by simp [base]

lemma self_lt_base {k : ℕ} (hk : k ≠ 0) : k < base k := by
  have := Nat.le_self_pow hk k
  dsimp [base]
  omega

/-- Complete any right-hand side congruent to one to a primitive zero. -/
theorem primitive_completion {k C m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hC : C ≡ 1 [MOD base k]) :
    ∃ x : ℕ, 0 < x ∧ x < base k ^ m ∧ x ≡ k [MOD base k] ∧
      base k ^ m ∣ x ^ k + C := by
  have hpow : k * k ^ (k - 1) = k ^ k := by
    rw [← pow_succ']
    congr 1
    omega
  have hroot : base k ∣ k ^ k + C := by
    apply ((hC.add_left (k ^ k)).dvd_iff dvd_rfl).mpr
    exact dvd_rfl
  have hder : base k ∣ k * k ^ (k - 1) + 1 := by
    rw [hpow]
    exact dvd_rfl
  obtain ⟨x, hxl, hxm, hxd⟩ := finite_hensel_bounded (base_pos k) hm hroot hder
  refine ⟨x, ?_, hxl, hxm, hxd⟩
  by_contra hx
  have hx0 : x = 0 := by omega
  have hkm : k % base k = 0 := by simpa [Nat.ModEq, hx0] using hxm.symm
  rw [Nat.mod_eq_of_lt (self_lt_base (by omega))] at hkm
  omega

/-- Positive free coordinates: the first is one modulo `b`, the rest are zero. -/
def freeCoord (b : ℕ) {d : ℕ} (u : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℕ :=
  if i = 0 then 1 + b * u i else b * (u i + 1)

lemma freeCoord_pos {b d : ℕ} (hb : 0 < b) (u : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) : 0 < freeCoord b u i := by
  dsimp [freeCoord]
  split_ifs <;> positivity

lemma freeCoord_injective {b d : ℕ} (hb : 0 < b) :
    Function.Injective (freeCoord b (d := d)) := by
  intro u v huv
  funext i
  have hi := congrFun huv i
  dsimp [freeCoord] at hi
  split_ifs at hi with h
  · exact Nat.mul_left_cancel hb (Nat.add_left_cancel hi)
  · have := Nat.mul_left_cancel hb hi
    omega

lemma freeCoord_bound {b d N : ℕ} (hb : 0 < b)
    (u : Fin (d + 1) → Fin (b ^ N)) (i : Fin (d + 1)) :
    freeCoord b (fun i ↦ (u i).val) i ≤ b ^ (N + 1) := by
  calc
    freeCoord b (fun i ↦ (u i).val) i ≤ b * ((u i).val + 1) := by
      dsimp [freeCoord]
      split_ifs <;> simp only [mul_add, mul_one] <;> omega
    _ ≤ b * b ^ N := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (u i).isLt)
    _ = b ^ (N + 1) := (pow_succ' _ _).symm

lemma freeCoord_sum_mod {b d k : ℕ} (hk : k ≠ 0) (u : Fin (d + 1) → ℕ) :
    (∑ i, freeCoord b u i ^ k) ≡ 1 [MOD b] := by
  rw [Fin.sum_univ_succ]
  have h0 : freeCoord b u 0 ^ k ≡ 1 [MOD b] := by
    have h : freeCoord b u 0 ≡ 1 [MOD b] := by simp [freeCoord, Nat.ModEq]
    simpa using h.pow k
  have hs : (∑ i : Fin d, freeCoord b u i.succ ^ k) ≡ 0 [MOD b] := by
    have h (i : Fin d) : freeCoord b u i.succ ^ k ≡ 0 [MOD b] := by
      simp [freeCoord, Nat.ModEq, Nat.pow_mod, zero_pow hk]
    simpa using Nat.ModEq.sum (s := Finset.univ) (fun i _ ↦ h i)
  simpa using h0.add hs

/-- The indexing set of a single common-divisibility stratum. -/
abbrev StratumIndex (d j r : ℕ) :=
  (Fin (d + 1) → Fin (base (d + 2) ^ (r + (d + 1) * j))) ×
    Fin (base (d + 2) ^ ((d + 1) * j))

/-- A whole stratum of positive modular zeros, with an exact first-coordinate
`b`-divisibility level. No primality assumption on `b` is used. -/
theorem stratum_family (d j r : ℕ) :
    ∃ a : StratumIndex d j r → Fin (d + 2) → ℕ,
      Function.Injective a ∧
      (∀ u i, 0 < a u i ∧ a u i ≤ base (d + 2) ^ ((d + 2) * j + r + 1)) ∧
      (∀ u, base (d + 2) ^ ((d + 2) * j + r + 1) ∣ ∑ i, a u i ^ (d + 2)) ∧
      (∀ u, base (d + 2) ^ j ∣ a u 0 ∧ ¬ base (d + 2) ^ (j + 1) ∣ a u 0) := by
  classical
  let b := base (d + 2)
  let e := (d + 1) * j
  have hb : 0 < b := base_pos _
  let C (u : Fin (d + 1) → Fin (b ^ (r + e))) :=
    ∑ i, freeCoord b (fun i ↦ (u i).val) i ^ (d + 2)
  have complete (u : Fin (d + 1) → Fin (b ^ (r + e))) :
      ∃ x : ℕ, 0 < x ∧ x < b ^ (r + 1) ∧ x ≡ d + 2 [MOD b] ∧
        b ^ (r + 1) ∣ x ^ (d + 2) + C u :=
    primitive_completion (by omega) (by omega)
      (freeCoord_sum_mod (by omega) (fun i ↦ (u i).val))
  let root (u : Fin (d + 1) → Fin (b ^ (r + e))) := (complete u).choose
  have root_spec (u : Fin (d + 1) → Fin (b ^ (r + e))) := (complete u).choose_spec
  let y (u : StratumIndex d j r) : Fin (d + 2) → ℕ :=
    Fin.cons (root u.1 + b ^ (r + 1) * u.2.val)
      (freeCoord b (fun i ↦ (u.1 i).val))
  let a (u : StratumIndex d j r) (i : Fin (d + 2)) := b ^ j * y u i
  have hypos (u : StratumIndex d j r) (i : Fin (d + 2)) : 0 < y u i := by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · change 0 < root u.1 + b ^ (r + 1) * u.2.val
      exact lt_of_lt_of_le (root_spec u.1).1 (Nat.le_add_right _ _)
    · simpa [y] using freeCoord_pos hb (fun i ↦ (u.1 i).val) i
  have hybound (u : StratumIndex d j r) (i : Fin (d + 2)) :
      y u i ≤ b ^ (r + e + 1) := by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · change root u.1 + b ^ (r + 1) * u.2.val ≤ _
      calc
        root u.1 + b ^ (r + 1) * u.2.val ≤ b ^ (r + 1) * (u.2.val + 1) := by
          have := (root_spec u.1).2.1
          dsimp [root]
          nlinarith
        _ ≤ b ^ (r + 1) * b ^ e := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt u.2.isLt)
        _ = b ^ (r + e + 1) := by rw [← pow_add]; congr 1; omega
    · exact freeCoord_bound hb _ _
  have hydvd (u : StratumIndex d j r) : b ^ (r + 1) ∣ ∑ i, y u i ^ (d + 2) := by
    rw [Fin.sum_univ_succ]
    change b ^ (r + 1) ∣ (root u.1 + b ^ (r + 1) * u.2.val) ^ (d + 2) + C u.1
    have hm : root u.1 + b ^ (r + 1) * u.2.val ≡ root u.1 [MOD b ^ (r + 1)] := by
      simp [Nat.ModEq]
    exact Nat.modEq_zero_iff_dvd.mp
      (((hm.pow (d + 2)).add (Nat.ModEq.refl (C u.1))).trans
        (root_spec u.1).2.2.2.modEq_zero_nat)
  have hymod (u : StratumIndex d j r) : y u 0 ≡ d + 2 [MOD b] := by
    have hm : b ∣ b ^ (r + 1) * u.2.val :=
      dvd_mul_of_dvd_left (dvd_pow_self b (by omega)) _
    simpa [y] using (root_spec u.1).2.2.1.add hm.modEq_zero_nat
  have hynotdvd (u : StratumIndex d j r) : ¬ b ∣ y u 0 := by
    rw [(hymod u).dvd_iff dvd_rfl]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (self_lt_base (by omega))
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have hy : y u = y v := by
      funext i
      exact Nat.mul_left_cancel (pow_pos hb _) (congrFun huv i)
    have hfree : freeCoord b (fun i ↦ (u.1 i).val) =
        freeCoord b (fun i ↦ (v.1 i).val) := by
      funext i
      exact congrFun hy i.succ
    have huv1 : u.1 = v.1 := by
      funext i
      apply Fin.ext
      exact congrFun (freeCoord_injective hb hfree) i
    apply Prod.ext huv1
    apply Fin.ext
    have h0 := congrFun hy 0
    change root u.1 + b ^ (r + 1) * u.2.val = root v.1 + b ^ (r + 1) * v.2.val at h0
    rw [huv1] at h0
    exact Nat.mul_left_cancel (pow_pos hb _) (Nat.add_left_cancel h0)
  · intro u i
    refine ⟨Nat.mul_pos (pow_pos hb _) (hypos u i), ?_⟩
    calc
      a u i ≤ b ^ j * b ^ (r + e + 1) := Nat.mul_le_mul_left _ (hybound u i)
      _ = b ^ ((d + 2) * j + r + 1) := by rw [← pow_add]; congr 1; dsimp [e]; ring
  · intro u
    have heq : (∑ i, a u i ^ (d + 2)) = b ^ ((d + 2) * j) * ∑ i, y u i ^ (d + 2) := by
      simp [a, mul_pow, Finset.mul_sum, ← pow_mul, Nat.mul_comm j (d + 2)]
    change b ^ ((d + 2) * j + r + 1) ∣ _
    rw [heq, show (d + 2) * j + r + 1 = (d + 2) * j + (r + 1) by omega, pow_add]
    exact Nat.mul_dvd_mul_left _ (hydvd u)
  · intro u
    change b ^ j ∣ b ^ j * y u 0 ∧ ¬ b ^ (j + 1) ∣ b ^ j * y u 0
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hb _)]
    exact hynotdvd u

/-- The number of parameters in a stratum has the critical exponent. -/
lemma stratum_card (d j r : ℕ) :
    Fintype.card (StratumIndex d j r) =
      base (d + 2) ^ ((d + 1) * ((d + 2) * j + r)) := by
  classical
  simp only [StratumIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

/-- A disjoint union of `J+1` strata at the common modulus `b^(k*J+1)`. -/
abbrev LayerIndex (d J : ℕ) :=
  (j : Fin (J + 1)) × StratumIndex d j.val ((d + 2) * (J - j.val))

lemma layer_exponent (d J : ℕ) (j : Fin (J + 1)) :
    (d + 2) * j.val + (d + 2) * (J - j.val) + 1 = (d + 2) * J + 1 := by
  rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : j.val ≤ J)]

lemma layer_card (d J : ℕ) :
    Fintype.card (LayerIndex d J) =
      (J + 1) * base (d + 2) ^ ((d + 1) * (d + 2) * J) := by
  classical
  rw [Fintype.card_sigma]
  simp_rw [stratum_card]
  have he (j : Fin (J + 1)) :
      (d + 1) * ((d + 2) * j.val + (d + 2) * (J - j.val)) =
        (d + 1) * (d + 2) * J := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : j.val ≤ J), mul_assoc]
  simp_rw [he]
  simp

lemma exact_level_unique {b x j l : ℕ} (hj : b ^ j ∣ x) (hj' : ¬ b ^ (j + 1) ∣ x)
    (hl : b ^ l ∣ x) (hl' : ¬ b ^ (l + 1) ∣ x) : j = l := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj' ((pow_dvd_pow b (Nat.succ_le_of_lt h)).trans hl)
  · exact hl' ((pow_dvd_pow b (Nat.succ_le_of_lt h)).trans hj)

/-- All strata together give an injective family of positive modular zeros. -/
theorem layered_family (d J : ℕ) :
    ∃ a : LayerIndex d J → Fin (d + 2) → ℕ,
      Function.Injective a ∧
      (∀ u i, 0 < a u i ∧ a u i ≤ base (d + 2) ^ ((d + 2) * J + 1)) ∧
      (∀ u, base (d + 2) ^ ((d + 2) * J + 1) ∣ ∑ i, a u i ^ (d + 2)) := by
  classical
  let a (u : LayerIndex d J) :=
    (stratum_family d u.1.val ((d + 2) * (J - u.1.val))).choose u.2
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro ⟨j, u⟩ ⟨l, v⟩ huv
    dsimp [a] at huv
    have h0 := congrFun huv (0 : Fin (d + 2))
    have hju := (stratum_family d j.val ((d + 2) * (J - j.val))).choose_spec.2.2.2 u
    have hlv := (stratum_family d l.val ((d + 2) * (J - l.val))).choose_spec.2.2.2 v
    have hjl : j = l := by
      apply Fin.ext
      exact exact_level_unique hju.1 hju.2 (h0.symm ▸ hlv.1) (h0.symm ▸ hlv.2)
    subst l
    have huv' := (stratum_family d j.val ((d + 2) * (J - j.val))).choose_spec.1 huv
    subst v
    rfl
  · intro u i
    have h := (stratum_family d u.1.val ((d + 2) * (J - u.1.val))).choose_spec.2.1 u.2 i
    simpa only [layer_exponent] using h
  · intro u
    have h := (stratum_family d u.1.val ((d + 2) * (J - u.1.val))).choose_spec.2.2.1 u.2
    simpa only [layer_exponent] using h

/-- Unboundedness, first in the convenient `k=d+2` parametrization. -/
theorem unbounded_add_two (d M : ℕ) :
    ∃ n, M < representationCount (d + 2) n := by
  let b := base (d + 2)
  let J := (d + 3) * b ^ (d + 1) * M
  obtain ⟨a, hinj, hbound, hmod⟩ := layered_family d J
  apply exists_large_count_of_modular_family
    (k := d + 2) (q := b ^ ((d + 2) * J + 1)) (by omega) (pow_pos (base_pos _) _)
    a (fun u i ↦ (hbound u i).1) (fun u i ↦ (hbound u i).2) hmod hinj
  rw [layer_card]
  have hpow : (b ^ ((d + 2) * J + 1)) ^ (d + 2 - 1) =
      b ^ ((d + 1) * (d + 2) * J) * b ^ (d + 1) := by
    rw [show d + 2 - 1 = d + 1 by omega, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow]
  let H := b ^ ((d + 1) * (d + 2) * J)
  have hH : 0 < H := pow_pos (base_pos _) _
  have hB : 0 < b ^ (d + 1) := pow_pos (base_pos _) _
  change ((d + 2) * (H * b ^ (d + 1)) + 1) * M < (J + 1) * H
  calc
    ((d + 2) * (H * b ^ (d + 1)) + 1) * M ≤
        ((d + 3) * (H * b ^ (d + 1))) * M := by
      apply Nat.mul_le_mul_right M
      have := Nat.mul_pos hH hB
      nlinarith
    _ = J * H := by dsimp [J]; ring
    _ < (J + 1) * H := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self J) hH

/-- A verified partial result: the representation count is unbounded for every `k≥2`.
This does not assert a positive-power lower bound in `n`. -/
theorem representationCount_unbounded (k : ℕ) (hk : 2 ≤ k) :
    ∀ M : ℕ, ∃ n : ℕ, M < representationCount k n := by
  intro M
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hk' : k = d + 2 := by omega
  rw [hk']
  exact unbounded_add_two d M

/-- In fact there are infinitely many outputs above each prescribed count threshold. -/
theorem representationCount_infinite (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    {n : ℕ | M < representationCount k n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B := ∑ i ∈ Finset.range (N + 1), representationCount k i
  obtain ⟨n, hn⟩ := representationCount_unbounded k hk (B + M)
  refine ⟨n, ?_, ?_⟩
  · change M < representationCount k n
    omega
  · by_contra h
    have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle : representationCount k n ≤ B :=
      Finset.single_le_sum (f := representationCount k) (fun i _ ↦ Nat.zero_le _) hmem
    omega

/-- Unboundedness for every exponent covered by the Erdős 322 specification. -/
theorem unbounded_for_all_k_ge_three :
    ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, ∃ n : ℕ, M < representationCount k n := by
  intro k hk
  exact representationCount_unbounded k (by omega)

/-- Infinite-superlevel-set form of the verified partial result. -/
theorem infinite_for_all_k_ge_three :
    ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, {n : ℕ | M < representationCount k n}.Infinite := by
  intro k hk M
  exact representationCount_infinite k (by omega) M

/-- Mahler's homogeneous identity, valid over the integers without positivity assumptions. -/
theorem mahler_identity (u v : ℤ) :
    (9 * u ^ 4) ^ 3 + (3 * u * v ^ 3 - 9 * u ^ 4) ^ 3 +
      (v ^ 4 - 9 * u ^ 3 * v) ^ 3 = v ^ 12 := by
  ring

/-- Mahler's family specialized to v=3t, with a convenient factorization. -/
def cubicBase (t u : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4, 9 * u * (9 * t ^ 3 - u ^ 3), 27 * t * (3 * t ^ 3 - u ^ 3)]

theorem cubicBase_sum (t u : ℕ) (hu : u ≤ t) :
    ∑ i, cubicBase t u i ^ 3 = (3 * t) ^ 12 := by
  have hp : u ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hu 3
  have h9 : u ^ 3 ≤ 9 * t ^ 3 := by omega
  have h3 : u ^ 3 ≤ 3 * t ^ 3 := by omega
  simp [cubicBase, Fin.sum_univ_succ]
  zify [h9, h3]
  ring

theorem cubicBase_pos (t u : ℕ) (hu0 : 0 < u) (hu : u ≤ t) (i : Fin 3) :
    0 < cubicBase t u i := by
  have ht : 0 < t := hu0.trans_le hu
  have hp : u ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hu 3
  have htp : 0 < t ^ 3 := pow_pos ht 3
  have h9 : 0 < 9 * t ^ 3 - u ^ 3 := by omega
  have h3 : 0 < 3 * t ^ 3 - u ^ 3 := by omega
  fin_cases i <;> dsimp [cubicBase] <;> positivity

/-- The concrete lower bound supplied by Mahler: t distinct positive representations. -/
theorem cubic_count_lower_bound (t : ℕ) :
    t ≤ representationCount 3 ((3 * t) ^ 12) := by
  apply le_trans (show t ≤ Fintype.card (Fin t) by simp)
  apply count_ge_of_family (by decide) (fun u : Fin t ↦ cubicBase t (u.val + 1))
  · intro u i
    exact cubicBase_pos t (u.val + 1) (by omega) (by omega) i
  · intro u
    exact cubicBase_sum t (u.val + 1) (by omega)
  · intro u v huv
    have h := congrFun huv (0 : Fin 3)
    simp only [cubicBase, Matrix.cons_val_zero] at h
    have hpow : (u.val + 1) ^ 4 = (v.val + 1) ^ 4 := by omega
    have heq := Nat.pow_left_injective (by decide : 4 ≠ 0) hpow
    apply Fin.ext
    omega

/-- A deliberately smaller exponent absorbs the factor 1/3 in the lower bound. -/
theorem cubic_power_lt_index {t : ℕ} (ht : 4 ≤ t) :
    (((3 * t) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) < (t : ℝ) := by
  have htR : (3 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 3 < t)
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  nlinarith

/-- The k=3 specialization of the assertion in the specification, with c=1/24. -/
theorem cubic_infinite :
    {n : ℕ | (n : ℝ) ^ (1 / 24 : ℝ) < representationCount 3 n}.Infinite := by
  have hinj : Function.Injective (fun t : ℕ ↦ (3 * (t + 4)) ^ 12) := by
    intro a b hab
    have h := Nat.pow_left_injective (by decide : 12 ≠ 0) hab
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro n ⟨t, rfl⟩
  exact (cubic_power_lt_index (by omega : 4 ≤ t + 4)).trans_le
    (by exact_mod_cast cubic_count_lower_bound (t + 4))

/-- Existential form of the verified cubic special case. No claim for k≥4 is made. -/
theorem cubic_case : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  exact ⟨1 / 24, by norm_num, cubic_infinite⟩

end Erdos322Aux
