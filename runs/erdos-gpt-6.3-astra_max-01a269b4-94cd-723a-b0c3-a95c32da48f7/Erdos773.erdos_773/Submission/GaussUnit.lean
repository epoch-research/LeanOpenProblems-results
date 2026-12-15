import Submission.Data

/-! # Gaussian residue pairs, unit rotations and change of modulus

`mul` is Gaussian multiplication, not the componentwise multiplication on pairs.
The inverse and `ratio` are total functions; their inverse laws require `IsU`.
-/
noncomputable section
open Finset
namespace E773.GU

abbrev Pair (q : ℕ) := ZMod q × ZMod q

variable {q k l : ℕ}

def mul (x y : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def bar (x : ZMod q × ZMod q) : ZMod q × ZMod q := (x.1, -x.2)

def normSq (x : Pair q) : ZMod q := x.1 ^ 2 + x.2 ^ 2

def IsU (x : ZMod q × ZMod q) : Prop := IsUnit (x.1 ^ 2 + x.2 ^ 2)

instance [NeZero q] (x : Pair q) : Decidable (IsU x) := by
  unfold IsU; infer_instance

def units (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) := univ.filter IsU

def inv (x : Pair q) : Pair q :=
  (x.1 * (normSq x)⁻¹, -x.2 * (normSq x)⁻¹)

/-- The norm-preserving multiplier `t / (bar t)` for unit `t`. -/
def ratio (t : Pair q) : Pair q := mul t (inv (bar t))

theorem mul_comm (x y : Pair q) : mul x y = mul y x := by
  apply Prod.ext <;> simp only [mul] <;> ring

theorem mul_assoc (x y z : Pair q) : mul (mul x y) z = mul x (mul y z) := by
  apply Prod.ext <;> simp only [mul] <;> ring

theorem mul_left_comm (x y z : Pair q) : mul x (mul y z) = mul y (mul x z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem mul_mul_mul_comm (x y z w : Pair q) :
    mul (mul x y) (mul z w) = mul (mul x z) (mul y w) := by
  rw [mul_assoc, mul_left_comm y z, mul_assoc]

@[simp] theorem mul_one (x : Pair q) : mul x (1, 0) = x := by simp [mul]
@[simp] theorem one_mul (x : Pair q) : mul (1, 0) x = x := by simp [mul]
@[simp] theorem mul_zero (x : Pair q) : mul x 0 = 0 := by simp [mul]
@[simp] theorem zero_mul (x : Pair q) : mul 0 x = 0 := by simp [mul]

@[simp] theorem bar_bar (x : Pair q) : bar (bar x) = x := by simp [bar]
@[simp] theorem bar_one : bar ((1, 0) : Pair q) = (1, 0) := by simp [bar]

theorem bar_mul (x y : Pair q) : bar (mul x y) = mul (bar x) (bar y) := by
  apply Prod.ext <;> simp only [mul, bar] <;> ring

@[simp] theorem normSq_one : normSq ((1, 0) : Pair q) = 1 := by simp [normSq]
@[simp] theorem normSq_bar (x : Pair q) : normSq (bar x) = normSq x := by
  simp [normSq, bar]

theorem normSq_mul (x y : Pair q) : normSq (mul x y) = normSq x * normSq y := by
  simp only [normSq, mul]; ring

theorem mul_bar (x : Pair q) : mul x (bar x) = (normSq x, 0) := by
  apply Prod.ext <;> simp only [mul, bar, normSq] <;> ring

theorem isU_iff (x : Pair q) : IsU x ↔ IsUnit (normSq x) := Iff.rfl

@[simp] theorem isU_one : IsU ((1, 0) : Pair q) := by simp [isU_iff]

@[simp] theorem isU_bar_iff (x : Pair q) : IsU (bar x) ↔ IsU x := by
  simp [isU_iff]

theorem isU_mul_iff (x y : Pair q) : IsU (mul x y) ↔ IsU x ∧ IsU y := by
  rw [isU_iff, normSq_mul, IsUnit.mul_iff, isU_iff, isU_iff]

variable {x y t : Pair q}

theorem IsU.bar (hx : IsU x) : IsU (bar x) := (isU_bar_iff x).2 hx

theorem IsU.mul (hx : IsU x) (hy : IsU y) : IsU (mul x y) :=
  (isU_mul_iff _ _).2 ⟨hx, hy⟩

@[simp] theorem mem_units [NeZero q] : x ∈ units q ↔ IsU x := by simp [units]

theorem units_nonempty (q : ℕ) [NeZero q] : (units q).Nonempty :=
  ⟨(1, 0), mem_units.mpr isU_one⟩

theorem card_units_pos (q : ℕ) [NeZero q] : 0 < (units q).card :=
  card_pos.mpr (units_nonempty q)

@[simp] theorem inv_one : inv ((1, 0) : Pair q) = (1, 0) := by simp [inv]

theorem bar_inv (x : Pair q) : bar (inv x) = inv (bar x) := by
  simp [inv, bar, normSq]

theorem mul_inv (hx : IsU x) : mul x (inv x) = (1, 0) := by
  calc
    mul x (inv x) = (normSq x * (normSq x)⁻¹, 0) := by
      apply Prod.ext <;> simp only [mul, inv, normSq] <;> ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ ((isU_iff x).mp hx)]

theorem inv_mul (hx : IsU x) : mul (inv x) x = (1, 0) := by
  rw [mul_comm, mul_inv hx]

theorem IsU.inv (hx : IsU x) : IsU (inv x) := by
  apply ((isU_mul_iff x _).1 _).2
  rw [mul_inv hx]; exact isU_one

theorem inv_eq_of_mul_eq_one (hx : IsU x) (h : mul x y = (1, 0)) : inv x = y := by
  rw [← mul_one (inv x), ← h, ← mul_assoc, inv_mul hx, one_mul]

theorem inv_inv (hx : IsU x) : inv (inv x) = x :=
  inv_eq_of_mul_eq_one hx.inv (inv_mul hx)

theorem inv_mul_distrib (hx : IsU x) (hy : IsU y) :
    inv (mul x y) = mul (inv x) (inv y) := by
  apply inv_eq_of_mul_eq_one (hx.mul hy)
  rw [mul_mul_mul_comm, mul_inv hx, mul_inv hy, one_mul]

/-- Multiplication by a Gaussian unit permutes all pairs, including nonunits. -/
def mulLeft (hx : IsU x) : Equiv.Perm (Pair q) where
  toFun := mul x
  invFun := mul (inv x)
  left_inv z := by rw [← mul_assoc, inv_mul hx, one_mul]
  right_inv z := by rw [← mul_assoc, mul_inv hx, one_mul]

def mulRight (hx : IsU x) : Equiv.Perm (Pair q) where
  toFun z := mul z x
  invFun z := mul z (inv x)
  left_inv z := by simp only [mul_assoc, mul_inv hx, mul_one]
  right_inv z := by simp only [mul_assoc, inv_mul hx, mul_one]

@[simp] theorem mulLeft_apply (hx : IsU x) (z : Pair q) : mulLeft hx z = mul x z := rfl
@[simp] theorem mulLeft_symm_apply (hx : IsU x) (z : Pair q) :
    (mulLeft hx).symm z = mul (inv x) z := rfl
@[simp] theorem mulRight_apply (hx : IsU x) (z : Pair q) : mulRight hx z = mul z x := rfl
@[simp] theorem mulRight_symm_apply (hx : IsU x) (z : Pair q) :
    (mulRight hx).symm z = mul z (inv x) := rfl

theorem mul_left_bijective (hx : IsU x) : Function.Bijective (mul x) :=
  (mulLeft hx).bijective

theorem mul_right_bijective (hx : IsU x) : Function.Bijective (fun z => mul z x) :=
  (mulRight hx).bijective

/-! ## Ratios act by rotations -/

theorem IsU.ratio (ht : IsU t) : IsU (ratio t) := ht.mul ht.bar.inv

@[simp] theorem ratio_one : ratio ((1, 0) : Pair q) = (1, 0) := by simp [ratio]

theorem ratio_mul (hx : IsU x) (hy : IsU y) :
    ratio (mul x y) = mul (ratio x) (ratio y) := by
  unfold ratio
  rw [bar_mul, inv_mul_distrib hx.bar hy.bar, mul_mul_mul_comm]

theorem bar_ratio (t : Pair q) : bar (ratio t) = ratio (bar t) := by
  rw [ratio, bar_mul, bar_inv, ratio]

theorem mul_bar_ratio (ht : IsU t) : mul (bar t) (ratio t) = t := by
  rw [ratio, mul_left_comm, mul_inv ht.bar, mul_one]

theorem mul_ratio_bar (ht : IsU t) : mul (ratio t) (bar t) = t := by
  rw [mul_comm, mul_bar_ratio ht]

theorem mul_mul_bar_ratio (ht : IsU t) (x : Pair q) :
    mul (mul x (bar t)) (ratio t) = mul x t := by
  rw [mul_assoc, mul_bar_ratio ht]

theorem inv_ratio (ht : IsU t) : inv (ratio t) = ratio (bar t) := by
  rw [ratio, inv_mul_distrib ht ht.bar.inv, inv_inv ht.bar, mul_comm, ratio, bar_bar]

theorem normSq_ratio (ht : IsU t) : normSq (ratio t) = 1 := by
  have h := mul_bar (ratio t)
  rw [bar_ratio, ← inv_ratio ht, mul_inv ht.ratio] at h
  exact (congrArg Prod.fst h).symm

theorem normSq_mul_ratio (ht : IsU t) (x : Pair q) :
    normSq (mul x (ratio t)) = normSq x := by
  rw [normSq_mul, normSq_ratio ht, _root_.mul_one]

theorem normSq_ratio_mul (ht : IsU t) (x : Pair q) :
    normSq (mul (ratio t) x) = normSq x := by
  rw [mul_comm, normSq_mul_ratio ht]

/-! ## Change of variables in residue sums -/

section Sums
variable [NeZero q] {A : Type*} [AddCommMonoid A]

theorem sum_mul_left (ht : IsU t) (F : Pair q → A) :
    ∑ x : Pair q, F (mul t x) = ∑ x : Pair q, F x :=
  Equiv.sum_comp (mulLeft ht) F

theorem sum_mul_right (ht : IsU t) (F : Pair q → A) :
    ∑ x : Pair q, F (mul x t) = ∑ x : Pair q, F x :=
  Equiv.sum_comp (mulRight ht) F

theorem sum_units_mul_left (ht : IsU t) (F : Pair q → A) :
    ∑ x ∈ units q, F (mul t x) = ∑ x ∈ units q, F x := by
  apply sum_equiv (mulLeft ht) _ (fun _ _ => rfl)
  intro x; simp [isU_mul_iff, ht]

theorem sum_units_mul_right (ht : IsU t) (F : Pair q → A) :
    ∑ x ∈ units q, F (mul x t) = ∑ x ∈ units q, F x := by
  apply sum_equiv (mulRight ht) _ (fun _ _ => rfl)
  intro x; simp [isU_mul_iff, ht]

theorem sum_units_bar (F : Pair q → A) :
    ∑ x ∈ units q, F (bar x) = ∑ x ∈ units q, F x := by
  let e : Equiv.Perm (Pair q) := ⟨bar, bar, bar_bar, bar_bar⟩
  exact sum_equiv e (fun x => by simp [e]) (fun _ _ => rfl)

/-- The distribution of the ratio is invariant under any fixed unit's ratio. -/
theorem sum_units_ratio_mul (ht : IsU t) (F : Pair q → A) :
    ∑ u ∈ units q, F (mul (ratio t) (ratio u)) = ∑ u ∈ units q, F (ratio u) := by
  refine Eq.trans ?_ (sum_units_mul_left ht (fun u => F (ratio u)))
  exact sum_congr rfl fun u hu => congrArg F (ratio_mul ht (mem_units.mp hu)).symm

theorem sum_units_mul_ratio (ht : IsU t) (F : Pair q → A) :
    ∑ u ∈ units q, F (mul (ratio u) (ratio t)) = ∑ u ∈ units q, F (ratio u) := by
  simp_rw [mul_comm _ (ratio t)]
  exact sum_units_ratio_mul ht F

/-- Change `s` to `s * bar t` in the modular part of the pairing. -/
theorem sum_mul_bar_mul (ht : IsU t) (F : Pair q → Pair q → A) :
    ∑ s : Pair q, F (mul s (bar t)) (mul s t) = ∑ s : Pair q, F s (mul s (ratio t)) := by
  simpa only [mul_mul_bar_ratio ht] using
    sum_mul_right ht.bar (fun s => F s (mul s (ratio t)))

/-- Reversing a ratio rotation corresponds to replacing the unit by its conjugate.
This exchanges the two slots of a correlation without assumptions on the test. -/
theorem sum_units_ratio_swap (F : Pair q → Pair q → A) :
    (∑ t ∈ units q, ∑ s : Pair q, F s (mul s (ratio t))) =
    (∑ t ∈ units q, ∑ s : Pair q, F (mul s (ratio t)) s) := by
  refine Eq.trans ?_ (sum_units_bar (fun t => ∑ s : Pair q, F (mul s (ratio t)) s))
  refine sum_congr rfl fun t ht => ?_
  have hu := mem_units.mp ht
  simpa only [← inv_ratio hu, mul_assoc, mul_inv hu.ratio, mul_one] using
    sum_mul_right hu.ratio (fun s => F (mul s (ratio (bar t))) s)

end Sums

section Averages
variable {K : Type*} [Field K]

def avgUnits (q : ℕ) [NeZero q] (F : Pair q → K) : K :=
  (∑ t ∈ units q, F t) / (units q).card

def avgPairs (q : ℕ) [NeZero q] (F : Pair q → K) : K :=
  (∑ x : Pair q, F x) / (q : K) ^ 2

variable [NeZero q]

theorem avgUnits_mul_left (ht : IsU t) (F : Pair q → K) :
    avgUnits q (fun x => F (mul t x)) = avgUnits q F := by
  rw [avgUnits, avgUnits, sum_units_mul_left ht]

theorem avgUnits_mul_right (ht : IsU t) (F : Pair q → K) :
    avgUnits q (fun x => F (mul x t)) = avgUnits q F := by
  rw [avgUnits, avgUnits, sum_units_mul_right ht]

theorem avgUnits_bar (F : Pair q → K) : avgUnits q (fun x => F (bar x)) = avgUnits q F := by
  rw [avgUnits, avgUnits, sum_units_bar]

theorem avgUnits_ratio_mul (ht : IsU t) (F : Pair q → K) :
    avgUnits q (fun u => F (mul (ratio t) (ratio u))) = avgUnits q (fun u => F (ratio u)) := by
  rw [avgUnits, avgUnits, sum_units_ratio_mul ht]

theorem avgUnits_mul_ratio (ht : IsU t) (F : Pair q → K) :
    avgUnits q (fun u => F (mul (ratio u) (ratio t))) = avgUnits q (fun u => F (ratio u)) := by
  rw [avgUnits, avgUnits, sum_units_mul_ratio ht]

/-- Invariance of the finite rotation average under rotating the input. -/
theorem avgUnits_ratio_action (ht : IsU t) (x : Pair q) (F : Pair q → K) :
    avgUnits q (fun u => F (mul (mul x (ratio t)) (ratio u))) =
    avgUnits q (fun u => F (mul x (ratio u))) := by
  simp_rw [mul_assoc]
  exact avgUnits_ratio_mul ht (fun z => F (mul x z))

theorem avgUnits_ratio_action_left (ht : IsU t) (x : Pair q) (F : Pair q → K) :
    avgUnits q (fun u => F (mul (ratio u) (mul (ratio t) x))) =
    avgUnits q (fun u => F (mul (ratio u) x)) := by
  simp_rw [← mul_assoc]
  exact avgUnits_mul_ratio ht (fun z => F (mul z x))

theorem avgPairs_mul_left (ht : IsU t) (F : Pair q → K) :
    avgPairs q (fun x => F (mul t x)) = avgPairs q F := by
  rw [avgPairs, avgPairs, sum_mul_left ht]

theorem avgPairs_mul_right (ht : IsU t) (F : Pair q → K) :
    avgPairs q (fun x => F (mul x t)) = avgPairs q F := by
  rw [avgPairs, avgPairs, sum_mul_right ht]

theorem avgPairs_mul_bar_mul (ht : IsU t) (F : Pair q → Pair q → K) :
    avgPairs q (fun s => F (mul s (bar t)) (mul s t)) =
    avgPairs q (fun s => F s (mul s (ratio t))) := by
  rw [avgPairs, avgPairs, sum_mul_bar_mul ht]

theorem avgPairs_avgUnits_ratio_swap (F : Pair q → Pair q → K) :
    avgPairs q (fun s => avgUnits q (fun t => F s (mul s (ratio t)))) =
    avgPairs q (fun s => avgUnits q (fun t => F (mul s (ratio t)) s)) := by
  unfold avgPairs avgUnits
  simp only [← sum_div]
  rw [sum_comm, sum_units_ratio_swap F, sum_comm]

end Averages

/-! ## Connection with the four forms -/

def ofInt (q : ℕ) (x : ZZ) : Pair q := (x.1, x.2)

theorem normSq_ofInt (q : ℕ) (x : ZZ) : normSq (ofInt q x) = pyU x := by
  simp [normSq, ofInt, pyU]

theorem mul_ofInt (q : ℕ) (p a : ZZ) : mul (ofInt q a) (ofInt q p) = ofInt q (P2 p a, P3 p a) := by
  apply Prod.ext <;> simp [ofInt, mul, P2, P3] <;> ring

theorem mul_bar_ofInt (q : ℕ) (p a : ZZ) :
    mul (ofInt q a) (bar (ofInt q p)) = ofInt q (P1 p a, P4 p a) := by
  apply Prod.ext <;> simp [ofInt, mul, bar, P1, P4] <;> ring

/-! ## Reduction to a divisor -/

def red (h : k ∣ q) (x : Pair q) : Pair k :=
  (ZMod.castHom h (ZMod k) x.1, ZMod.castHom h (ZMod k) x.2)

@[simp] theorem red_self (x : Pair q) : red (dvd_refl q) x = x := by
  simp only [red, ZMod.castHom_self, RingHom.id_apply]

theorem red_red (g : l ∣ k) (h : k ∣ q) (x : Pair q) :
    red g (red h x) = red (g.trans h) x := by
  simp only [red, ← RingHom.comp_apply, ZMod.castHom_comp]

@[simp] theorem red_one (h : k ∣ q) : red h (1, 0) = (1, 0) := by
  simp only [red, map_one, map_zero]

@[simp] theorem red_zero (h : k ∣ q) : red h 0 = 0 := by
  apply Prod.ext <;> simp only [red, Prod.fst_zero, Prod.snd_zero, map_zero]

@[simp] theorem red_natCast (h : k ∣ q) (a b : ℕ) : red h (a, b) = (↑a, ↑b) := by
  simp only [red, map_natCast]

@[simp] theorem red_intCast (h : k ∣ q) (a b : ℤ) : red h (a, b) = (↑a, ↑b) := by
  simp only [red, map_intCast]

@[simp] theorem red_ofInt (h : k ∣ q) (x : ZZ) : red h (ofInt q x) = ofInt k x :=
  red_intCast h x.1 x.2

theorem red_add (h : k ∣ q) (x y : Pair q) : red h (x + y) = red h x + red h y := by
  apply Prod.ext <;> simp only [red, Prod.fst_add, Prod.snd_add, map_add]

theorem red_sub (h : k ∣ q) (x y : Pair q) : red h (x - y) = red h x - red h y := by
  apply Prod.ext <;> simp only [red, Prod.fst_sub, Prod.snd_sub, map_sub]

theorem red_mul (h : k ∣ q) (x y : Pair q) : red h (mul x y) = mul (red h x) (red h y) := by
  simp only [red, mul, map_add, map_sub, map_mul]

theorem red_bar (h : k ∣ q) (x : Pair q) : red h (bar x) = bar (red h x) := by
  simp only [red, bar, map_neg]

theorem normSq_red (h : k ∣ q) (x : Pair q) :
    normSq (red h x) = ZMod.castHom h (ZMod k) (normSq x) := by
  simp only [red, normSq, map_pow, map_add]

theorem IsU.red (hx : IsU x) (h : k ∣ q) : IsU (red h x) := by
  rw [isU_iff, normSq_red]
  exact ((isU_iff x).mp hx).map _

theorem red_inv (h : k ∣ q) (hx : IsU x) : red h (inv x) = inv (red h x) := by
  symm
  apply inv_eq_of_mul_eq_one (hx.red h)
  rw [← red_mul, mul_inv hx, red_one]

theorem red_ratio (h : k ∣ q) (ht : IsU t) : red h (ratio t) = ratio (red h t) := by
  rw [ratio, red_mul, red_inv h ht.bar, red_bar, ratio]

theorem red_mul_ratio (h : k ∣ q) (ht : IsU t) (x : Pair q) :
    red h (mul x (ratio t)) = mul (red h x) (ratio (red h t)) := by
  rw [red_mul, red_ratio h ht]

theorem red_surjective (h : k ∣ q) : Function.Surjective (red h) := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := ZMod.castHom_surjective h a
  obtain ⟨y, rfl⟩ := ZMod.castHom_surjective h b
  exact ⟨(x, y), rfl⟩

/-! ## Local criterion and simultaneous lifting -/

theorem isU_prime_iff (hp : q.Prime) (x : Pair q) : IsU x ↔ normSq x ≠ 0 := by
  have : Fact q.Prime := ⟨hp⟩
  rw [isU_iff, isUnit_iff_ne_zero]

theorem isU_iff_forall_prime [NeZero q] (x : Pair q) :
    IsU x ↔ ∀ p : ℕ, p.Prime → ∀ hpq : p ∣ q, IsU (red hpq x) := by
  refine ⟨fun hx _ _ hpq => hx.red hpq, fun h => ?_⟩
  rw [isU_iff, ← ZMod.natCast_zmod_val (normSq x), ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpx hpq
  have hu := h p hp hpq
  rw [isU_iff, normSq_red, ← ZMod.natCast_zmod_val (normSq x), map_natCast,
    ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd] at hu
  exact hu hpx

theorem isU_iff_primeFactors [NeZero q] (x : Pair q) :
    IsU x ↔ ∀ p, ∀ hp : p ∈ q.primeFactors,
      normSq (red (Nat.dvd_of_mem_primeFactors hp) x) ≠ 0 := by
  rw [isU_iff_forall_prime]
  constructor
  · intro h p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact (isU_prime_iff hpr _).mp (h p hpr _)
  · intro h p hp hpq
    exact (isU_prime_iff hp _).mpr (h p (Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩))

theorem isU_ofInt_iff (q : ℕ) [NeZero q] (x : ZZ) :
    IsU (ofInt q x) ↔ ∀ p ∈ q.primeFactors, ¬ (p : ℤ) ∣ pyU x := by
  simp only [isU_iff_primeFactors, red_ofInt, normSq_ofInt, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Two simultaneous, independent residue conditions on pairs. -/
theorem red_crt_surjective [NeZero k] [NeZero l] (hk : k ∣ q) (hl : l ∣ q)
    (co : k.Coprime l) : Function.Surjective (fun x : Pair q => (red hk x, red hl x)) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha, ha'⟩ := Nat.chineseRemainder co x.1.val y.1.val
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder co x.2.val y.2.val
  refine ⟨(a, b), ?_⟩
  simp only [red_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha',
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb', ZMod.natCast_zmod_val]

/-- Lift a unit mod `k` to a unit mod `q` by prescribing `(1,0)` at all new primes.
There is no squarefreeness hypothesis on either modulus. -/
theorem exists_isU_red [NeZero q] [NeZero k] (h : k ∣ q) {y : Pair k} (hy : IsU y) :
    ∃ x : Pair q, IsU x ∧ red h x = y := by
  let s := q.primeFactors.filter (fun p => ¬ p ∣ k)
  let m := ∏ p ∈ s, p
  have hm : m ∣ q :=
    (prod_dvd_prod_of_subset s q.primeFactors id (filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd q)
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hm⟩
  have co : k.Coprime m := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors h1).coprime_iff_not_dvd.mpr h2).symm
  obtain ⟨x, hx⟩ := red_crt_surjective h hm co (y, (1, 0))
  obtain ⟨hk, h1⟩ := Prod.mk.inj hx
  refine ⟨x, (isU_iff_forall_prime x).mpr ?_, hk⟩
  intro p hp hpq
  by_cases hpk : p ∣ k
  · rw [← red_red hpk h, hk]
    exact hy.red hpk
  · have hps : p ∈ s := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩, hpk⟩
    have hpm : p ∣ m := dvd_prod_of_mem id hps
    rw [← red_red hpm hm, h1, red_one]
    exact isU_one

theorem red_mem_units [NeZero q] [NeZero k] (h : k ∣ q) (hx : x ∈ units q) :
    red h x ∈ units k := mem_units.mpr ((mem_units.mp hx).red h)

theorem red_units_surjective [NeZero q] [NeZero k] (h : k ∣ q) :
    Set.SurjOn (red h) (units q) (units k) := by
  intro y hy
  obtain ⟨x, hx, he⟩ := exists_isU_red h (mem_units.mp hy)
  exact ⟨x, mem_units.mpr hx, he⟩

theorem image_red_units [NeZero q] [NeZero k] (h : k ∣ q) :
    (units q).image (red h) = units k := by
  ext y
  rw [mem_image]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ red_mem_units h hx, fun hy => red_units_surjective h hy⟩

/-! ## Uniform fibers, on units by multiplication and on all pairs by translation -/

private theorem sum_comp_of_fibers {α β A : Type*} [DecidableEq β] [AddCommMonoid A]
    {s : Finset α} {t : Finset β} {f : α → β} {n : ℕ}
    (hmap : ∀ x ∈ s, f x ∈ t) (hfib : ∀ y ∈ t, (s.filter fun x => f x = y).card = n)
    (F : β → A) : (∑ x ∈ s, F (f x)) = n • ∑ y ∈ t, F y := by
  rw [← sum_fiberwise_of_maps_to' hmap F, smul_sum]
  exact sum_congr rfl fun y hy => by rw [sum_const, hfib y hy]

private theorem div_of_nsmul {K : Type*} [Field K] [CharZero K] {a b n : ℕ} {x y : K}
    (ha : 0 < a) (hc : a = n * b) (he : x = n • y) : x / a = y / b := by
  have hn : n ≠ 0 := fun h => (Nat.ne_of_gt ha) (by rw [hc, h, Nat.zero_mul])
  rw [he, nsmul_eq_mul, hc, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn)]

variable [NeZero q] [NeZero k]

theorem card_units_red_fiber (h : k ∣ q) {a b : Pair k} (ha : IsU a) (hb : IsU b) :
    ((units q).filter fun x => red h x = a).card =
    ((units q).filter fun x => red h x = b).card := by
  obtain ⟨u, hu, he⟩ := exists_isU_red h (hb.mul ha.inv)
  have e : mul (red h u) a = b := by rw [he, mul_assoc, inv_mul ha, mul_one]
  refine card_equiv (mulLeft hu) fun x => ?_
  rw [mem_filter, mem_filter, mulLeft_apply, mem_units, mem_units, isU_mul_iff,
    and_iff_right hu, red_mul, ← e, (mul_left_bijective (hu.red h)).1.eq_iff]

omit [NeZero k] in
theorem card_red_fiber (h : k ∣ q) (a b : Pair k) :
    (univ.filter fun x : Pair q => red h x = a).card =
    (univ.filter fun x : Pair q => red h x = b).card := by
  obtain ⟨u, hu⟩ := red_surjective h (b - a)
  have e : red h u + a = b := by rw [hu, sub_add_cancel]
  refine card_equiv (Equiv.addLeft u) fun x => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addLeft, red_add, ← e, add_right_inj]

theorem sum_units_red {A : Type*} [AddCommMonoid A] (h : k ∣ q) {a : Pair k} (ha : IsU a)
    (F : Pair k → A) : (∑ x ∈ units q, F (red h x)) =
    ((units q).filter fun x => red h x = a).card • ∑ y ∈ units k, F y :=
  sum_comp_of_fibers (fun _ hx => red_mem_units h hx)
    (fun _ hy => card_units_red_fiber h (mem_units.mp hy) ha) F

theorem card_units_eq_fiber_mul (h : k ∣ q) {a : Pair k} (ha : IsU a) :
    (units q).card = ((units q).filter fun x => red h x = a).card * (units k).card := by
  simpa using sum_units_red h ha (fun _ => (1 : ℕ))

theorem card_pair (q : ℕ) [NeZero q] : Fintype.card (Pair q) = q ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, pow_two]

theorem card_red_fiber_eq (h : k ∣ q) (a : Pair k) :
    (univ.filter fun x : Pair q => red h x = a).card = (q / k) ^ 2 := by
  have hc : q ^ 2 = (univ.filter fun x : Pair q => red h x = a).card * k ^ 2 := by
    simpa [pow_two] using sum_comp_of_fibers (s := univ) (t := univ) (f := red h)
      (fun _ _ => mem_univ _) (fun y _ => card_red_fiber h y a) (fun _ => (1 : ℕ))
  apply Nat.eq_of_mul_eq_mul_right (m := k ^ 2) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _)
  rw [← hc, ← mul_pow, Nat.div_mul_cancel h]

theorem sum_red {A : Type*} [AddCommMonoid A] (h : k ∣ q) (F : Pair k → A) :
    (∑ x : Pair q, F (red h x)) = (q / k) ^ 2 • ∑ y : Pair k, F y :=
  sum_comp_of_fibers (fun _ _ => mem_univ _) (fun y _ => card_red_fiber_eq h y) F

/-! ## Normalized averages, in particular for complex-valued functions -/

variable {K : Type*} [Field K] [CharZero K]

@[simp] theorem avgUnits_const (q : ℕ) [NeZero q] (z : K) : avgUnits q (fun _ => z) = z := by
  rw [avgUnits, sum_const, nsmul_eq_mul, _root_.mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (card_units_pos q).ne')]

@[simp] theorem avgPairs_const (q : ℕ) [NeZero q] (z : K) : avgPairs q (fun _ => z) = z := by
  rw [avgPairs, sum_const, card_univ, card_pair, nsmul_eq_mul, Nat.cast_pow, _root_.mul_comm,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))]

theorem sum_units_red_div_card (h : k ∣ q) (F : Pair k → K) :
    (∑ x ∈ units q, F (red h x)) / (units q).card = (∑ y ∈ units k, F y) / (units k).card :=
  div_of_nsmul (card_units_pos q) (card_units_eq_fiber_mul h isU_one) (sum_units_red h isU_one F)

theorem avgUnits_red (h : k ∣ q) (F : Pair k → K) :
    avgUnits q (fun x => F (red h x)) = avgUnits k F := sum_units_red_div_card h F

theorem sum_red_div_sq (h : k ∣ q) (F : Pair k → K) :
    (∑ x : Pair q, F (red h x)) / (q : K) ^ 2 = (∑ y : Pair k, F y) / (k : K) ^ 2 := by
  rw [← Nat.cast_pow, ← Nat.cast_pow]
  refine div_of_nsmul (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _) ?_ (sum_red h F)
  rw [← mul_pow, Nat.div_mul_cancel h]

theorem sum_red_div_card (h : k ∣ q) (F : Pair k → K) :
    (∑ x : Pair q, F (red h x)) / Fintype.card (Pair q) =
    (∑ y : Pair k, F y) / Fintype.card (Pair k) := by
  rw [card_pair, card_pair, Nat.cast_pow, Nat.cast_pow, sum_red_div_sq h]

theorem avgPairs_red (h : k ∣ q) (F : Pair k → K) :
    avgPairs q (fun x => F (red h x)) = avgPairs k F := sum_red_div_sq h F

omit [CharZero K] in
theorem avgUnits_congr {F G : Pair q → K} (he : ∀ t, IsU t → F t = G t) :
    avgUnits q F = avgUnits q G := by
  unfold avgUnits
  exact congrArg (fun z : K => z / (units q).card)
    (sum_congr rfl fun t ht => he t (mem_units.mp ht))

theorem avgUnits_red_ratio (h : k ∣ q) (F : Pair k → K) :
    avgUnits q (fun t => F (red h (ratio t))) = avgUnits k (fun u => F (ratio u)) := by
  refine Eq.trans ?_ (avgUnits_red h (fun u => F (ratio u)))
  exact avgUnits_congr fun _ ht => congrArg F (red_ratio h ht)

/-- The modular rotation average is consistent under enlarging the modulus. -/
theorem avgUnits_red_mul_ratio (h : k ∣ q) (x : Pair q) (F : Pair k → K) :
    avgUnits q (fun t => F (red h (mul x (ratio t)))) =
    avgUnits k (fun u => F (mul (red h x) (ratio u))) := by
  simp_rw [red_mul]
  exact avgUnits_red_ratio h (fun z => F (mul (red h x) z))

theorem avgUnits_red_ratio_mul (h : k ∣ q) (x : Pair q) (F : Pair k → K) :
    avgUnits q (fun t => F (red h (mul (ratio t) x))) =
    avgUnits k (fun u => F (mul (ratio u) (red h x))) := by
  simp_rw [red_mul]
  exact avgUnits_red_ratio h (fun z => F (mul z (red h x)))

end E773.GU
