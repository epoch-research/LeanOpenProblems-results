import Mathlib

/-!
# Divisor weights for rough integers

`divWeight c n = c ^ Ω(n) / n` is used to control the incidence of a divisor
of a product. Its Dirichlet convolution satisfies a useful binomial bound.
-/

namespace Erdos1057
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- All prime factors of the positive integer `n` exceed `T`. -/
def Rough (T n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → T < p

namespace Rough
variable {T m n : ℕ}

lemma one (T : ℕ) : Rough T 1 :=
  ⟨Nat.zero_lt_one, fun _ hp h => (hp.not_dvd_one h).elim⟩

lemma pos (h : Rough T n) : 0 < n := h.1

lemma of_dvd (h : Rough T n) (hdiv : m ∣ n) : Rough T m :=
  ⟨Nat.pos_of_dvd_of_pos hdiv h.1, fun p hp hd => h.2 p hp (hd.trans hdiv)⟩

lemma mul (hm : Rough T m) (hn : Rough T n) : Rough T (m * n) := by
  refine ⟨Nat.mul_pos hm.1 hn.1, fun p hp hd => ?_⟩
  exact (hp.dvd_mul.mp hd).elim (hm.2 p hp) (hn.2 p hp)

lemma prod {ι : Type*} {S : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ S, Rough T (f i)) :
    Rough T (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one T
  | @insert x S hx ih =>
    rw [prod_insert hx]
    exact (h _ (mem_insert_self ..)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

lemma lt (h : Rough T n) (hn : n ≠ 1) : T < n := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  exact (h.2 p hp hd).trans_le (Nat.le_of_dvd h.1 hd)

lemma pow_cardFactors_le (h : Rough T n) : T ^ Ω n ≤ n := by
  simpa only [cardFactors_apply, Nat.prod_primeFactorsList h.1.ne'] using
    List.pow_card_le_prod n.primeFactorsList T (fun p hp => by
      obtain ⟨hp, hd⟩ := (Nat.mem_primeFactorsList h.1.ne').mp hp
      exact (h.2 p hp hd).le)

end Rough

/-- A multiplicative majorant for probabilities of divisibility. -/
noncomputable def divWeight (c n : ℕ) : ℝ := (c : ℝ) ^ Ω n / n

lemma divWeight_nonneg (c n : ℕ) : 0 ≤ divWeight c n := by
  unfold divWeight
  positivity

@[simp] lemma divWeight_one (c : ℕ) : divWeight c 1 = 1 := by simp [divWeight]

lemma divWeight_prime (c : ℕ) {p : ℕ} (hp : p.Prime) : divWeight c p = (c : ℝ) / p := by
  simp [divWeight, cardFactors_apply_prime hp]

@[gcongr] lemma divWeight_mono {c d n : ℕ} (h : c ≤ d) : divWeight c n ≤ divWeight d n := by
  unfold divWeight
  gcongr

lemma divWeight_mul (c m n : ℕ) : divWeight c (m * n) = divWeight c m * divWeight c n := by
  by_cases hm : m = 0
  · simp [hm, divWeight]
  by_cases hn : n = 0
  · simp [hn, divWeight]
  simp only [divWeight, cardFactors_mul hm hn, pow_add, Nat.cast_mul, div_mul_div_comm]

/-- The number of ways to distribute each prime among two groups is bounded
by the number of ways to do it with all prime factors distinguished. -/
theorem divWeight_conv (a b n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, divWeight a d.1 * divWeight b d.2) ≤ divWeight (a+b) n := by
  let w := fun d : ℕ × ℕ => divWeight a d.1 * divWeight b d.2
  have hw (d : ℕ × ℕ) : 0 ≤ w d :=
    mul_nonneg (divWeight_nonneg ..) (divWeight_nonneg ..)
  change ∑ d ∈ n.divisorsAntidiagonal, w d ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0, divWeight]
    by_cases h1 : n = 1
    · simp [h1, w]
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
    have hind := ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm)
    let f := fun d : ℕ × ℕ => (p * d.1, d.2)
    let g := fun d : ℕ × ℕ => (d.1, p * d.2)
    have hf : Function.Injective f := fun x y h => Prod.ext
      (Nat.mul_left_cancel hp.pos (congrArg Prod.fst h)) (show (f x).2 = (f y).2 from congrArg Prod.snd h)
    have hg : Function.Injective g := fun x y h => Prod.ext
      (show (g x).1 = (g y).1 from congrArg Prod.fst h) (Nat.mul_left_cancel hp.pos (congrArg Prod.snd h))
    let S := m.divisorsAntidiagonal
    have hcover : (p * m).divisorsAntidiagonal ⊆ S.image f ∪ S.image g := by
      rintro ⟨x,y⟩ hxy
      have e : x * y = p * m := (Nat.mem_divisorsAntidiagonal.mp hxy).1
      rcases hp.dvd_mul.mp (show p ∣ x * y from ⟨m, e⟩) with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [mul_assoc] at e
        exact mem_union_left _ (mem_image.mpr ⟨(k,y), Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.mul_left_cancel hp.pos e, hm.ne'⟩, rfl⟩)
      · rw [mul_left_comm] at e
        exact mem_union_right _ (mem_image.mpr ⟨(x,k), Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.mul_left_cancel hp.pos e, hm.ne'⟩, rfl⟩)
    calc
      _ ≤ ∑ d ∈ S.image f ∪ S.image g, w d :=
        sum_le_sum_of_subset_of_nonneg hcover (fun d _ _ => hw d)
      _ ≤ (∑ d ∈ S.image f, w d) + ∑ d ∈ S.image g, w d := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun d _ => hw d)
      _ = divWeight (a+b) p * ∑ d ∈ S, w d := by
        rw [sum_image hf.injOn, sum_image hg.injOn, ← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro d _
        simp only [f,g,w,divWeight_mul, divWeight_prime _ hp, Nat.cast_add]
        ring
      _ ≤ divWeight (a+b) (p*m) := by
        rw [divWeight_mul]
        exact mul_le_mul_of_nonneg_left hind (divWeight_nonneg ..)

/-- The part left over after taking out the common divisor with `L`. -/
def remainderPart (L Q : ℕ) : ℕ := (Q-1) / Nat.gcd (Q-1) L

lemma remainderPart_dvd (L Q : ℕ) : remainderPart L Q ∣ Q-1 :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

lemma dvd_mul_remainderPart (L Q : ℕ) : Q-1 ∣ L * remainderPart L Q := by
  have h : Nat.gcd (Q-1) L * remainderPart L Q = Q-1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  exact h ▸ (mul_dvd_mul_right (Nat.gcd_dvd_right (Q-1) L) (remainderPart L Q))

/-- On `P`, a character with a specified part of its conductor is close on
average to a constant phase. -/
def NearPhase (P : Finset ℕ) (L f : ℕ) (e : ℝ) : Prop :=
  (∀ p ∈ P, p.Coprime (L*f)) ∧
    ∃ χ : DirichletCharacter ℂ (L*f), f ∣ χ.conductor ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∑ p ∈ P, ‖χ p - z‖ ≤ e * P.card

end Erdos1057
