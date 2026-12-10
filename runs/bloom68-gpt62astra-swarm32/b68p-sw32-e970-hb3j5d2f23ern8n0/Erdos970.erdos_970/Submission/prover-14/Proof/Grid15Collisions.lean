import FormalConjecturesUtil

/-!
# Prime collisions on a finite product grid

For distinct integer values, only prime divisors of their nonzero difference
can cause a collision. Equal values are counted with their full multiplicity.
-/

namespace Grid15

open Finset

/-- The number of distinct prime divisors is at most the floor of the base-two logarithm. -/
theorem primeFactors_card_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- A distinct pair of bounded natural numbers collides at few prime moduli. -/
theorem prime_collision_count_le (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime)
    {a b Mmax : ℕ} (ha : a ≤ Mmax) (hb : b ≤ Mmax) (hne : a ≠ b) :
    (∑ s ∈ S, if a % s = b % s then (1 : ℕ) else 0) ≤ Nat.log 2 (2 * Mmax) := by
  let d := (a - b) + (b - a)
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hdM : d ≤ 2 * Mmax := by dsimp [d]; omega
  rw [sum_boole, Nat.cast_id]
  refine (card_le_card (t := d.primeFactors) ?_).trans
    ((primeFactors_card_le_log d).trans (Nat.log_mono_right hdM))
  intro s hs
  obtain ⟨hsS, he⟩ := mem_filter.mp hs
  have h : a ≡ b [MOD s] := he
  exact Nat.mem_primeFactors.mpr ⟨hS s hsS, dvd_add h.symm.dvd' h.dvd', hd⟩

/-- Collision count over ordered pairs. The positivity of the entries `m i`
is not needed; `hm` is just their common upper bound. `hH` bounds the size of
every equality fiber, including repetitions at different indices. -/
theorem grid_collision_bound {I : Type*} [Fintype I] (S : Finset ℕ)
    (hS : ∀ s ∈ S, s.Prime) (m : I → ℕ) {Mmax H : ℕ} (hm : ∀ i, m i ≤ Mmax)
    (hH : ∀ n, (univ.filter fun i => m i = n).card ≤ H) :
    (∑ s ∈ S, ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℕ) else 0) ≤
      Fintype.card I ^ 2 * Nat.log 2 (2 * Mmax) + S.card * Fintype.card I * H := by
  let L := Nat.log 2 (2 * Mmax)
  have hpair (i j : I) : (∑ s ∈ S, if m i % s = m j % s then (1 : ℕ) else 0) ≤
      L + S.card * (if m j = m i then 1 else 0) := by
    by_cases he : m j = m i
    · simp [he]
    · simpa only [if_neg he, mul_zero, add_zero] using
        prime_collision_count_le S hS (hm i) (hm j) (Ne.symm he)
  calc
    _ = ∑ i : I, ∑ j : I, ∑ s ∈ S, if m i % s = m j % s then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ _i : I, (Fintype.card I * L + S.card * H) := by
      apply sum_le_sum
      intro i _
      refine (sum_le_sum (fun j _ => hpair i j)).trans ?_
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        sum_boole, Nat.cast_id]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hH (m i))) _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, L]; ring

/-- Real-indicator version, with the same integer logarithm. -/
theorem grid_collision_bound_real {I : Type*} [Fintype I] (S : Finset ℕ)
    (hS : ∀ s ∈ S, s.Prime) (m : I → ℕ) {Mmax H : ℕ} (hm : ∀ i, m i ≤ Mmax)
    (hH : ∀ n, (univ.filter fun i => m i = n).card ≤ H) :
    (∑ s ∈ S, ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0) ≤
      (Fintype.card I : ℝ) ^ 2 * Nat.log 2 (2 * Mmax) + S.card * (Fintype.card I : ℝ) * H := by
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ)).mpr (grid_collision_bound S hS m hm hH)

section Products

variable {A : Type*} [Fintype A] {α : A → Type*}

/-- The integer attached to a grid tuple, including its fixed cofactor. -/
def gridProduct (j : ℕ) (p : ∀ a, α a → ℕ) (x : ∀ a, α a) : ℕ :=
  j * ∏ a, p a (x a)

theorem gridProduct_pos {j : ℕ} (hj : 0 < j) (p : ∀ a, α a → ℕ)
    (x : ∀ a, α a) (hp : ∀ a, (p a (x a)).Prime) : 0 < gridProduct j p x :=
  Nat.mul_pos hj (prod_pos fun a _ => (hp a).pos)

/-- On any finite set of grid tuples, the fiber of `n` injects into the box
of `n`'s prime factors. The labels need only be prime on the selected tuples.
Axes may overlap; only injectivity *within* each axis is required. The factor
`j` need not be prime or coprime to the axes. -/
theorem grid_product_multiplicity_le_primeFactors (B : Finset (∀ a, α a))
    {j : ℕ} (hj : 0 < j) (p : ∀ a, α a → ℕ) (hp : ∀ x ∈ B, ∀ a, (p a (x a)).Prime)
    (hinj : ∀ a, Function.Injective (p a)) (n : ℕ) :
    (B.filter fun x => gridProduct j p x = n).card ≤ n.primeFactors.card ^ Fintype.card A := by
  classical
  let f (x : ∀ a, α a) (a : A) := p a (x a)
  calc
    _ ≤ (Fintype.piFinset fun _ : A => n.primeFactors).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        obtain ⟨hxB, he⟩ := mem_filter.mp hx
        have hprime := hp x hxB
        apply Fintype.mem_piFinset.mpr
        intro a
        rw [← he]
        exact Nat.mem_primeFactors.mpr ⟨hprime a,
          dvd_mul_of_dvd_right (dvd_prod_of_mem (f x) (mem_univ a)) j, (gridProduct_pos hj p x hprime).ne'⟩
      · intro x _ y _ he
        exact funext fun a => hinj a (congrFun he a)
    _ = _ := by simp

/-- A uniform multiplicity bound for all natural values, even if the grid
is empty or the value is not represented. `B` can be the entire product,
a `Fintype.piFinset` of sampled axes, or any finite subset of tuples. -/
theorem grid_product_multiplicity (B : Finset (∀ a, α a)) {j : ℕ} (hj : 0 < j)
    (p : ∀ a, α a → ℕ) (hp : ∀ x ∈ B, ∀ a, (p a (x a)).Prime)
    (hinj : ∀ a, Function.Injective (p a)) {Mmax : ℕ}
    (hm : ∀ x ∈ B, gridProduct j p x ≤ Mmax) (n : ℕ) :
    (B.filter fun x => gridProduct j p x = n).card ≤ Nat.log 2 (2 * Mmax) ^ Fintype.card A := by
  by_cases hn : n ≤ Mmax
  · exact (grid_product_multiplicity_le_primeFactors B hj p hp hinj n).trans
      (Nat.pow_le_pow_left ((primeFactors_card_le_log n).trans (Nat.log_mono_right (by omega))) _)
  · have hempty : (B.filter fun x => gridProduct j p x = n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxB, he⟩ := mem_filter.mp hx
      exact hn (he ▸ hm x hxB)
    simp [hempty]

/-- The sampling interface: `G a` is a finset of natural primes and tuples
are exactly the members of `Fintype.piFinset G`. -/
theorem prime_finset_grid_multiplicity [DecidableEq A] (G : A → Finset ℕ)
    (hG : ∀ a t, t ∈ G a → t.Prime) {j Mmax : ℕ} (hj : 0 < j)
    (hm : ∀ x ∈ Fintype.piFinset G, j * (∏ a, x a) ≤ Mmax) (n : ℕ) :
    ((Fintype.piFinset G).filter fun x => j * (∏ a, x a) = n).card ≤
      Nat.log 2 (2 * Mmax) ^ Fintype.card A :=
  grid_product_multiplicity (Fintype.piFinset G) hj (fun _ => id)
    (fun x hx a => hG a (x a) (Fintype.mem_piFinset.mp hx a))
    (fun _ => Function.injective_id) hm n

/-- The collision bound with `H` discharged for a full product of finite,
injectively prime-labeled axes. Use a prime finset's subtype as an axis. -/
theorem grid_product_collision_bound [DecidableEq A] [∀ a, Fintype (α a)]
    (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime) {j : ℕ} (hj : 0 < j) (p : ∀ a, α a → ℕ)
    (hp : ∀ a t, (p a t).Prime) (hinj : ∀ a, Function.Injective (p a))
    {Mmax : ℕ} (hm : ∀ x, gridProduct j p x ≤ Mmax) :
    (∑ s ∈ S, ∑ x : (∀ a, α a), ∑ y : (∀ a, α a),
        if gridProduct j p x % s = gridProduct j p y % s then (1 : ℕ) else 0) ≤
      Fintype.card (∀ a, α a) ^ 2 * Nat.log 2 (2 * Mmax) +
        S.card * Fintype.card (∀ a, α a) * Nat.log 2 (2 * Mmax) ^ Fintype.card A :=
  grid_collision_bound S hS (gridProduct j p) hm
    (grid_product_multiplicity univ hj p (fun x _ a => hp a (x a)) hinj (fun x _ => hm x))

/-- Product-grid collision estimate with real indicators and no multiplicity hypothesis. -/
theorem grid_product_collision_bound_real [DecidableEq A] [∀ a, Fintype (α a)]
    (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime) {j : ℕ} (hj : 0 < j) (p : ∀ a, α a → ℕ)
    (hp : ∀ a t, (p a t).Prime) (hinj : ∀ a, Function.Injective (p a))
    {Mmax : ℕ} (hm : ∀ x, gridProduct j p x ≤ Mmax) :
    (∑ s ∈ S, ∑ x : (∀ a, α a), ∑ y : (∀ a, α a),
        if gridProduct j p x % s = gridProduct j p y % s then (1 : ℝ) else 0) ≤
      (Fintype.card (∀ a, α a) : ℝ) ^ 2 * Nat.log 2 (2 * Mmax) +
        S.card * (Fintype.card (∀ a, α a) : ℝ) * (Nat.log 2 (2 * Mmax) : ℝ) ^ Fintype.card A := by
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ)).mpr (grid_product_collision_bound S hS hj p hp hinj hm)

end Products

end Grid15
