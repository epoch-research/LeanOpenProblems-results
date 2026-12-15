import Submission.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite larger sieve

We count ordered pairs that coincide modulo a prime, with weight `log p`.
The loss from the diagonal is bounded separately; the off-diagonal follows
by factoring the difference of the two entries.
-/

namespace Erdos431

open Real Finset

noncomputable section

/-- Residues occupied in a finite sample. -/
def residues (U : Finset ℕ) (p : ℕ) := U.image fun u : ℕ ↦ (u : ZMod p)

/-- Number of pairs with a common residue. -/
def collisions (U : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, if (v : ZMod p) = u then 1 else 0

theorem residues_pos {U : Finset ℕ} (h : U.Nonempty) (p : ℕ) : 0 < #(residues U p) :=
  card_pos.mpr (h.image _)

theorem collisions_formula (U : Finset ℕ) (p : ℕ) :
    collisions U p = ∑ x ∈ residues U p, (#(U.filter fun u : ℕ ↦ (u : ZMod p) = x) : ℝ)^2 := by
  let f : ℕ → ZMod p := fun u ↦ u
  have h (u : ℕ) (hu : u ∈ U) : f u ∈ residues U p := mem_image_of_mem _ hu
  unfold collisions
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro x hx
  calc
    _ = ∑ _u ∈ U.filter (fun u ↦ f u = x), ∑ v ∈ U, if f v = x then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun u hu ↦ ?_
      rw [← (mem_filter.mp hu).2]
    _ = _ := by simp [sq, f]

theorem collisions_lower (U : Finset ℕ) (p : ℕ) :
    (#U : ℝ)^2 ≤ #(residues U p) * collisions U p := by
  let f : ℕ → ZMod p := fun u ↦ u
  let g (x : ZMod p) : ℝ := #{u ∈ U | f u = x}
  have h : ∑ x ∈ residues U p, g x = #U := by
    have h0 : Set.MapsTo f (U : Set ℕ) (residues U p) := fun _ hu ↦ mem_image_of_mem _ hu
    unfold g
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise h0]
  have hcs := sum_mul_sq_le_sq_mul_sq (residues U p) (fun _ ↦ (1 : ℝ)) g
  rw [collisions_formula]
  simpa only [one_mul, h, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcs

private theorem log_divisor_sum {n X : ℕ} (hn : n ≠ 0) (hle : n ≤ X)
    (P : Finset ℕ) (hp : P ⊆ n.primeFactors) :
    ∑ p ∈ P, log p ≤ log X := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, log p := by
      refine sum_le_sum_of_subset_of_nonneg hp (fun p h _ ↦ log_nonneg ?_)
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le
    _ = log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
      exact (log_prod (fun p h ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)).symm
    _ ≤ log X := by
      rw [← Nat.cast_prod (R := ℝ) (fun p ↦ p)]
      have hdiv := Nat.prod_primeFactors_dvd n
      apply log_le_log
      · exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hdiv)
      · exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv).trans hle

private theorem pair_upper {X : ℕ} (hX : 0 < X) (Q : ℕ) {u v : ℕ} (hu : u ≤ X) (hv : v ≤ X) :
    ∑ p ∈ Q.primesLE, log p * (if (v : ZMod p) = u then 1 else 0) ≤
      log X + (if v = u then log 4 * Q else 0) := by
  split_ifs with he
  · subst v
    simp only [if_true, mul_one, ← Chebyshev.theta_eq_sum_primesLE_log]
    exact le_add_of_nonneg_of_le (log_nonneg (by exact_mod_cast hX))
      (Chebyshev.theta_le_log4_mul_x (by positivity))
  · simp only [mul_ite, mul_one, mul_zero, add_zero, ← sum_filter]
    rcases lt_or_gt_of_ne he with h | h
    · refine log_divisor_sum (n := u - v) (by omega) (by omega) _ ?_
      intro p hp
      obtain ⟨hp, hm⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,
        (Nat.modEq_iff_dvd' h.le).mp ((ZMod.natCast_eq_natCast_iff ..).mp hm), by omega⟩
    · refine log_divisor_sum (n := v - u) (by omega) (by omega) _ ?_
      intro p hp
      obtain ⟨hp, hm⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,
        (Nat.modEq_iff_dvd' h.le).mp ((ZMod.natCast_eq_natCast_iff ..).mp hm.symm), by omega⟩

/-- A collision version of the larger sieve, before any use of Cauchy–Schwarz. -/
theorem collision_sieve {X : ℕ} (hX : 0 < X) (U : Finset ℕ) (hU : ∀ u ∈ U, u ≤ X) (Q : ℕ) :
    ∑ p ∈ Q.primesLE, log p * collisions U p ≤
      (#U : ℝ)^2 * log X + #U * (log 4 * Q) := by
  let f (u v p : ℕ) : ℝ := log p * (if (v : ZMod p) = u then 1 else 0)
  calc
    _ = ∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ Q.primesLE, f u v p := by
      simp only [collisions, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ u ∈ U, ∑ v ∈ U, (log X + (if v = u then log 4 * Q else 0)) :=
      sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦ pair_upper hX Q (hU u hu) (hU v hv)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
      simp [sq, mul_assoc]

/-- Gallagher's larger sieve in reciprocal form. -/
theorem larger_sieve {X : ℕ} (hX : 0 < X) (U : Finset ℕ) (hne : U.Nonempty)
    (hU : ∀ u ∈ U, u ≤ X) (Q : ℕ) :
    ∑ p ∈ Q.primesLE, log p / #(residues U p) ≤ log X + log 4 * Q / #U := by
  have hn : 0 < (#U : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ Q.primesLE, log p * collisions U p := by
      refine sum_le_sum fun p hp ↦ ?_
      rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr (residues_pos hne p)),
        mul_left_comm _ (log p)]
      exact mul_le_mul_of_nonneg_left (collisions_lower U p)
        (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
    _ ≤ _ := (collision_sieve hX U hU Q).trans (by field_simp; exact le_of_eq (by ring))

/-- The two sections together must fit into the residue classes of each small prime,
    with the second section negated. -/
theorem joint_residues {U V : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h : ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) :
    #(residues U p) + #(residues V p) ≤ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : Disjoint (residues U p) ((residues V p).image Neg.neg) := by
    refine disjoint_left.mpr ?_
    intro r hr hr'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    obtain ⟨s, hs, he⟩ := mem_image.mp hr'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    apply h u hu v hv
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← he, neg_add_cancel]
  rw [← card_image_of_injective (residues V p) neg_injective, ← card_union_of_disjoint hd]
  exact (card_le_univ _).trans (ZMod.card p).le

/-- Excess cost over two perfectly complementary half-systems. -/
def defect (U V : Finset ℕ) (p : ℕ) : ℝ :=
  let a : ℝ := #(residues U p)
  let b : ℝ := #(residues V p)
  ((a - b)^2 + (p - (a + b)) * (a + b)) / (a * b)

theorem defect_nonneg {U V : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h : ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) : 0 ≤ defect U V p := by
  have h₁ : 0 ≤ (p : ℝ) - (#(residues U p) + (#(residues V p) : ℝ)) :=
    sub_nonneg.mpr (by exact_mod_cast joint_residues hp h)
  unfold defect
  dsimp
  positivity

/-- Joint larger sieve, including the excess from the residue imbalance. -/
theorem joint_sieve {X : ℕ} (hX : 0 < X) (U V : Finset ℕ)
    (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : ∀ u ∈ U, u ≤ X) (hV : ∀ v ∈ V, v ≤ X) (Q : ℕ) :
    ∑ p ∈ Q.primesLE, log p / p * (4 + defect U V p) ≤
    2 * log X + log 4 * Q * (1 / #U + 1 / #V) := by
  have he (p : ℕ) (hp : p ∈ Q.primesLE) :
      log p / p * (4 + defect U V p) = log p / #(residues U p) + log p / #(residues V p) := by
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    have ha : 0 < (#(residues U p) : ℝ) := Nat.cast_pos.mpr (residues_pos hu p)
    have hb : 0 < (#(residues V p) : ℝ) := Nat.cast_pos.mpr (residues_pos hv p)
    unfold defect
    dsimp
    field_simp
    ring
  rw [sum_congr rfl he, sum_add_distrib]
  exact (add_le_add (larger_sieve hX U hu hU Q) (larger_sieve hX V hv hV Q)).trans
    (le_of_eq (by ring))

/-- For a hypothetical decomposition we may take any two sections whose sums exceed
    all the sieving primes. -/
theorem Decomposition.sieve {A B : Set ℕ} {k X Q : ℕ} (h : Decomposition A B k)
    (hX : 0 < X) (U V : Finset ℕ) (hu : U.Nonempty) (hv : V.Nonempty)
    (hU : ∀ u ∈ U, u ∈ A ∧ u ≤ X) (hV : ∀ v ∈ V, v ∈ B ∧ v ≤ X)
    (hmin : ∀ u ∈ U, ∀ v ∈ V, k ≤ u + v ∧ Q < u + v) :
    4 * ∑ p ∈ Q.primesLE, log p / p ≤
      2 * log X + log 4 * Q * (1 / #U + 1 / #V) := by
  refine le_trans ?_ (joint_sieve hX U V hu hv (fun u h ↦ (hU u h).2) (fun v h ↦ (hV v h).2) Q)
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpQ, hp⟩ := Nat.mem_primesLE.mp hp
  have hd := defect_nonneg (U := U) (V := V) hp fun u hu v hv ↦
    h.avoid (hU u hu).1 (hV v hv).1 hp.one_lt (hmin u hu v hv).1
      (hpQ.trans_lt (hmin u hu v hv).2)
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd)
    (div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (by positivity))

end
end Erdos431
