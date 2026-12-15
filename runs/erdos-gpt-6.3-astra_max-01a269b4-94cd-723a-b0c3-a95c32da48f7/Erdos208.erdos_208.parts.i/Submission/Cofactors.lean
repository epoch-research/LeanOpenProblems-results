import Submission.Reduction

/-!
# Counting the cofactors of large prime squares

For a fixed cofactor `m`, two different possible bases in the same
residue class modulo `8` yield numbers more than the interval length apart.
-/

open Finset Filter Asymptotics

namespace Erdos208

private lemma unique_base {X H p q m : ℕ} (hm : 0 < m) (hp : H / 16 < p)
    (hx : X < p * p * m) (hy : q * q * m ≤ X + H) (he : p % 8 = q % 8) : q ≤ p := by
  by_contra! hlt
  have h8 := Nat.ModEq.add_le_of_lt (show p ≡ q [MOD 8] from he) hlt
  have hq : p * p + H < q * q := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul h8 h8)
    rw [show (p + 8) * (p + 8) = p * p + 16 * p + 64 by ring]
    omega
  have ha := Nat.mul_lt_mul_of_pos_right hq hm
  rw [add_mul] at ha
  have hb : H ≤ H * m := Nat.le_mul_of_pos_right H hm
  omega

/-- Uniform bound for numbers of the form `p^2 m` with `m ≤ M` and `p` large.
There is no primality requirement in this count. -/
theorem card_small_cofactors {X H M : ℕ} {S : Finset ℕ}
    (h : ∀ y ∈ S, X < y ∧ y ≤ X + H ∧
      ∃ p m : ℕ, H / 16 < p ∧ 0 < m ∧ m ≤ M ∧ y = p * p * m) :
    #S ≤ 8 * M := by
  have hw : ∀ y ∈ S, ∃ p m : ℕ, H / 16 < p ∧ 0 < m ∧ m ≤ M ∧ y = p * p * m :=
    fun y hy => (h y hy).2.2
  choose! p m hd using hw
  have hx (y : ℕ) (hy : y ∈ S) : X < p y * p y * m y ∧ p y * p y * m y ≤ X + H := by
    rw [← (hd y hy).2.2.2]
    exact ⟨(h y hy).1, (h y hy).2.1⟩
  have hbound (y z : ℕ) (hy : y ∈ S) (hz : z ∈ S) (he : p y % 8 = p z % 8)
      (hm : m y = m z) : p z ≤ p y :=
    unique_base (hd y hy).2.1 (hd y hy).1 (hx y hy).1 (hm.symm ▸ (hx z hz).2) he
  rw [← show #(range 8 ×ˢ Ioc 0 M) = 8 * M by simp]
  apply card_le_card_of_injOn (fun y => (p y % 8, m y))
  · intro y hy
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_Ioc.mpr ⟨(hd y hy).2.1, (hd y hy).2.2.1⟩⟩
  intro y hy z hz he
  obtain ⟨he', hm⟩ := Prod.mk.inj he
  have hp := le_antisymm (hbound y z hy hz he' hm) (hbound z y hz hy he'.symm hm.symm)
  exact (hd y hy).2.2.2.trans (by rw [hm, ← hp, ← (hd z hz).2.2.2])

/-- Hits for which both the prime and cofactor are at least a fixed fraction of `H`. -/
noncomputable def largePairs (X H : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (X + H)).filter fun y => ∃ p m : ℕ, p.Prime ∧ H / 16 < p ∧ H / 128 < m ∧
    y = p * p * m

theorem mem_largePairs {X H y : ℕ} :
    y ∈ largePairs X H ↔ X < y ∧ y ≤ X + H ∧
      ∃ p m : ℕ, p.Prime ∧ H / 16 < p ∧ H / 128 < m ∧ y = p * p * m := by
  simp only [largePairs, mem_filter, mem_Ioc, and_assoc]

theorem le_largePairs {X H : ℕ} (h : ∀ y ∈ Ioc X (X + H), ¬ Squarefree y) :
    H ≤ 8 * #(largePairs X H) := by
  have hc : #(hits X H \ largePairs X H) ≤ 8 * (H / 128) := by
    apply card_small_cofactors (X := X) (H := H)
    intro y hy
    obtain ⟨hy, hno⟩ := mem_sdiff.mp hy
    obtain ⟨hxy, hyx, p, hp, hp', m, hm⟩ := mem_hits.mp hy
    refine ⟨hxy, hyx, p, m, hp', ?_, ?_, hm⟩
    · by_contra! h'
      rw [Nat.eq_zero_of_le_zero h', mul_zero] at hm
      omega
    · by_contra! h'
      exact hno (mem_largePairs.mpr ⟨hxy, hyx, p, m, hp, hp', h', hm⟩)
  have hcard := le_hits h
  have hdiff := card_le_card_sdiff_add_card (s := hits X H) (t := largePairs X H)
  omega

theorem gaps_of_few_largePairs
    (h : ∀ k : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ X ≤ H ^ k, 8 * #(largePairs X H) < H) :
    ∀ ε > (0 : ℝ),
      (fun n => (Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n : ℝ))
        =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨H₀, h₀⟩ := h k
  refine gap_bound_of_intervals (k := k) (C := 1) (H₀ := H₀) hε ?_ ?_
  · rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le
  intro H hH X hX
  rw [one_mul]
  by_contra! hg
  exact (h₀ H hH X hX).not_ge (le_largePairs hg)

/-- A test of the reduction: the elementary cube-root bound. -/
theorem cube_root_bound :
    (fun n => (Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n : ℝ))
      =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ) ^ (1 / 3 : ℝ)) := by
  refine gap_bound_of_intervals (k := 3) (C := 128) (H₀ := 2) (by norm_num) (by norm_num) ?_
  intro H hH X hX
  have hsmall : #(hits X (128 * H)) ≤ 8 * H := by
    apply card_small_cofactors (X := X) (H := 128 * H)
    intro y hy
    obtain ⟨hxy, hyx, p, _, hp, m, hm⟩ := mem_hits.mp hy
    have hpm : 8 * H < p := by omega
    have h1 : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
      omega
    refine ⟨hxy, hyx, p, m, hp, h1, ?_, hm⟩
    by_contra! h
    have hle := Nat.mul_le_mul (Nat.mul_le_mul hpm.le hpm.le) h.le
    have h2 : 4 ≤ H ^ 2 := Nat.pow_le_pow_left hH 2
    have h3 : 4 * H ≤ H ^ 3 := by simpa only [← pow_succ] using Nat.mul_le_mul_right H h2
    rw [show 8 * H * (8 * H) * H = 64 * H ^ 3 by ring] at hle
    omega
  apply sqfree_in_interval
  omega

end Erdos208
