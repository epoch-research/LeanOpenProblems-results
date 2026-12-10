import Submission.PowerCoefficients

/-!
# A finite coefficient reduction for AP products

For each length, the possible numerator and denominator vectors lie in an
explicit finite set independent of the power exponent.  The roots and AP
parameters remain unbounded.  The equivalence below does not assert that any
of these systems is insoluble.
-/

namespace Erdos672Valuation.PowerCoefficients

open Finset

/-- A finite set of coefficient pairs, independent of the exponent. -/
noncomputable def coefficientCandidates (k : ℕ) :
    Finset ((Fin k → ℕ) × (Fin k → ℕ)) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin k => (smallLCM k).divisors)).product
    (Fintype.piFinset (fun i : Fin k =>
      (i.val.factorial * (k - 1 - i.val).factorial).divisors))).filter
    (fun uv => (∀ i, Nat.Coprime (uv.1 i) (uv.2 i)) ∧
      (∏ i, uv.1 i) = (∏ i, uv.2 i) ∧ (∏ i, uv.1 i) ∣ (k - 1).factorial)

lemma mem_coefficientCandidates {k : ℕ} {U V : Fin k → ℕ} :
    (U, V) ∈ coefficientCandidates k ↔
      (∀ i, U i ∣ smallLCM k) ∧
      (∀ i, V i ∣ i.val.factorial * (k - 1 - i.val).factorial) ∧
      (∀ i, Nat.Coprime (U i) (V i)) ∧
      (∏ i, U i) = (∏ i, V i) ∧ (∏ i, U i) ∣ (k - 1).factorial := by
  classical
  simp [coefficientCandidates, Fintype.mem_piFinset, Nat.mem_divisors,
    (smallLCM_pos k).ne', Nat.factorial_ne_zero, and_assoc]

lemma candidate_pos {k : ℕ} {U V : Fin k → ℕ}
    (h : (U, V) ∈ coefficientCandidates k) (i : Fin k) : 0 < U i ∧ 0 < V i := by
  obtain ⟨hU, hV, _⟩ := mem_coefficientCandidates.mp h
  constructor
  · exact Nat.pos_of_dvd_of_pos (hU i) (smallLCM_pos k)
  · exact Nat.pos_of_dvd_of_pos (hV i)
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

/-- Multiplying the equations recovers the original perfect power. -/
theorem product_eq_power_of_term_equations {n d k ell : ℕ} {U V Z : Fin k → ℕ}
    (hV : ∀ i, 0 < V i) (hprod : (∏ i, U i) = (∏ i, V i))
    (heq : ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) :
    apProd n d k = (∏ i, Z i) ^ ell := by
  have h := Finset.prod_congr (s₁ := (univ : Finset (Fin k))) rfl (fun i _ => heq i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
    Fin.prod_univ_eq_prod_range (fun i => n + i * d) k, ← apProd, hprod] at h
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun i _ => hV i))
    (h.trans (Nat.mul_comm _ _))

/-- The finite coefficient reduction is an equivalence, not merely a necessary condition. -/
theorem power_iff_coefficient_system {n d k q ell : ℕ}
    (hn : 0 < n) (hnd : Nat.Coprime n d) (hk : 1 ≤ k) (hell : 0 < ell) :
    apProd n d k = q ^ ell ↔
      ∃ U V : Fin k → ℕ, (U, V) ∈ coefficientCandidates k ∧
        ∃ Z : Fin k → ℕ, (∀ i, 0 < Z i) ∧
          Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
          (∏ i, Z i) = q ∧
          ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell := by
  constructor
  · intro hp
    obtain ⟨U, V, Z, hpos, hpair, hcop, hterms, hroot, hUV, _hbudget,
      _hbudget', hfact, hV, hU⟩ := exists_power_coefficients hn hnd hk hell hp
    refine ⟨U, V, mem_coefficientCandidates.mpr ⟨hU, hV, hcop, hUV, hfact⟩,
      Z, fun i => (hpos i).2.2, hpair, hroot, hterms⟩
  · rintro ⟨U, V, hUV, Z, _hZ, _hpair, hroot, hterms⟩
    rw [← hroot]
    exact product_eq_power_of_term_equations
      (fun i => (candidate_pos hUV i).2) (mem_coefficientCandidates.mp hUV).2.2.2.1 hterms

/-- The exact unresolved Diophantine obligation, with finite coefficient choices. -/
def HasSolution (k ell : ℕ) : Prop :=
  ∃ U V : Fin k → ℕ, (U, V) ∈ coefficientCandidates k ∧
    ∃ (n d : ℕ) (Z : Fin k → ℕ),
      0 < n ∧ 0 < d ∧ Nat.Coprime n d ∧ (∀ i, 0 < Z i) ∧
      Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
      ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell

theorem hasSolution_iff_power {k ell : ℕ} (hk : 1 ≤ k) (hell : 0 < ell) :
    HasSolution k ell ↔
      ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ Nat.Coprime n d ∧ apProd n d k = q ^ ell := by
  constructor
  · rintro ⟨U, V, hUV, n, d, Z, hn, hd, hnd, hZ, hpair, hterms⟩
    refine ⟨n, d, ∏ i, Z i, hn, hd, hnd, ?_⟩
    exact (power_iff_coefficient_system hn hnd hk hell).mpr
      ⟨U, V, hUV, Z, hZ, hpair, rfl, hterms⟩
  · rintro ⟨n, d, q, hn, hd, hnd, hp⟩
    obtain ⟨U, V, hUV, Z, hZ, hpair, _hroot, hterms⟩ :=
      (power_iff_coefficient_system hn hnd hk hell).mp hp
    exact ⟨U, V, hUV, n, d, Z, hn, hd, hnd, hZ, hpair, hterms⟩

/-- Each denominator divides the corresponding private root power. -/
theorem denominator_dvd_root_power {n d k ell : ℕ} {U V Z : Fin k → ℕ}
    (hcop : ∀ i, Nat.Coprime (U i) (V i))
    (heq : ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) (i : Fin k) :
    V i ∣ Z i ^ ell := by
  apply (hcop i).symm.dvd_of_dvd_mul_left
  rw [← heq i]
  exact dvd_mul_of_dvd_right (dvd_refl (V i)) _

/-- Pairwise private roots force pairwise coprime denominators, at every exponent. -/
theorem pairwise_coprime_denominators {n d k ell : ℕ} {U V Z : Fin k → ℕ}
    (hcop : ∀ i, Nat.Coprime (U i) (V i))
    (hpair : Pairwise (fun i j => Nat.Coprime (Z i) (Z j)))
    (heq : ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) :
    Pairwise (fun i j => Nat.Coprime (V i) (V j)) := by
  intro i j hij
  exact ((hpair hij).pow ell ell).of_dvd
    (denominator_dvd_root_power hcop heq i) (denominator_dvd_root_power hcop heq j)

/-- Remove coefficient pairs that cannot have pairwise coprime private roots. -/
noncomputable def refinedCandidates (k : ℕ) :
    Finset ((Fin k → ℕ) × (Fin k → ℕ)) := by
  classical
  exact (coefficientCandidates k).filter
    (fun uv => Pairwise (fun i j => Nat.Coprime (uv.2 i) (uv.2 j)))

lemma mem_refinedCandidates {k : ℕ} {U V : Fin k → ℕ} :
    (U, V) ∈ refinedCandidates k ↔
      (U, V) ∈ coefficientCandidates k ∧
      Pairwise (fun i j => Nat.Coprime (V i) (V j)) := by
  classical
  simp [refinedCandidates]

/-- An exact equivalence after removing every shared-denominator-prime pattern. -/
theorem power_iff_refined_system {n d k q ell : ℕ}
    (hn : 0 < n) (hnd : Nat.Coprime n d) (hk : 1 ≤ k) (hell : 0 < ell) :
    apProd n d k = q ^ ell ↔
      ∃ U V : Fin k → ℕ, (U, V) ∈ refinedCandidates k ∧
        ∃ Z : Fin k → ℕ, (∀ i, 0 < Z i) ∧
          Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
          (∏ i, Z i) = q ∧
          ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell := by
  rw [power_iff_coefficient_system hn hnd hk hell]
  constructor
  · rintro ⟨U, V, hUV, Z, hZ, hpair, hroot, hterms⟩
    have hcop := (mem_coefficientCandidates.mp hUV).2.2.1
    exact ⟨U, V, mem_refinedCandidates.mpr
      ⟨hUV, pairwise_coprime_denominators hcop hpair hterms⟩,
      Z, hZ, hpair, hroot, hterms⟩
  · rintro ⟨U, V, hUV, Z, hZ, hpair, hroot, hterms⟩
    exact ⟨U, V, (mem_refinedCandidates.mp hUV).1, Z, hZ, hpair, hroot, hterms⟩

/-- The remaining equation with the sharper finite coefficient set. -/
def HasRefinedSolution (k ell : ℕ) : Prop :=
  ∃ U V : Fin k → ℕ, (U, V) ∈ refinedCandidates k ∧
    ∃ (n d : ℕ) (Z : Fin k → ℕ),
      0 < n ∧ 0 < d ∧ Nat.Coprime n d ∧ (∀ i, 0 < Z i) ∧
      Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
      ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell

theorem hasSolution_iff_refined (k ell : ℕ) :
    HasSolution k ell ↔ HasRefinedSolution k ell := by
  constructor
  · rintro ⟨U, V, hUV, n, d, Z, hn, hd, hnd, hZ, hpair, hterms⟩
    have hcop := (mem_coefficientCandidates.mp hUV).2.2.1
    exact ⟨U, V, mem_refinedCandidates.mpr
      ⟨hUV, pairwise_coprime_denominators hcop hpair hterms⟩,
      n, d, Z, hn, hd, hnd, hZ, hpair, hterms⟩
  · rintro ⟨U, V, hUV, n, d, Z, hn, hd, hnd, hZ, hpair, hterms⟩
    exact ⟨U, V, (mem_refinedCandidates.mp hUV).1, n, d, Z,
      hn, hd, hnd, hZ, hpair, hterms⟩

end Erdos672Valuation.PowerCoefficients
