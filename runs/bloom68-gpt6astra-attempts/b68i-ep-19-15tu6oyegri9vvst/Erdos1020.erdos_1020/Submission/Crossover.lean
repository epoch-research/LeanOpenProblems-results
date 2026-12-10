import Submission.Shifting
import Submission.Bounds

/-!
# Conditional propagation and the crossover for the Erdős matching problem

This module proves monotonicity in the number of vertices and propagation of
star upper bounds using the shifting recurrence. The clique upper bound
propagates in the opposite direction.

`Crossover.S n r k = n.choose r - (n-k+1).choose r` is the star candidate and
`Crossover.A r k = (r*k-1).choose r` is the clique candidate. For `r > 0`,
`k ≥ 2`, the least crossover `Crossover.N` exists in `[r*k, (r+1)*k-2]`.
The numerical estimate follows from repeated Pascal expansion.

For `r ≥ 3`, assuming full EMC at rank `r-1` (with the same fixed `k ≥ 2`),
`Crossover.two_endpoint_reduction` makes full EMC at rank `r` equivalent to
just the clique upper bound at `N-1` and the star upper bound at `N`.
These two bounds remain unproved hypotheses. All general upper-bound
conclusions are conditional; this file does not assert full EMC and does not
import `Submission.Spec`.
-/

namespace ErdosMatching

/-- Injective relabelling of vertices preserves uniformity. -/
theorem Uniform.image {α β : Type*} {F : Set (Set α)} {r : ℕ}
    (hU : Uniform F r) {f : α → β} (hf : Function.Injective f) :
    Uniform (Set.image f '' F) r := by
  rintro e ⟨s, hs, rfl⟩
  rw [Set.ncard_image_of_injective _ hf]
  exact hU s hs

/-- A matching in an injectively relabelled family pulls back to a matching
of the same size. No finiteness or positivity assumptions are needed. -/
theorem MatchingFree.image {α β : Type*} {F : Set (Set α)} {k : ℕ}
    (hM : MatchingFree F k) {f : α → β} (hf : Function.Injective f) :
    MatchingFree (Set.image f '' F) k := by
  rintro ⟨M, hMF, hMk, hD⟩
  have hfi : Function.Injective (Set.image f) := hf.image_injective
  have hMr : M ⊆ Set.range (Set.image f) := by
    rintro e he
    obtain ⟨s, _, rfl⟩ := hMF he
    exact ⟨s, rfl⟩
  apply hM
  refine ⟨(Set.image f) ⁻¹' M, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨s, hs, hse⟩ := hMF he
    exact hfi hse ▸ hs
  · rw [Set.ncard_preimage_of_injective_subset_range hfi hMr, hMk]
  · intro e he s hs hes
    exact (Set.disjoint_image_iff hf).mp (hD he hs (fun h => hes (hfi h)))

/-- Adding isolated vertices cannot decrease the extremal number. The proof
maps each edge along `Fin.castLE`, an injection `Fin n → Fin m`. -/
theorem maximum_mono {n m r k : ℕ} (hnm : n ≤ m) :
    maximum n r k ≤ maximum m r k := by
  apply maximum_le
  intro F hU hM
  have h := ncard_le_maximum (hU.image (Fin.castLE_injective hnm))
    (hM.image (Fin.castLE_injective hnm))
  rwa [Set.ncard_image_of_injective _ (Fin.castLE_injective hnm).image_injective] at h

theorem maximum_monotone (r k : ℕ) : Monotone (fun n => maximum n r k) :=
  fun _ _ h => maximum_mono h

namespace Crossover

/-- The fixed-cover (star) candidate, with subtraction in `ℕ`. -/
def S (n r k : ℕ) : ℕ := n.choose r - (n - k + 1).choose r

/-- The clique candidate, constant in the ambient number of vertices. -/
def A (r k : ℕ) : ℕ := (r * k - 1).choose r

@[simp]
theorem S_zero_rank (n k : ℕ) : S n 0 k = 0 := by simp [S]

@[simp]
theorem S_zero_k (n r : ℕ) : S n r 0 = 0 := by
  exact Nat.sub_eq_zero_of_le (Nat.choose_le_succ n r)

/-- Pascal's identity exactly matches the deletion/link recurrence. The
hypothesis `k ≤ n` avoids the truncated subtraction boundary in `n - k`. -/
theorem S_succ {n r k : ℕ} (hr : 0 < r) (hn : k ≤ n) :
    S (n + 1) r k = S n r k + S n (r - 1) k := by
  by_cases hk : k = 0
  · subst k
    simp
  have hle : n - k + 1 ≤ n := by omega
  have hshift : n + 1 - k + 1 = (n - k + 1) + 1 := by omega
  have h₁ := Nat.choose_le_choose r hle
  have h₂ := Nat.choose_le_choose (r - 1) hle
  unfold S
  rw [hshift, Nat.choose_succ_left n r hr,
    Nat.choose_succ_left (n - k + 1) r hr]
  omega

/-- The star candidate is nondecreasing once `n ≥ k`. -/
theorem S_mono {m n r k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    S m r k ≤ S n r k := by
  by_cases hr : r = 0
  · subst r
    simp
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [S_succ (by omega) (hkm.trans hn)]
    exact ih.trans (Nat.le_add_right _ _)

/-- One star upper bound propagates to every larger ambient size if the
lower-rank star upper bound is available along the induction. -/
theorem maximum_le_S_propagates {n₀ r k : ℕ} (hr : 0 < r)
    (hn₀ : r * k ≤ n₀) (hbase : maximum n₀ r k ≤ S n₀ r k)
    (hlower : ∀ m, n₀ ≤ m → maximum m (r - 1) k ≤ S m (r - 1) k) :
    ∀ n, n₀ ≤ n → maximum n r k ≤ S n r k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hkn : k ≤ n := by nlinarith
    calc
      maximum (n + 1) r k ≤ maximum n r k + maximum n (r - 1) k :=
        maximum_recurrence_succ hr (by omega)
      _ ≤ S n r k + S n (r - 1) k := Nat.add_le_add ih (hlower n hn)
      _ = S (n + 1) r k := (S_succ hr hkn).symm

/-- A clique upper bound at one ambient size holds at all smaller sizes. -/
theorem maximum_le_A_of_le {n n₀ r k : ℕ} (hn : n ≤ n₀)
    (hbase : maximum n₀ r k ≤ A r k) : maximum n r k ≤ A r k :=
  (maximum_mono hn).trans hbase

/-- Repeated Pascal expansion, with every increment bounded below by the
first one. This is the sum-of-binomial-coefficients estimate used below. -/
theorem choose_add_lower {a r : ℕ} (hr : 0 < r) (t : ℕ) :
    a.choose r + t * a.choose (r - 1) ≤ (a + t).choose r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + (t + 1) = (a + t) + 1 from (Nat.add_assoc _ _ _).symm,
      Nat.choose_succ_left _ _ hr]
    calc
      a.choose r + (t + 1) * a.choose (r - 1) =
          a.choose (r - 1) + (a.choose r + t * a.choose (r - 1)) := by ring
      _ ≤ (a + t).choose (r - 1) + (a + t).choose r :=
        Nat.add_le_add (Nat.choose_le_choose _ (Nat.le_add_right a t)) ih

/-- At `a = r * k - 1`, adjacent binomial coefficients have ratio `k - 1`. -/
theorem A_eq_mul_choose {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    A r k = (k - 1) * (r * k - 1).choose (r - 1) := by
  have hmul : r ≤ r * k := Nat.le_mul_of_pos_right r hk
  have hsub : r * k - 1 - (r - 1) = r * (k - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have h := Nat.choose_succ_right_eq (r * k - 1) (r - 1)
  rw [Nat.sub_add_cancel hr, hsub] at h
  apply Nat.mul_right_cancel hr
  calc
    A r k * r = (r * k - 1).choose (r - 1) * (r * (k - 1)) := h
    _ = ((k - 1) * (r * k - 1).choose (r - 1)) * r := by ring

/-- The star candidate has overtaken the clique candidate by `(r+1)k-2`.
The proof also works for `r = 1`; no extremal upper bound is used. -/
theorem A_le_S_at_bound {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    A r k ≤ S ((r + 1) * k - 2) r k := by
  have hmul : k ≤ r * k := Nat.le_mul_of_pos_left k hr
  have hsum : r * k - 1 + (k - 1) = (r + 1) * k - 2 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiff : (r + 1) * k - 2 - k + 1 = r * k - 1 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h := choose_add_lower (a := r * k - 1) hr (k - 1)
  rw [hsum, ← A_eq_mul_choose hr (by omega)] at h
  change A r k + A r k ≤ ((r + 1) * k - 2).choose r at h
  unfold S
  rw [hdiff]
  change A r k ≤ ((r + 1) * k - 2).choose r - A r k
  omega

/-- The star candidate dominates the clique candidate throughout the range
above the explicit numerical bound. -/
theorem A_le_S_of_bound {n r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k)
    (hn : (r + 1) * k - 2 ≤ n) : A r k ≤ S n r k := by
  have hkm : k ≤ (r + 1) * k - 2 := by
    have hmul : k ≤ r * k := Nat.le_mul_of_pos_left k hr
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact (A_le_S_at_bound hr hk).trans (S_mono hkm hn)

/-- There is a crossover in the admissible range. -/
theorem exists_star_ge_A {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    ∃ n, r * k ≤ n ∧ A r k ≤ S n r k := by
  refine ⟨(r + 1) * k - 2, ?_, A_le_S_at_bound hr hk⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The least `n ≥ r*k` at which the star candidate is at least the clique
candidate. The proof parameters require only `r > 0` and `k ≥ 2`. -/
noncomputable def N (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) : ℕ :=
  Nat.find (exists_star_ge_A hr hk)

theorem mul_le_N {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    r * k ≤ N r k hr hk := (Nat.find_spec (exists_star_ge_A hr hk)).1

theorem A_le_S_N {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    A r k ≤ S (N r k hr hk) r k := (Nat.find_spec (exists_star_ge_A hr hk)).2

/-- Minimality of the crossover. -/
theorem N_le_of_A_le_S {n r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k)
    (hn : r * k ≤ n) (h : A r k ≤ S n r k) : N r k hr hk ≤ n :=
  Nat.find_min' (exists_star_ge_A hr hk) ⟨hn, h⟩

/-- The crossover lies no later than `(r+1)k-2`. -/
theorem N_le_bound {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    N r k hr hk ≤ (r + 1) * k - 2 := by
  apply N_le_of_A_le_S hr hk _ (A_le_S_at_bound hr hk)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem S_lt_A_of_lt_N {n r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k)
    (hn : r * k ≤ n) (hnN : n < N r k hr hk) : S n r k < A r k := by
  by_contra h
  exact (Nat.not_le_of_lt hnN) (N_le_of_A_le_S hr hk hn (by omega))

/-- On and after the crossover, the star is the larger candidate. -/
theorem A_le_S_of_N_le {n r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k)
    (hn : N r k hr hk ≤ n) : A r k ≤ S n r k := by
  have hkN : k ≤ N r k hr hk :=
    (Nat.le_mul_of_pos_left k hr).trans (mul_le_N hr hk)
  exact (A_le_S_N hr hk).trans (S_mono hkN hn)

/-- At the vertex count immediately before the crossover the clique is the
larger candidate, including the case when `N = r*k`. -/
theorem S_pred_N_le_A {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    S (N r k hr hk - 1) r k ≤ A r k := by
  have hN := mul_le_N hr hk
  by_cases h : N r k hr hk = r * k
  · rw [h]
    exact Nat.sub_le _ _
  · exact (S_lt_A_of_lt_N hr hk (by omega) (by omega)).le

/-- Downward clique propagation and upward star propagation reduce the
upper bound to two adjacent ambient sizes. Here the lower-rank hypothesis is
stated directly as a star upper bound. The splitting point need not be minimal. -/
theorem maximum_le_of_two_endpoints {n₀ r k : ℕ} (hr : 0 < r)
    (hn₀ : r * k ≤ n₀) (hclique : maximum (n₀ - 1) r k ≤ A r k)
    (hstar : maximum n₀ r k ≤ S n₀ r k)
    (hlower : ∀ m, n₀ ≤ m → maximum m (r - 1) k ≤ S m (r - 1) k) :
    ∀ n, maximum n r k ≤ max (A r k) (S n r k) := by
  intro n
  by_cases hn : n₀ ≤ n
  · exact (maximum_le_S_propagates hr hn₀ hstar hlower n hn).trans (le_max_right _ _)
  · exact (maximum_le_A_of_le (by omega) hclique).trans (le_max_left _ _)

/-- The existing explicit lower constructions turn the conditional upper
bound into the conjectured equality on its stated domain. -/
theorem maximum_eq_of_two_endpoints {n₀ r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn₀ : r * k ≤ n₀) (hclique : maximum (n₀ - 1) r k ≤ A r k)
    (hstar : maximum n₀ r k ≤ S n₀ r k)
    (hlower : ∀ m, n₀ ≤ m → maximum m (r - 1) k ≤ S m (r - 1) k) :
    ∀ n, r * k - 1 ≤ n → maximum n r k = max (A r k) (S n r k) := by
  intro n hn
  exact le_antisymm
    (maximum_le_of_two_endpoints (by omega) hn₀ hclique hstar hlower n)
    (conjectured_bound_le_maximum hr hk hn)

/-- Full EMC at rank `r-1` gives the lower-rank *star* upper bound already
for `m ≥ r*k-2`. The numerical crossover estimate, not an unproved comparison
of successive crossovers, justifies choosing the star branch of the maximum. -/
theorem lower_rank_star_of_EMC {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hlower : ∀ m, (r - 1) * k - 1 ≤ m →
      maximum m (r - 1) k = max (A (r - 1) k) (S m (r - 1) k)) :
    ∀ m, r * k - 2 ≤ m → maximum m (r - 1) k ≤ S m (r - 1) k := by
  intro m hm
  have hmul : (r - 1) * k + k = r * k := by
    calc
      (r - 1) * k + k = (r - 1 + 1) * k := by ring
      _ = r * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hdom : (r - 1) * k - 1 ≤ m := by omega
  have hstar : A (r - 1) k ≤ S m (r - 1) k := by
    apply A_le_S_of_bound (by omega) hk
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hm
  rw [hlower m hdom, max_eq_right hstar]

/-- **Exact conditional two-endpoint reduction.** Assuming full EMC at the
lower uniformity, full EMC at rank `r` is equivalent to just the clique upper
bound at `N-1` and the star upper bound at `N`.

These two endpoint bounds are the remaining hypotheses; neither is proved in
general here. In particular, this theorem is a reduction, not a proof of EMC. -/
theorem two_endpoint_reduction {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hlower : ∀ m, (r - 1) * k - 1 ≤ m →
      maximum m (r - 1) k = max (A (r - 1) k) (S m (r - 1) k)) :
    (∀ n, r * k - 1 ≤ n → maximum n r k = max (A r k) (S n r k)) ↔
      (maximum (N r k (by omega) hk - 1) r k ≤ A r k ∧
        maximum (N r k (by omega) hk) r k ≤ S (N r k (by omega) hk) r k) := by
  have hr₀ : 0 < r := by omega
  have hN := mul_le_N hr₀ hk
  constructor
  · intro h
    constructor
    · have heq := h (N r k hr₀ hk - 1) (Nat.sub_le_sub_right hN 1)
      rw [max_eq_left (S_pred_N_le_A hr₀ hk)] at heq
      exact heq.le
    · have heq := h (N r k hr₀ hk) ((Nat.sub_le _ _).trans hN)
      rw [max_eq_right (A_le_S_N hr₀ hk)] at heq
      exact heq.le
  · rintro ⟨hclique, hstar⟩
    apply maximum_eq_of_two_endpoints hr (by omega) hN hclique hstar
    intro m hm
    exact lower_rank_star_of_EMC (by omega) hk hlower m (by omega)

end Crossover
end ErdosMatching
