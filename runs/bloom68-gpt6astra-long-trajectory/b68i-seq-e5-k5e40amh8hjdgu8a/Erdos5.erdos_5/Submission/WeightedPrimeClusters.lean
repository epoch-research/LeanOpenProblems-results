import FormalConjecturesUtil

/-!
# A finite weighted two-cluster criterion and a bridge to consecutive primes

The moment inequality in this file is a **sufficient hypothesis**, not an estimate
proved for prime occupancies. No distribution theorem for primes is assumed or
proved. In particular, nothing here proves the existence of any prescribed
normalized prime-gap limit.

The generic criterion allows zero weights and empty row sets; its strict moment
hypothesis itself forces a positive-weight row occupied in both clusters.
Occupancies are natural numbers, so their nonnegativity is built into the type.
Weights need only be nonnegative on the given finite row set.

For the prime application we require coverage of an explicit closed *full*
interval `[n + L, n + U]`: every prime there must be a translate of an offset in
`H₁ ∪ H₂`. Coverage only on the selected offsets would not suffice. All offsets
lie in `[L, U]`, and every left offset is less than every right offset. Taking the
largest occupied left offset and the smallest occupied right offset then gives
globally consecutive primes, not merely consecutive elements of a filtered set.
Coverage is needed only for positive-weight rows.

Only `FormalConjecturesUtil` is imported; no `Submission.Spec` theorem is used.
-/

set_option autoImplicit false

open scoped BigOperators

namespace WeightedPrimeClusters

/-- The contrapositive moment bound: if every positive-weight row misses one
cluster, weighted Cauchy–Schwarz bounds the squared first moment by the mass times
the sum of the two separate second moments. -/
theorem moment_le_of_no_joint_occupancy
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (X₁ X₂ : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hno : ∀ i ∈ s, 0 < w i → X₁ i = 0 ∨ X₂ i = 0) :
    (∑ i ∈ s, w i * ((X₁ i : ℝ) + (X₂ i : ℝ))) ^ 2 ≤
      (∑ i ∈ s, w i) *
        (∑ i ∈ s, w i * ((X₁ i : ℝ) ^ 2 + (X₂ i : ℝ) ^ 2)) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  intro i hi
  by_cases hwi : 0 < w i
  · rcases hno i hi hwi with hx | hx
    · apply le_of_eq
      simp only [hx, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
      ring
    · apply le_of_eq
      simp only [hx, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      ring
  · have hwi0 : w i = 0 := le_antisymm (le_of_not_gt hwi) (hw i hi)
    simp [hwi0]

/-- A strict finite weighted two-cluster moment inequality forces a row of
positive weight in which both natural-number occupancies are positive.
No normalization of the weights or separate positive-mass assumption is needed. -/
theorem exists_pos_weight_two_pos_of_moment
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (X₁ X₂ : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmoment :
      (∑ i ∈ s, w i) *
          (∑ i ∈ s, w i * ((X₁ i : ℝ) ^ 2 + (X₂ i : ℝ) ^ 2)) <
        (∑ i ∈ s, w i * ((X₁ i : ℝ) + (X₂ i : ℝ))) ^ 2) :
    ∃ i ∈ s, 0 < w i ∧ 0 < X₁ i ∧ 0 < X₂ i := by
  classical
  by_contra h
  have hno : ∀ i ∈ s, 0 < w i → X₁ i = 0 ∨ X₂ i = 0 := by
    intro i hi hwi
    by_cases hx : X₁ i = 0
    · exact Or.inl hx
    · right
      by_contra hy
      exact h ⟨i, hi, hwi, Nat.pos_of_ne_zero hx, Nat.pos_of_ne_zero hy⟩
  exact (not_le_of_gt hmoment) (moment_le_of_no_joint_occupancy s w X₁ X₂ hw hno)

/-- The number of offsets in `H` giving primes in row `n`.
Since translation in `ℕ` is injective, distinct offsets give distinct primes. -/
def primeOccupancy (H : Finset ℕ) (n : ℕ) : ℕ :=
  (H.filter (fun h => Nat.Prime (n + h))).card

@[simp]
theorem primeOccupancy_pos_iff (H : Finset ℕ) (n : ℕ) :
    0 < primeOccupancy H n ↔ ∃ h ∈ H, Nat.Prime (n + h) := by
  simp [primeOccupancy, Finset.card_pos, Finset.filter_nonempty_iff]

/-- Global consecutiveness: both endpoints are prime and there is no prime
strictly between them, regardless of membership in any finite set. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
    ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r

/-- Global consecutiveness is exactly adjacency in the zero-indexed enumeration
of all primes. -/
theorem consecutivePrimes_iff_nth {p q : ℕ} :
    ConsecutivePrimes p q ↔
      ∃ k : ℕ, Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k + 1) = q := by
  constructor
  · rintro ⟨hp, hq, hpq, hno⟩
    obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
    have hstep : p < Nat.nth Nat.Prime (k + 1) := by
      rw [← hk]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    have hnext_le : Nat.nth Nat.Prime (k + 1) ≤ q := by
      by_contra h
      have hq_le := Nat.le_nth_of_lt_nth_succ (lt_of_not_ge h) hq
      rw [hk] at hq_le
      exact (not_le_of_gt hpq) hq_le
    have hnot_lt : ¬ Nat.nth Nat.Prime (k + 1) < q := by
      intro h
      exact hno _ hstep h (Nat.prime_nth_prime (k + 1))
    exact ⟨k, hk, le_antisymm hnext_le (le_of_not_gt hnot_lt)⟩
  · rintro ⟨k, rfl, rfl⟩
    refine ⟨Nat.prime_nth_prime k, Nat.prime_nth_prime (k + 1),
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k), ?_⟩
    intro r hpr hrq hr
    exact (not_le_of_gt hpr) (Nat.le_nth_of_lt_nth_succ hrq hr)

/-- The index witness also identifies the project's natural-number `primeGap`. -/
theorem ConsecutivePrimes.exists_index {p q : ℕ} (h : ConsecutivePrimes p q) :
    ∃ k : ℕ, Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k + 1) = q ∧
      primeGap k = q - p := by
  obtain ⟨k, hp, hq⟩ := consecutivePrimes_iff_nth.mp h
  exact ⟨k, hp, hq, by simp only [primeGap, hp, hq]⟩

/-- Every prime in the full closed natural-number interval `[n + L, n + U]`
is the translate of an offset in `H`. This makes no assertion about primes
outside that interval. -/
def CoversPrimes (n L U : ℕ) (H : Finset ℕ) : Prop :=
  ∀ p ∈ Finset.Icc (n + L) (n + U), Nat.Prime p →
    p ∈ H.image (fun h => n + h)

/-- Two occupied, strictly ordered clusters covering every prime in the full
window contain a globally consecutive cross-cluster pair.
Neither nonemptiness of the clusters nor `L ≤ U` is a separate assumption:
they follow as needed from the positive occupancies and window containment. -/
theorem exists_consecutive_offsets
    {n L U : ℕ} {H₁ H₂ : Finset ℕ}
    (hsep : ∀ a ∈ H₁, ∀ b ∈ H₂, a < b)
    (hwindow : H₁ ∪ H₂ ⊆ Finset.Icc L U)
    (hcover : CoversPrimes n L U (H₁ ∪ H₂))
    (hX₁ : 0 < primeOccupancy H₁ n) (hX₂ : 0 < primeOccupancy H₂ n) :
    ∃ a ∈ H₁, ∃ b ∈ H₂, ConsecutivePrimes (n + a) (n + b) := by
  have hP₁ : (H₁.filter (fun h => Nat.Prime (n + h))).Nonempty :=
    Finset.card_pos.mp hX₁
  have hP₂ : (H₂.filter (fun h => Nat.Prime (n + h))).Nonempty :=
    Finset.card_pos.mp hX₂
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ id hP₁
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ id hP₂
  obtain ⟨haH, haP⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbH, hbP⟩ := Finset.mem_filter.mp hb
  have haL : L ≤ a :=
    (Finset.mem_Icc.mp (hwindow (Finset.mem_union_left _ haH))).1
  have hbU : b ≤ U :=
    (Finset.mem_Icc.mp (hwindow (Finset.mem_union_right _ hbH))).2
  refine ⟨a, haH, b, hbH, haP, hbP, Nat.add_lt_add_left (hsep a haH b hbH) n, ?_⟩
  intro r har hrb hrP
  have hrI : r ∈ Finset.Icc (n + L) (n + U) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨h, hh, heq⟩ := Finset.mem_image.mp (hcover r hrI hrP)
  have hhP : Nat.Prime (n + h) := by simpa only [heq] using hrP
  rcases Finset.mem_union.mp hh with hh₁ | hh₂
  · have hha : h ≤ a := hmax h (Finset.mem_filter.mpr ⟨hh₁, hhP⟩)
    omega
  · have hbh : b ≤ h := hmin h (Finset.mem_filter.mpr ⟨hh₂, hhP⟩)
    omega

/-- The finite moment criterion produces a positive-weight row and offsets whose
translates are adjacent in the global prime enumeration. The exact gap is the
difference of the offsets. The moment and prime-coverage assumptions are inputs,
not number-theoretic conclusions established here. -/
theorem exists_cluster_primeGap_of_moment
    (s : Finset ℕ) (w : ℕ → ℝ) (H₁ H₂ : Finset ℕ) (L U : ℕ)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hsep : ∀ a ∈ H₁, ∀ b ∈ H₂, a < b)
    (hwindow : H₁ ∪ H₂ ⊆ Finset.Icc L U)
    (hcover : ∀ n ∈ s, 0 < w n → CoversPrimes n L U (H₁ ∪ H₂))
    (hmoment :
      (∑ n ∈ s, w n) *
          (∑ n ∈ s, w n *
            ((primeOccupancy H₁ n : ℝ) ^ 2 + (primeOccupancy H₂ n : ℝ) ^ 2)) <
        (∑ n ∈ s, w n *
          ((primeOccupancy H₁ n : ℝ) + (primeOccupancy H₂ n : ℝ))) ^ 2) :
    ∃ n ∈ s, 0 < w n ∧ ∃ a ∈ H₁, ∃ b ∈ H₂, ∃ k : ℕ,
      ConsecutivePrimes (n + a) (n + b) ∧
      Nat.nth Nat.Prime k = n + a ∧ Nat.nth Nat.Prime (k + 1) = n + b ∧
      primeGap k = b - a := by
  obtain ⟨n, hn, hwn, hX₁, hX₂⟩ :=
    exists_pos_weight_two_pos_of_moment s w (primeOccupancy H₁) (primeOccupancy H₂)
      hw hmoment
  obtain ⟨a, ha, b, hb, hcon⟩ :=
    exists_consecutive_offsets hsep hwindow (hcover n hn hwn) hX₁ hX₂
  obtain ⟨k, hkp, hkq, hgap⟩ := hcon.exists_index
  refine ⟨n, hn, hwn, a, ha, b, hb, k, hcon, hkp, hkq, ?_⟩
  omega

/-- The same bridge stated directly in terms of primes `p` and `q` in the two
translated finite sets, with both global consecutiveness and an index witness. -/
theorem exists_consecutive_primes_of_moment
    (s : Finset ℕ) (w : ℕ → ℝ) (H₁ H₂ : Finset ℕ) (L U : ℕ)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hsep : ∀ a ∈ H₁, ∀ b ∈ H₂, a < b)
    (hwindow : H₁ ∪ H₂ ⊆ Finset.Icc L U)
    (hcover : ∀ n ∈ s, 0 < w n → CoversPrimes n L U (H₁ ∪ H₂))
    (hmoment :
      (∑ n ∈ s, w n) *
          (∑ n ∈ s, w n *
            ((primeOccupancy H₁ n : ℝ) ^ 2 + (primeOccupancy H₂ n : ℝ) ^ 2)) <
        (∑ n ∈ s, w n *
          ((primeOccupancy H₁ n : ℝ) + (primeOccupancy H₂ n : ℝ))) ^ 2) :
    ∃ n ∈ s, 0 < w n ∧ ∃ p q : ℕ,
      p ∈ H₁.image (fun h => n + h) ∧ q ∈ H₂.image (fun h => n + h) ∧
      ConsecutivePrimes p q ∧
      ∃ k : ℕ, Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k + 1) = q ∧
        primeGap k = q - p := by
  obtain ⟨n, hn, hwn, a, ha, b, hb, k, hcon, hkp, hkq, hgap⟩ :=
    exists_cluster_primeGap_of_moment s w H₁ H₂ L U hw hsep hwindow hcover hmoment
  refine ⟨n, hn, hwn, n + a, n + b,
    Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
    hcon, k, hkp, hkq, ?_⟩
  omega

/-- Offset-window geometry gives a lower and an upper bound for an identified
prime gap. Natural subtraction is intentional; no artificial positivity or
ordering assumption on the four window endpoints is required for this lemma. -/
theorem primeGap_bounds_of_offsets
    {n a b k L A B U : ℕ}
    (hkp : Nat.nth Nat.Prime k = n + a)
    (hkq : Nat.nth Nat.Prime (k + 1) = n + b)
    (ha : a ∈ Finset.Icc L A) (hb : b ∈ Finset.Icc B U) :
    B - A ≤ primeGap k ∧ primeGap k ≤ U - L := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  simp only [primeGap, hkp, hkq]
  omega

/-- A geometric form of the bridge. The left offsets lie in `[L, A]`, the right
offsets in `[B, U]`, and `A < B`. Under the same sufficient moment and full-window
coverage hypotheses, an actual globally indexed prime gap lies in `[B - A, U - L]`.
No separate assumptions `L ≤ A`, `B ≤ U`, or cluster nonemptiness are necessary:
the moment criterion supplies occupied offsets and thus these inequalities. -/
theorem exists_primeGap_in_window_of_moment
    (s : Finset ℕ) (w : ℕ → ℝ) (H₁ H₂ : Finset ℕ) (L A B U : ℕ)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hleft : H₁ ⊆ Finset.Icc L A) (hright : H₂ ⊆ Finset.Icc B U)
    (hsep : A < B)
    (hcover : ∀ n ∈ s, 0 < w n → CoversPrimes n L U (H₁ ∪ H₂))
    (hmoment :
      (∑ n ∈ s, w n) *
          (∑ n ∈ s, w n *
            ((primeOccupancy H₁ n : ℝ) ^ 2 + (primeOccupancy H₂ n : ℝ) ^ 2)) <
        (∑ n ∈ s, w n *
          ((primeOccupancy H₁ n : ℝ) + (primeOccupancy H₂ n : ℝ))) ^ 2) :
    ∃ n ∈ s, 0 < w n ∧ ∃ k : ℕ,
      Nat.nth Nat.Prime k ∈ H₁.image (fun h => n + h) ∧
      Nat.nth Nat.Prime (k + 1) ∈ H₂.image (fun h => n + h) ∧
      B - A ≤ primeGap k ∧ primeGap k ≤ U - L := by
  obtain ⟨n, hn, hwn, hX₁, hX₂⟩ :=
    exists_pos_weight_two_pos_of_moment s w (primeOccupancy H₁) (primeOccupancy H₂)
      hw hmoment
  obtain ⟨a₀, ha₀, _⟩ := (primeOccupancy_pos_iff H₁ n).mp hX₁
  obtain ⟨b₀, hb₀, _⟩ := (primeOccupancy_pos_iff H₂ n).mp hX₂
  have hLA : L ≤ A :=
    (Finset.mem_Icc.mp (hleft ha₀)).1.trans (Finset.mem_Icc.mp (hleft ha₀)).2
  have hBU : B ≤ U :=
    (Finset.mem_Icc.mp (hright hb₀)).1.trans (Finset.mem_Icc.mp (hright hb₀)).2
  have hwindow : H₁ ∪ H₂ ⊆ Finset.Icc L U := by
    intro h hh
    rcases Finset.mem_union.mp hh with hh₁ | hh₂
    · have hbounds := Finset.mem_Icc.mp (hleft hh₁)
      exact Finset.mem_Icc.mpr ⟨hbounds.1, by omega⟩
    · have hbounds := Finset.mem_Icc.mp (hright hh₂)
      exact Finset.mem_Icc.mpr ⟨by omega, hbounds.2⟩
  have horder : ∀ a ∈ H₁, ∀ b ∈ H₂, a < b := by
    intro a ha b hb
    have ha' := Finset.mem_Icc.mp (hleft ha)
    have hb' := Finset.mem_Icc.mp (hright hb)
    omega
  obtain ⟨a, ha, b, hb, hcon⟩ :=
    exists_consecutive_offsets horder hwindow (hcover n hn hwn) hX₁ hX₂
  obtain ⟨k, hkp, hkq, _⟩ := hcon.exists_index
  refine ⟨n, hn, hwn, k, ?_, ?_,
    primeGap_bounds_of_offsets hkp hkq (hleft ha) (hright hb)⟩
  · rw [hkp]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · rw [hkq]
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

/- Small end-to-end checks

The first check instantiates *all* hypotheses of the moment-to-prime bridge,
so the API is not vacuous. The second shows why interval coverage cannot simply
be omitted: `{2}` and `{5}` are both occupied, but the prime `3` lies between them.
-/

/-- A concrete satisfiable instance, obtained through the finite moment bridge. -/
theorem two_three_sanity_check :
    ∃ k : ℕ, Nat.nth Nat.Prime k = 2 ∧ Nat.nth Nat.Prime (k + 1) = 3 ∧
      primeGap k = 1 := by
  obtain ⟨n, hn, _, a, ha, b, hb, k, _, hkp, hkq, hgap⟩ :=
    exists_cluster_primeGap_of_moment {0} (fun _ => 1) {2} {3} 2 3
      (by simp) (by simp) (by decide)
      (by
        intro n hn _
        have hn0 : n = 0 := Finset.mem_singleton.mp hn
        subst n
        intro p hp _
        simp only [Nat.zero_add, Finset.mem_Icc] at hp
        have hp' : p = 2 ∨ p = 3 := by omega
        rcases hp' with rfl | rfl
        · exact Finset.mem_image.mpr
            ⟨2, Finset.mem_union_left _ (Finset.mem_singleton_self _), rfl⟩
        · exact Finset.mem_image.mpr
            ⟨3, Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩)
      (by norm_num [primeOccupancy, Finset.filter_singleton])
  simp only [Finset.mem_singleton] at hn ha hb
  subst n
  subst a
  subst b
  exact ⟨k, by simpa using hkp, by simpa using hkq, by simpa using hgap⟩

/-- Both clusters can be occupied without their cross-pair being globally
consecutive; the full-window coverage hypothesis has genuine content. -/
theorem two_five_not_consecutive :
    0 < primeOccupancy {2} 0 ∧ 0 < primeOccupancy {5} 0 ∧
      ¬ ConsecutivePrimes 2 5 := by
  refine ⟨(primeOccupancy_pos_iff _ _).mpr ⟨2, by simp, Nat.prime_two⟩,
    (primeOccupancy_pos_iff _ _).mpr ⟨5, by simp, Nat.prime_five⟩, ?_⟩
  rintro ⟨_, _, _, hno⟩
  exact hno 3 (by norm_num) (by norm_num) Nat.prime_three

end WeightedPrimeClusters

