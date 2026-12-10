import FormalConjecturesUtil
import Submission.Carmichael

/-!
# Weighted selection for a finite submodular function

`exists_subset_weight_density` selects a subset with weight in `[u, u + M)`
and with density at least the density of the ground set. Submodularity is
required only on subsets of that ground set. The density comparison is
cross-multiplied, and both denominators are positive by the threshold bounds.

The proof uses erasures, not a greedy ordering. The sum of single-element
losses is at most the total gain from the empty set. Consequently a normalized
submodular function nonnegative on a nonempty set is nonnegative on some
erasure. Apply this to `weight(S) * f(T) - f(S) * weight(T)` and erase until
the next erasure would fall below the threshold.

The arithmetic specialization proves submodularity of `log` of a finite lcm,
then applies the abstract theorem with weights `log p` and labels `p - 1`.
`exists_divisor_carmichael_ge_rpow` supplies a divisor `d` of any squarefree
`n > 1` with `n^t ≤ d < n^t * P⁺(n)` and `λ(n)^t ≤ λ(d)`, for `0 < t ≤ 1`.
Here the largest prime factor is represented by `n.primeFactors.sup id`.

These are auxiliary selection theorems, with no counting conclusion.
-/

open scoped BigOperators

namespace SubmodularSelection

variable {α : Type*} [DecidableEq α]

/-- Submodularity restricted to subsets of the finite ground set `S`. -/
def IsSubmodularOn (S : Finset α) (f : Finset α → ℝ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

theorem IsSubmodularOn.mono {S T : Finset α} {f : Finset α → ℝ}
    (h : IsSubmodularOn S f) (hT : T ⊆ S) : IsSubmodularOn T f :=
  fun A hA B hB => h A (hA.trans hT) B (hB.trans hT)

/-- The sum of the losses from individual erasures is at most the total gain. -/
theorem sum_erase_loss_le {S : Finset α} {f : Finset α → ℝ}
    (hf : IsSubmodularOn S f) :
    ∑ a ∈ S, (f S - f (S.erase a)) ≤ f S - f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b T hb ih =>
    have hT : T ⊆ insert b T := Finset.subset_insert _ _
    have hsum := ih (hf.mono hT)
    have hloss : ∀ a ∈ T,
        f (insert b T) - f ((insert b T).erase a) ≤ f T - f (T.erase a) := by
      intro a ha
      have hErase : (insert b T).erase a ⊆ insert b T := Finset.erase_subset _ _
      have h := hf T hT ((insert b T).erase a) hErase
      have hu : T ∪ (insert b T).erase a = insert b T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        aesop
      have hi : T ∩ (insert b T).erase a = T.erase a := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        aesop
      rw [hu, hi] at h
      linarith
    rw [Finset.sum_insert hb, Finset.erase_insert hb]
    have hle := Finset.sum_le_sum hloss
    linarith

/-- A normalized submodular function nonnegative on a nonempty set remains
nonnegative after at least one single-element erasure. -/
theorem exists_nonneg_erase {S : Finset α} {f : Finset α → ℝ}
    (hf : IsSubmodularOn S f) (h0 : f ∅ = 0) (hS : 0 ≤ f S)
    (hne : S.Nonempty) : ∃ a ∈ S, 0 ≤ f (S.erase a) := by
  have h := sum_erase_loss_le hf
  rw [h0, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
  have hsum : (∑ a ∈ S, (0 : ℝ)) ≤ ∑ a ∈ S, f (S.erase a) := by
    simp only [Finset.sum_const_zero]
    nlinarith
  exact Finset.exists_le_of_sum_le hne hsum

/-- Selection for the nonnegative superlevel set of a normalized submodular
function. Only an upper bound on the weights is needed. -/
theorem exists_nonneg_subset_weight {S : Finset α} {f : Finset α → ℝ}
    (hf : IsSubmodularOn S f) (h0 : f ∅ = 0) (hS : 0 ≤ f S)
    (w : α → ℝ) {u M : ℝ} (hu : 0 < u) (huS : u ≤ ∑ a ∈ S, w a)
    (hM : ∀ a ∈ S, w a ≤ M) :
    ∃ T ⊆ S, u ≤ ∑ a ∈ T, w a ∧ (∑ a ∈ T, w a) < u + M ∧ 0 ≤ f T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hne : S.Nonempty := by
      by_contra h
      have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he] at huS
      linarith
    obtain ⟨a, ha, hfa⟩ := exists_nonneg_erase hf h0 hS hne
    by_cases huE : u ≤ ∑ b ∈ S.erase a, w b
    · obtain ⟨T, hT, hTu, hTM, hTf⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
        (hf.mono (Finset.erase_subset _ _)) hfa huE
        (fun b hb => hM b (Finset.mem_of_mem_erase hb))
      exact ⟨T, hT.trans (Finset.erase_subset _ _), hTu, hTM, hTf⟩
    · refine ⟨S, Finset.Subset.refl _, huS, ?_, hS⟩
      have hsum := Finset.add_sum_erase S w ha
      have hwa := hM a ha
      linarith

/-- Multiplication by a nonnegative scalar and subtraction of an arbitrary
modular weight function preserve submodularity. -/
theorem IsSubmodularOn.mul_sub_sum {S : Finset α} {f : Finset α → ℝ}
    (hf : IsSubmodularOn S f) (w : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    IsSubmodularOn S (fun T => c * f T - d * ∑ a ∈ T, w a) := by
  intro A hA B hB
  calc
    (c * f (A ∪ B) - d * ∑ a ∈ A ∪ B, w a) +
        (c * f (A ∩ B) - d * ∑ a ∈ A ∩ B, w a) =
        c * (f (A ∪ B) + f (A ∩ B)) -
          d * ((∑ a ∈ A ∪ B, w a) + ∑ a ∈ A ∩ B, w a) := by ring
    _ = c * (f (A ∪ B) + f (A ∩ B)) -
          d * ((∑ a ∈ A, w a) + ∑ a ∈ B, w a) := by rw [Finset.sum_union_inter]
    _ ≤ c * (f A + f B) - d * ((∑ a ∈ A, w a) + ∑ a ∈ B, w a) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (hf A hA B hB) hc) _
    _ = (c * f A - d * ∑ a ∈ A, w a) + (c * f B - d * ∑ a ∈ B, w a) := by ring

/-- Weighted submodular selection, in cross-multiplied form. The selected set
has weight in `[u, u + M)` and density at least that of the ground set.

Hypotheses: submodularity only on subsets of `S`, normalization at the empty set,
`0 < u ≤ weight(S)`, and an upper bound `M` on each weight in `S`.
Neither monotonicity nor nonnegativity of `f`, nor positivity of individual
weights, is needed. Both total weights in the density comparison are positive
because they are at least `u`. In particular this includes positive weights and
monotone nonnegative normalized submodular functions. -/
theorem exists_subset_weight_density {S : Finset α} {f : Finset α → ℝ}
    (hf : IsSubmodularOn S f) (h0 : f ∅ = 0) (w : α → ℝ)
    {u M : ℝ} (hu : 0 < u) (huS : u ≤ ∑ a ∈ S, w a)
    (hM : ∀ a ∈ S, w a ≤ M) :
    ∃ T ⊆ S, u ≤ ∑ a ∈ T, w a ∧ (∑ a ∈ T, w a) < u + M ∧
      f S * (∑ a ∈ T, w a) ≤ f T * (∑ a ∈ S, w a) := by
  let g : Finset α → ℝ := fun T => (∑ a ∈ S, w a) * f T - f S * ∑ a ∈ T, w a
  have hg : IsSubmodularOn S g := hf.mul_sub_sum w (hu.le.trans huS) (f S)
  have hg0 : g ∅ = 0 := by simp [g, h0]
  have hgS : 0 ≤ g S := by simp [g, mul_comm]
  obtain ⟨T, hT, hTu, hTM, hTg⟩ := exists_nonneg_subset_weight hg hg0 hgS w hu huS hM
  refine ⟨T, hT, hTu, hTM, ?_⟩
  dsimp [g] at hTg
  nlinarith only [hTg]

/-- The maximum-weight version of `exists_subset_weight_density`. The upper
bound is strict, hence in particular implies the usual non-strict bound. -/
theorem exists_subset_weight_density_max {S : Finset α} {f : Finset α → ℝ}
    (hne : S.Nonempty) (hf : IsSubmodularOn S f) (h0 : f ∅ = 0) (w : α → ℝ)
    {u : ℝ} (hu : 0 < u) (huS : u ≤ ∑ a ∈ S, w a) :
    ∃ T ⊆ S, u ≤ ∑ a ∈ T, w a ∧
      (∑ a ∈ T, w a) < u + S.sup' hne w ∧
      f S * (∑ a ∈ T, w a) ≤ f T * (∑ a ∈ S, w a) :=
  exists_subset_weight_density hf h0 w hu huS (fun _ ha => Finset.le_sup' w ha)

/-- A fractional threshold also captures the same fraction of the value,
provided the value of the ground set is nonnegative. No monotonicity is needed.
The endpoint `t = 1` is allowed. -/
theorem exists_subset_weight_fraction {S : Finset α} {f : Finset α → ℝ}
    (hf : IsSubmodularOn S f) (h0 : f ∅ = 0) (hfS : 0 ≤ f S)
    (w : α → ℝ) (hW : 0 < ∑ a ∈ S, w a)
    {M t : ℝ} (hM : ∀ a ∈ S, w a ≤ M) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ T ⊆ S, t * (∑ a ∈ S, w a) ≤ ∑ a ∈ T, w a ∧
      (∑ a ∈ T, w a) < t * (∑ a ∈ S, w a) + M ∧ t * f S ≤ f T := by
  have huS : t * (∑ a ∈ S, w a) ≤ ∑ a ∈ S, w a := by nlinarith
  obtain ⟨T, hT, hTu, hTM, hTd⟩ :=
    exists_subset_weight_density hf h0 w (mul_pos ht hW) huS hM
  refine ⟨T, hT, hTu, hTM, ?_⟩
  apply (mul_le_mul_iff_of_pos_right hW).mp
  calc
    (t * f S) * (∑ a ∈ S, w a) = f S * (t * (∑ a ∈ S, w a)) := by ring
    _ ≤ f S * (∑ a ∈ T, w a) := mul_le_mul_of_nonneg_left hTu hfS
    _ ≤ f T * (∑ a ∈ S, w a) := hTd

/- Logarithmic lcm and arithmetic specializations. -/

omit [DecidableEq α] in
/-- A finite lcm of positive natural numbers is positive, including the empty
lcm, which is one. -/
theorem lcm_pos {S : Finset α} {m : α → ℕ} (hm : ∀ a ∈ S, 0 < m a) :
    0 < S.lcm m :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun a ha => (hm a ha).ne'))

/-- The logarithm of a finite lcm of positive natural labels is submodular on
subsets of the finite ground set. No coprimality or primality is required. -/
theorem isSubmodularOn_log_lcm {S : Finset α} {m : α → ℕ}
    (hm : ∀ a ∈ S, 0 < m a) :
    IsSubmodularOn S (fun T => Real.log (↑(T.lcm m) : ℝ)) := by
  have hpos : ∀ T ⊆ S, 0 < T.lcm m :=
    fun T hT => lcm_pos (fun a ha => hm a (hT ha))
  intro A hA B hB
  have hU : A ∪ B ⊆ S := Finset.union_subset hA hB
  have hI : A ∩ B ⊆ S := Finset.inter_subset_left.trans hA
  have hd : (A ∩ B).lcm m ∣ Nat.gcd (A.lcm m) (B.lcm m) :=
    Nat.dvd_gcd (Finset.lcm_mono Finset.inter_subset_left)
      (Finset.lcm_mono Finset.inter_subset_right)
  have hle : (A ∪ B).lcm m * (A ∩ B).lcm m ≤ A.lcm m * B.lcm m := by
    rw [Finset.lcm_union]
    change Nat.lcm (A.lcm m) (B.lcm m) * (A ∩ B).lcm m ≤ _
    have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hpos A hA)) hd
    calc
      Nat.lcm (A.lcm m) (B.lcm m) * (A ∩ B).lcm m ≤
          Nat.lcm (A.lcm m) (B.lcm m) * Nat.gcd (A.lcm m) (B.lcm m) :=
        Nat.mul_le_mul_left _ hh
      _ = A.lcm m * B.lcm m := by rw [mul_comm, Nat.gcd_mul_lcm]
  have hleR : (↑((A ∪ B).lcm m) : ℝ) * (↑((A ∩ B).lcm m) : ℝ) ≤
      (↑(A.lcm m) : ℝ) * (↑(B.lcm m) : ℝ) := by exact_mod_cast hle
  have h := Real.log_le_log
    (mul_pos (Nat.cast_pos.mpr (hpos _ hU)) (Nat.cast_pos.mpr (hpos _ hI))) hleR
  rw [Real.log_mul (Nat.cast_ne_zero.mpr (hpos _ hU).ne')
      (Nat.cast_ne_zero.mpr (hpos _ hI).ne'),
    Real.log_mul (Nat.cast_ne_zero.mpr (hpos _ hA).ne')
      (Nat.cast_ne_zero.mpr (hpos _ hB).ne')] at h
  exact h

omit [DecidableEq α] in
/-- The logarithm of a finite lcm is monotone when all the natural labels
on the larger set are positive. -/
theorem log_lcm_mono {A B : Finset α} {m : α → ℕ} (hAB : A ⊆ B)
    (hm : ∀ a ∈ B, 0 < m a) :
    Real.log (↑(A.lcm m) : ℝ) ≤ Real.log (↑(B.lcm m) : ℝ) := by
  apply Real.log_le_log (Nat.cast_pos.mpr (lcm_pos (fun a ha => hm a (hAB ha))))
  exact_mod_cast Nat.le_of_dvd (lcm_pos hm) (Finset.lcm_mono hAB)

/-- Multiplicative selection with arbitrary positive lcm labels `m a` and
integer size labels `b a > 1`. `P` is any common upper bound for the size labels.
The endpoint `t = 1` is included. -/
theorem exists_subset_prod_lcm {S : Finset α} (hne : S.Nonempty)
    (b m : α → ℕ) (hb : ∀ a ∈ S, 1 < b a) (hm : ∀ a ∈ S, 0 < m a)
    {P : ℕ} (hP : ∀ a ∈ S, b a ≤ P) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ T ⊆ S,
      ((∏ a ∈ S, b a : ℕ) : ℝ) ^ t ≤ ((∏ a ∈ T, b a : ℕ) : ℝ) ∧
      ((∏ a ∈ T, b a : ℕ) : ℝ) < ((∏ a ∈ S, b a : ℕ) : ℝ) ^ t * P ∧
      (↑(S.lcm m) : ℝ) ^ t ≤ (↑(T.lcm m) : ℝ) := by
  have hb0 : ∀ a ∈ S, 0 < b a := fun a ha => lt_trans Nat.zero_lt_one (hb a ha)
  have hP0 : 0 < (P : ℝ) := by
    obtain ⟨a, ha⟩ := hne
    exact_mod_cast (hb0 a ha).trans_le (hP a ha)
  have hW : 0 < ∑ a ∈ S, Real.log (b a : ℝ) := by
    apply Finset.sum_pos _ hne
    intro a ha
    apply Real.log_pos
    exact_mod_cast hb a ha
  have hlogP : ∀ a ∈ S, Real.log (b a : ℝ) ≤ Real.log P := by
    intro a ha
    apply Real.log_le_log (Nat.cast_pos.mpr (hb0 a ha))
    exact_mod_cast hP a ha
  obtain ⟨T, hT, hlo, hhi, hval⟩ := exists_subset_weight_fraction
    (isSubmodularOn_log_lcm hm) (by simp) (Real.log_natCast_nonneg _)
    (fun a => Real.log (b a : ℝ)) hW hlogP ht ht1
  have hprod : ∀ U ⊆ S, 0 < ((∏ a ∈ U, b a : ℕ) : ℝ) := by
    intro U hU
    exact_mod_cast Finset.prod_pos (fun a ha => hb0 a (hU ha))
  have hlog : ∀ U ⊆ S,
      Real.log ((∏ a ∈ U, b a : ℕ) : ℝ) = ∑ a ∈ U, Real.log (b a : ℝ) := by
    intro U hU
    rw [Nat.cast_prod]
    apply Real.log_prod
    intro a ha
    exact Nat.cast_ne_zero.mpr (hb0 a (hU ha)).ne'
  have hSS : S ⊆ S := Finset.Subset.refl _
  rw [← hlog S hSS, ← hlog T hT] at hlo hhi
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · exact (Real.rpow_le_iff_le_log (hprod S hSS) (hprod T hT)).mpr hlo
  · apply (Real.log_lt_log_iff (hprod T hT)
        (mul_pos (Real.rpow_pos_of_pos (hprod S hSS) t) hP0)).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos (hprod S hSS) t).ne' hP0.ne',
      Real.log_rpow (hprod S hSS)]
    exact hhi
  · exact (Real.rpow_le_iff_le_log (Nat.cast_pos.mpr (lcm_pos hm))
      (Nat.cast_pos.mpr (lcm_pos (fun a ha => hm a (hT ha))))).mpr hval

/-- For a squarefree `n > 1`, select a divisor at any fractional scale while
capturing that fraction of the logarithm of its Carmichael function. Here `P`
is any upper bound on the prime divisors of `n`. The upper size bound is strict,
and the endpoint `t = 1` is allowed. -/
theorem exists_divisor_carmichael_ge_rpow_of_prime_bound {n P : ℕ}
    (hsq : Squarefree n) (hn : 1 < n)
    (hP : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ P)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ d : ℕ, d ∣ n ∧ (n : ℝ) ^ t ≤ (d : ℝ) ∧
      (d : ℝ) < (n : ℝ) ^ t * P ∧
      (ArithmeticFunction.carmichael n : ℝ) ^ t ≤
        (ArithmeticFunction.carmichael d : ℝ) := by
  have hpr : ∀ p ∈ n.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  obtain ⟨T, hT, hlo, hhi, hval⟩ := exists_subset_prod_lcm
    (Nat.nonempty_primeFactors.mpr hn) id (fun p => p - 1)
    (fun p hp => (hpr p hp).one_lt)
    (fun p hp => Nat.sub_pos_of_lt (hpr p hp).one_lt)
    (fun p hp => hP p (hpr p hp) (Nat.mem_primeFactors.mp hp).2.1) ht ht1
  simp only [id_eq, Nat.prod_primeFactors_of_squarefree hsq] at hlo hhi
  refine ⟨∏ p ∈ T, p, ?_, hlo, hhi, ?_⟩
  · simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsq] using
      Finset.prod_dvd_prod_of_subset T n.primeFactors id hT
  · simpa only [CarmichaelCertificates.carmichael_eq_primeFactors_lcm hsq,
      CarmichaelCertificates.carmichael_prime_prod (fun p hp => hpr p (hT hp))] using hval

/-- The cost-efficient divisor lemma with the largest prime factor.
For `n > 1`, `n.primeFactors.sup id` is its largest prime factor. In particular,
for every squarefree `n > 1` and `0 < t < 1`, this gives
`n^t ≤ d < n^t * P⁺(n)` and `λ(n)^t ≤ λ(d)` for some `d ∣ n`.
The theorem also covers `t = 1`. -/
theorem exists_divisor_carmichael_ge_rpow {n : ℕ} (hsq : Squarefree n) (hn : 1 < n)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ d : ℕ, d ∣ n ∧ (n : ℝ) ^ t ≤ (d : ℝ) ∧
      (d : ℝ) < (n : ℝ) ^ t * (n.primeFactors.sup id : ℕ) ∧
      (ArithmeticFunction.carmichael n : ℝ) ^ t ≤
        (ArithmeticFunction.carmichael d : ℝ) := by
  apply exists_divisor_carmichael_ge_rpow_of_prime_bound
    (P := n.primeFactors.sup id) hsq hn ?_ ht ht1
  intro p hp hpn
  exact Finset.le_sup (f := id)
    ((Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).mpr ⟨hp, hpn⟩)

end SubmodularSelection
