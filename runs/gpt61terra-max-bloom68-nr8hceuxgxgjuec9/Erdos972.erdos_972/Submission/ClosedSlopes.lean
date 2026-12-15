import Submission.Progress

/-!
# Closed prime-window sets for Erdős 972

Elementary, specification-independent facts accompanying `ClosedSlopes.md`.
The set `tail` is the literal floor-defined exceptional set.  `closedSlopes`
is the complement in `ℝ` of the *open* prime windows; it agrees with `tail`
at irrational points above one, but can differ at rational endpoints.
No theorem here settles Erdős 972.
-/

namespace Erdos972.ClosedSlopes

/-- The literal fixed-cutoff exceptional set, on the original slope domain. -/
def tail (N : ℕ) : Set ℝ :=
  {α | 1 < α ∧ ∀ p : ℕ, p.Prime → N < p → ¬ (⌊α * (p : ℝ)⌋₊).Prime}

/-- The union of the interiors of the prime-output windows. -/
def primeWindows (N : ℕ) : Set ℝ :=
  ⋃ p : ℕ, ⋃ _hp : p.Prime, ⋃ _hN : N < p,
    ⋃ q : ℕ, ⋃ _hq : q.Prime, Set.Ioo ((q : ℝ) / p) (((q : ℝ) + 1) / p)

/-- This set is genuinely closed in `ℝ`; restrict it to `(1,∞)` in the discussion. -/
def closedSlopes (N : ℕ) : Set ℝ := (primeWindows N)ᶜ

theorem primeWindows_isOpen (N : ℕ) : IsOpen (primeWindows N) := by
  unfold primeWindows
  exact isOpen_iUnion fun p => isOpen_iUnion fun _hp =>
    isOpen_iUnion fun _hN => isOpen_iUnion fun q => isOpen_iUnion fun _hq => isOpen_Ioo

theorem closedSlopes_isClosed (N : ℕ) : IsClosed (closedSlopes N) := by
  exact (primeWindows_isOpen N).isClosed_compl

theorem mem_primeWindows_iff (N : ℕ) (α : ℝ) : α ∈ primeWindows N ↔
    ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧
      (q : ℝ) / p < α ∧ α < ((q : ℝ) + 1) / p := by
  simp only [primeWindows, Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨p, hp, hn, q, hq, hlo, hhi⟩
    exact ⟨p, q, hp, hn, hq, hlo, hhi⟩
  · rintro ⟨p, q, hp, hn, hq, hlo, hhi⟩
    exact ⟨p, hp, hn, q, hq, hlo, hhi⟩

/-- A strict prime window certifies an actual prime-output input, even for
rational slopes. -/
theorem prime_of_window {α : ℝ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlo : (q : ℝ) / p < α)
    (hhi : α < ((q : ℝ) + 1) / p) : p ∈ primeSet α := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlo' : (q : ℝ) < α * (p : ℝ) := (div_lt_iff₀ hp0).1 hlo
  have hhi' : α * (p : ℝ) < (q : ℝ) + 1 := (lt_div_iff₀ hp0).1 hhi
  have hpos : 0 ≤ α * (p : ℝ) := le_trans (by positivity : (0 : ℝ) ≤ q) hlo'.le
  have hf : ⌊α * (p : ℝ)⌋₊ = q := (Nat.floor_eq_iff hpos).2 ⟨hlo'.le, hhi'⟩
  exact ⟨hp, by simpa only [hf] using hq⟩

/-- The literal set is contained in the closed prime-window surrogate. -/
theorem tail_subset_closedSlopes (N : ℕ) : tail N ⊆ closedSlopes N := by
  intro α hα
  change α ∉ primeWindows N
  intro hw
  obtain ⟨p, q, hp, hn, hq, hlo, hhi⟩ := (mem_primeWindows_iff N α).1 hw
  exact hα.2 p hp hn (prime_of_window hp hq hlo hhi).2

/-- A discrepancy at an admissible slope can only be a prime/prime lower
endpoint: the forbidden prime output is exactly equal to `α*p`. -/
theorem prime_output_at_closed_point_is_endpoint {N p : ℕ} {α : ℝ}
    (ha : 1 < α) (hclosed : α ∈ closedSlopes N) (hp : p.Prime) (hn : N < p)
    (hq : (⌊α * (p : ℝ)⌋₊).Prime) :
    α * (p : ℝ) = (⌊α * (p : ℝ)⌋₊ : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpos : 0 ≤ α * (p : ℝ) := by positivity
  have hf := (Nat.floor_eq_iff hpos).1 rfl
  by_contra heq
  have hlo : (⌊α * (p : ℝ)⌋₊ : ℝ) < α * (p : ℝ) :=
    lt_of_le_of_ne hf.1 (Ne.symm heq)
  have hwin : α ∈ primeWindows N := (mem_primeWindows_iff N α).2
    ⟨p, ⌊α * (p : ℝ)⌋₊, hp, hn, hq,
      (div_lt_iff₀ hp0).2 hlo, (lt_div_iff₀ hp0).2 hf.2⟩
  exact hclosed hwin

/-- The two definitions agree at every irrational slope in the specified domain. -/
theorem irrational_mem_closedSlopes_iff_tail {N : ℕ} {α : ℝ}
    (ha : 1 < α) (hi : Irrational α) : α ∈ closedSlopes N ↔ α ∈ tail N := by
  constructor
  · intro hclosed
    refine ⟨ha, ?_⟩
    intro p hp hn hq
    have heq := prime_output_at_closed_point_is_endpoint ha hclosed hp hn hq
    exact (hi.mul_natCast hp.ne_zero).ne_nat _ heq
  · intro htail
    exact tail_subset_closedSlopes N htail

/-- The original statement fails exactly when one fixed closed surrogate
contains an irrational slope above one. -/
theorem neg_iff_irrational_closedSlopes :
    (¬ ∀ α : ℝ, 1 < α → Irrational α → (primeSet α).Infinite) ↔
      ∃ (N : ℕ) (α : ℝ), 1 < α ∧ Irrational α ∧ α ∈ closedSlopes N := by
  rw [neg_iff_finite_tail]
  constructor
  · rintro ⟨α, ha, hi, N, ht⟩
    exact ⟨N, α, ha, hi, tail_subset_closedSlopes N ⟨ha, ht⟩⟩
  · rintro ⟨N, α, ha, hi, hc⟩
    have ht := (irrational_mem_closedSlopes_iff_tail ha hi).1 hc
    exact ⟨α, ha, hi, N, ht.2⟩

/-- Every point of the closed surrogate that is not in the literal tail is
one of the countably many prime/prime lower endpoints. -/
theorem closedSlopes_difference_endpoint {N : ℕ} {α : ℝ}
    (ha : 1 < α) (hclosed : α ∈ closedSlopes N) (hnot : α ∉ tail N) :
    ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧ p < q ∧ α = (q : ℝ) / p := by
  classical
  have hpairs : ∃ p : ℕ, p.Prime ∧ N < p ∧ (⌊α * (p : ℝ)⌋₊).Prime := by
    by_contra hn
    apply hnot
    refine ⟨ha, ?_⟩
    intro p hp hpN hq
    exact hn ⟨p, hp, hpN, hq⟩
  obtain ⟨p, hp, hpN, hq⟩ := hpairs
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have heq := prime_output_at_closed_point_is_endpoint ha hclosed hp hpN hq
  have hpq : p < ⌊α * (p : ℝ)⌋₊ := by
    have hpq' : (p : ℝ) < (⌊α * (p : ℝ)⌋₊ : ℝ) := by nlinarith
    exact_mod_cast hpq'
  refine ⟨p, ⌊α * (p : ℝ)⌋₊, hp, hpN, hq, hpq, ?_⟩
  apply (eq_div_iff (ne_of_gt hp0)).2
  exact heq

/-- Removing rational endpoints changes the closed surrogate by at most a
countable set. -/
theorem closedSlopes_difference_countable (N : ℕ) :
    (((closedSlopes N) ∩ Set.Ioi (1 : ℝ)) \ tail N).Countable := by
  apply (Set.countable_range (fun pq : ℕ × ℕ => (pq.2 : ℝ) / pq.1)).mono
  intro α hα
  obtain ⟨p, q, hp, hpN, hq, hpq, heq⟩ :=
    closedSlopes_difference_endpoint hα.1.2 hα.1.1 hα.2
  exact ⟨⟨p, q⟩, heq.symm⟩

/-- Although the literal tail need not be automatically closed, it is always
`Gδ`: it is the closed-window surrogate on `(1,∞)` minus countably many
prime/prime lower endpoints. -/
theorem tail_isGδ (N : ℕ) : IsGδ (tail N) := by
  let A : Set ℝ := closedSlopes N ∩ Set.Ioi (1 : ℝ)
  have hA : IsGδ A := (closedSlopes_isClosed N).isGδ.inter isOpen_Ioi.isGδ
  have hsub : tail N ⊆ A := by
    intro α ht
    exact ⟨tail_subset_closedSlopes N ht, ht.1⟩
  have hcount : (A \ tail N).Countable := closedSlopes_difference_countable N
  have heq : tail N = A ∩ (A \ tail N)ᶜ := by
    ext α
    constructor
    · intro ht
      exact ⟨hsub ht, fun hd => hd.2 ht⟩
    · rintro ⟨hα, hnot⟩
      by_contra ht
      exact hnot ⟨hα, ht⟩
  rw [heq]
  exact hA.inter hcount.isGδ_compl

/-- In particular, the literal tail is a Baire space even though its closedness
has not been established. -/
theorem tail_baireSpace (N : ℕ) : BaireSpace (tail N) :=
  (tail_isGδ N).baireSpace_of_t2Space_locallyCompactSpace

/-- Every prime/prime lower endpoint is absent from the literal tail. -/
theorem prime_ratio_not_tail {N p q : ℕ} (hp : p.Prime) (hn : N < p) (hq : q.Prime) :
    (q : ℝ) / p ∉ tail N := by
  intro ht
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hf : ⌊((q : ℝ) / p) * (p : ℝ)⌋₊ = q := by
    rw [div_mul_cancel₀ _ hp0, Nat.floor_natCast]
  apply ht.2 p hp hn
  rw [hf]
  exact hq

/-- A ratio `q/p > 1` of primes has a unique prime denominator, even if the
second numerator is merely a natural number. -/
theorem prime_ratio_input_unique {p q p' q' : ℕ}
    (hp : p.Prime) (hp' : p'.Prime) (hq : q.Prime) (hpq : p < q)
    (heq : (q : ℝ) / p = (q' : ℝ) / p') : p = p' := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp'0 : (p' : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  have hcross : (q : ℝ) * p' = (q' : ℝ) * p := (div_eq_div_iff hp0 hp'0).1 heq
  have hcross_nat : q * p' = q' * p := by exact_mod_cast hcross
  have hdiv : p ∣ q * p' := by
    rw [hcross_nat]
    exact Nat.dvd_mul_left p q'
  have hnot : ¬ p ∣ q := by
    intro hd
    have heqpq := (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
    omega
  have hpdivp' : p ∣ p' := ((Nat.Prime.dvd_mul hp).1 hdiv).resolve_left hnot
  exact (Nat.prime_dvd_prime_iff_eq hp hp').1 hpdivp'

/-- If a closed-surrogate survivor is a prime lower endpoint, its only
possible prime-output input above the original cutoff is this denominator.
Moving the cutoff to the denominator puts the slope in the literal tail. -/
theorem endpoint_survives_at_input_cutoff {N p q : ℕ} {α : ℝ}
    (ha : 1 < α) (hc : α ∈ closedSlopes N)
    (hp : p.Prime) (hpN : N < p) (hq : q.Prime) (hpq : p < q)
    (haeq : α = (q : ℝ) / p) : α ∈ tail p := by
  refine ⟨ha, ?_⟩
  intro p' hp' hpp' hqfloor
  have hp'N : N < p' := lt_trans hpN hpp'
  have hprod := prime_output_at_closed_point_is_endpoint ha hc hp' hp'N hqfloor
  have hp'0 : (p' : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  have haeq' : α = (⌊α * (p' : ℝ)⌋₊ : ℝ) / p' := (eq_div_iff hp'0).2 hprod
  have hpp'eq : p = p' := prime_ratio_input_unique hp hp' hq hpq (haeq.symm.trans haeq')
  omega

/-- Every closed-surrogate survivor belongs to a literal tail after possibly
moving the cutoff past a unique endpoint input. -/
theorem closedSlopes_mem_some_tail {N : ℕ} {α : ℝ}
    (ha : 1 < α) (hc : α ∈ closedSlopes N) : ∃ M, α ∈ tail M := by
  by_cases ht : α ∈ tail N
  · exact ⟨N, ht⟩
  · obtain ⟨p, q, hp, hpN, hq, hpq, heq⟩ := closedSlopes_difference_endpoint ha hc ht
    exact ⟨p, endpoint_survives_at_input_cutoff ha hc hp hpN hq hpq heq⟩

/-- The endpoint discrepancy can change a fixed tail, but it disappears
after taking the union over all cutoffs. -/
theorem union_tail_eq_union_closedSlopes_above_one :
    (⋃ N : ℕ, tail N) = ⋃ N : ℕ, closedSlopes N ∩ Set.Ioi (1 : ℝ) := by
  ext α
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioi]
  constructor
  · rintro ⟨N, ht⟩
    exact ⟨N, tail_subset_closedSlopes N ht, ht.1⟩
  · rintro ⟨N, hc, ha⟩
    exact closedSlopes_mem_some_tail ha hc

/-- The closed and literal versions agree whenever the slope is not a
prime/prime lower endpoint for any allowed input. -/
theorem closedSlopes_iff_tail_of_no_endpoint {N : ℕ} {α : ℝ} (ha : 1 < α)
    (hno : ∀ p q : ℕ, p.Prime → N < p → q.Prime → p < q →
      α ≠ (q : ℝ) / p) : α ∈ closedSlopes N ↔ α ∈ tail N := by
  constructor
  · intro hclosed
    by_contra htail
    obtain ⟨p, q, hp, hpN, hq, hpq, heq⟩ :=
      closedSlopes_difference_endpoint ha hclosed htail
    exact hno p q hp hpN hq hpq heq
  · intro ht
    exact tail_subset_closedSlopes N ht

/-- Uncountability of one fixed closed surrogate above one would give the
required irrational fixed-cutoff counterexample. -/
theorem uncountable_closedSlopes_gives_irrational_tail (N : ℕ)
    (hunc : ¬ ((closedSlopes N) ∩ Set.Ioi (1 : ℝ)).Countable) :
    ∃ α : ℝ, 1 < α ∧ Irrational α ∧ α ∈ tail N := by
  classical
  by_contra h
  have hsub : (closedSlopes N) ∩ Set.Ioi (1 : ℝ) ⊆
      Set.range (fun q : ℚ => (q : ℝ)) := by
    intro α hα
    by_contra hnot
    have hi : Irrational α := hnot
    exact h ⟨α, hα.2, hi, (irrational_mem_closedSlopes_iff_tail hα.2 hi).1 hα.1⟩
  exact hunc ((Set.countable_range (fun q : ℚ => (q : ℝ))).mono hsub)


/-- In particular, a proof of this uncountability for one fixed cutoff would
negate the universal Erdős 972 statement. The uncountability is an assumption,
not established here. -/
theorem uncountable_closedSlopes_disproves (N : ℕ)
    (hunc : ¬ ((closedSlopes N) ∩ Set.Ioi (1 : ℝ)).Countable) :
    ¬ ∀ α : ℝ, 1 < α → Irrational α → (primeSet α).Infinite := by
  obtain ⟨α, ha, hi, ht⟩ := uncountable_closedSlopes_gives_irrational_tail N hunc
  exact neg_iff_finite_tail.2 ⟨α, ha, hi, N, ht.2⟩

/-- Every integer at least two survives all prime inputs. -/
theorem integer_mem_tail (N m : ℕ) (hm : 2 ≤ m) : (m : ℝ) ∈ tail N := by
  refine ⟨by exact_mod_cast (show 1 < m by omega), ?_⟩
  intro p hp hn hq
  have hempty := integer_slope_empty m hm
  have hmem : p ∈ primeSet (m : ℝ) := ⟨hp, hq⟩
  rw [hempty] at hmem
  exact hmem

theorem integer_mem_closedSlopes (N m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) ∈ closedSlopes N := tail_subset_closedSlopes N (integer_mem_tail N m hm)

/-- A proof that every rational point of one literal tail is nonisolated would
negate Erdős 972. The nonisolation premise is not established here. -/
theorem rational_nonisolated_tail_disproves (N : ℕ)
    (hno : ∀ α ∈ tail N, ¬ Irrational α →
      ∀ U ∈ nhds α, ∃ β ∈ U ∩ tail N, β ≠ α) :
    ¬ ∀ α : ℝ, 1 < α → Irrational α → (primeSet α).Infinite := by
  classical
  intro hall
  have hrat : ∀ α ∈ tail N, ¬ Irrational α := by
    intro α ht hi
    exact (neg_iff_finite_tail.2 ⟨α, ht.1, hi, N, ht.2⟩) hall
  have hcount : (tail N).Countable := by
    apply (Set.countable_range (fun q : ℚ => (q : ℝ))).mono
    intro α hα
    by_contra hn
    exact hrat α hα hn
  let : Countable (tail N) := hcount.to_subtype
  let : BaireSpace (tail N) := tail_baireSpace N
  let : Nonempty (tail N) := ⟨⟨(2 : ℝ), integer_mem_tail N 2 (by decide)⟩⟩
  have hcover : (⋃ x : tail N, ({x} : Set (tail N))) = Set.univ := by
    ext x
    simp
  obtain ⟨a, b, hb⟩ := nonempty_interior_of_iUnion_of_closed
    (fun _ : tail N => isClosed_singleton) hcover
  have hba : b = a := by
    simpa only [Set.mem_singleton_iff] using (interior_subset hb)
  subst b
  have hopen : IsOpen ({a} : Set (tail N)) := by
    have hsub : ({a} : Set (tail N)) ⊆ interior ({a} : Set (tail N)) :=
      Set.singleton_subset_iff.2 hb
    have heq : interior ({a} : Set (tail N)) = {a} := Set.Subset.antisymm interior_subset hsub
    rw [← heq]
    exact isOpen_interior
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
  have haU : a.val ∈ U := by
    have ha : a ∈ ((Subtype.val : tail N → ℝ) ⁻¹' U) := by rw [hUeq]; simp
    exact ha
  obtain ⟨β, ⟨hβU, hβt⟩, hne⟩ :=
    hno a.val a.property (hrat a.val a.property) U (hU.mem_nhds haU)
  have hβ' : (⟨β, hβt⟩ : tail N) ∈ ({a} : Set (tail N)) := by
    rw [← hUeq]
    exact hβU
  have heq : (⟨β, hβt⟩ : tail N) = a := Set.mem_singleton_iff.1 hβ'
  exact hne (congrArg Subtype.val heq)

/-- Every finite stage has a whole interval of survivors adjacent to every
integer slope; the width can nevertheless shrink to zero. -/
theorem finite_stage_integer_interval (m L : ℕ) (hm : 2 ≤ m) {α : ℝ}
    (hlo : (m : ℝ) ≤ α) (hhi : α ≤ (m : ℝ) + 1 / ((L : ℝ) + 1)) :
    ∀ p : ℕ, p.Prime → p ≤ L → ¬ (⌊α * (p : ℝ)⌋₊).Prime := by
  intro p hp hpL hprime
  have hpL' : (p : ℝ) ≤ L := by exact_mod_cast hpL
  have hden : 0 < (L : ℝ) + 1 := by positivity
  have hd : 0 ≤ α - (m : ℝ) := sub_nonneg.mpr hlo
  have hdb : α - (m : ℝ) ≤ 1 / ((L : ℝ) + 1) := by linarith
  have hfrac : (p : ℝ) / ((L : ℝ) + 1) < 1 :=
    (div_lt_iff₀ hden).2 (by linarith)
  have hdp : (α - (m : ℝ)) * (p : ℝ) < 1 := calc
    _ ≤ (1 / ((L : ℝ) + 1)) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right hdb (by positivity)
    _ = (p : ℝ) / ((L : ℝ) + 1) := by ring
    _ < 1 := hfrac
  have hα : (0 : ℝ) ≤ α := le_trans (Nat.cast_nonneg m) hlo
  have hprod : 0 ≤ (α - (m : ℝ)) * (p : ℝ) := mul_nonneg hd (by positivity)
  have hf : ⌊α * (p : ℝ)⌋₊ = m * p := by
    apply (Nat.floor_eq_iff (mul_nonneg hα (by positivity))).2
    push_cast
    constructor <;> nlinarith
  rw [hf] at hprime
  exact Nat.not_prime_mul (by omega) hp.ne_one hprime

/-- A completely explicit one-sided gap at an integer survivor. -/
theorem two_left_gap {α : ℝ} (hlo : (5 : ℝ) / 3 < α) (hhi : α < 2) :
    α ∉ closedSlopes 2 := by
  intro hclosed
  apply hclosed
  apply (mem_primeWindows_iff 2 α).2
  refine ⟨3, 5, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hlo
  · norm_num at *
    linarith

/-- Dirichlet's theorem actually supplies infinitely many integer survivors
with a prime window ending at them: for any fixed prime input `p > N`, choose
`q ≡ -1 (mod p)` and put `m=(q+1)/p`. -/
theorem arbitrarily_large_integer_left_gaps {N p : ℕ} (hp : p.Prime) (hN : N < p) :
    ∀ M : ℕ, ∃ m > M, 2 ≤ m ∧ ∃ q : ℕ, q.Prime ∧ q + 1 = m * p ∧
      ∀ α : ℝ, (m : ℝ) - 1 / (p : ℝ) < α → α < m → α ∉ closedSlopes N := by
  intro M
  have hp1 : 1 ≤ p := by have := hp.two_le; omega
  have hcop : (p - 1).Coprime p :=
    (Nat.coprime_self_sub_left hp1).2 (by simp)
  obtain ⟨q, hqbig, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (p * (M + 2)) hp.ne_zero hcop
  have hrem : q % p = p - 1 := by
    have hlt : p - 1 < p := by have := hp.two_le; omega
    change q % p = (p - 1) % p at hmod
    simpa [Nat.mod_eq_of_lt hlt] using hmod
  have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.two_le; omega)
  have hdiv : p ∣ q + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.2
    rw [Nat.add_mod, hrem, hone, Nat.sub_add_cancel hp1, Nat.mod_self]
  obtain ⟨m, hm⟩ := hdiv
  have hmp : q + 1 = m * p := by simpa [mul_comm] using hm
  have hmbig : M < m := by
    have hp0 := hp.pos
    nlinarith
  have hm2 : 2 ≤ m := by
    have hp0 := hp.pos
    nlinarith
  refine ⟨m, hmbig, hm2, q, hq, hmp, ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hmp' : (q : ℝ) + 1 = (m : ℝ) * (p : ℝ) := by exact_mod_cast hmp
  have htop : ((q : ℝ) + 1) / (p : ℝ) = m :=
    (div_eq_iff (ne_of_gt hp0)).2 hmp'
  have hbottom : (q : ℝ) / (p : ℝ) = (m : ℝ) - 1 / (p : ℝ) := by
    calc
      _ = ((q : ℝ) + 1) / (p : ℝ) - 1 / (p : ℝ) := by ring
      _ = _ := by rw [htop]
  intro α hlo hhi hclosed
  apply hclosed
  apply (mem_primeWindows_iff N α).2
  refine ⟨p, q, hp, hN, hq, ?_, ?_⟩
  · rwa [hbottom]
  · rwa [htop]


/-- The only simultaneous lower/upper endpoint from the same prime input is
already covered by the distinct window `(7/5,8/5)` when `N < 2`. -/
theorem three_halves_not_closedSlopes_of_small_cutoff (N : ℕ) (hN : N < 2) :
    (3 : ℝ) / 2 ∉ closedSlopes N := by
  intro hclosed
  apply hclosed
  apply (mem_primeWindows_iff N ((3 : ℝ) / 2)).2
  refine ⟨5, 7, by norm_num, by omega, by norm_num, ?_, ?_⟩ <;> norm_num


/-- Above slope one, a prime-window upper endpoint and a prime-window lower
endpoint can coincide only at `3/2`, using the primes `2` and `3`. -/
theorem coincident_prime_endpoints_only {p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hgreater : p₂ < q₂) (hcross : (q₁ + 1) * p₂ = q₂ * p₁) :
    p₁ = 2 ∧ p₂ = 2 ∧ q₁ = 2 ∧ q₂ = 3 := by
  have hd : p₂ ∣ q₂ * p₁ := by
    refine ⟨q₁ + 1, ?_⟩
    rw [← hcross]
    ring
  have hnot : ¬ p₂ ∣ q₂ := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq hp₂ hq₂).1 h
    omega
  have hd' : p₂ ∣ p₁ := ((Nat.Prime.dvd_mul hp₂).1 hd).resolve_left hnot
  have hpeq : p₂ = p₁ := (Nat.prime_dvd_prime_iff_eq hp₂ hp₁).1 hd'
  have hqeq : q₁ + 1 = q₂ := by
    rw [← hpeq] at hcross
    have hp0 := hp₂.pos
    nlinarith
  have hq₁2 : q₁ = 2 := by
    rcases hq₁.eq_two_or_odd with htwo | hodd
    · exact htwo
    · rcases hq₂.eq_two_or_odd with htwo | hodd₂ <;>
        have hlow := hq₁.two_le <;> omega
  have hq₂3 : q₂ = 3 := by omega
  have hp₂2 : p₂ = 2 := by
    have hlow := hp₂.two_le
    omega
  exact ⟨by omega, hp₂2, hq₁2, hq₂3⟩

/-- A single literal floor constraint already has a missing limit point:
`(5/2)-1/(n+1)` has composite floor `4` for all `n ≥ 1`, but the limiting
floor is the prime `5`. This does not claim the full infinite tail is nonclosed. -/
theorem single_prime_floor_constraint_not_closed :
    ¬ IsClosed {α : ℝ | ¬ (⌊α * (2 : ℝ)⌋₊).Prime} := by
  intro hc
  have ht : Filter.Tendsto (fun n : ℕ => (5 : ℝ) / 2 - 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds ((5 : ℝ) / 2)) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      (5 : ℝ) / 2 - 1 / ((n : ℝ) + 1) ∈
        {α : ℝ | ¬ (⌊α * (2 : ℝ)⌋₊).Prime} := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hinvpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hd
    have hhi : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpos : 0 ≤ ((5 : ℝ) / 2 - 1 / ((n : ℝ) + 1)) * 2 := by linarith
    have hf : ⌊((5 : ℝ) / 2 - 1 / ((n : ℝ) + 1)) * 2⌋₊ = 4 := by
      apply (Nat.floor_eq_iff hpos).2
      constructor <;> norm_num at hhi ⊢ <;> linarith
    change ¬ (⌊((5 : ℝ) / 2 - 1 / ((n : ℝ) + 1)) * 2⌋₊).Prime
    rw [hf]
    norm_num
  have hlim := hc.mem_of_tendsto ht hevent
  norm_num at hlim


private theorem floor_three_halves (p : ℕ) :
    ⌊((3 : ℝ) / 2) * (p : ℝ)⌋₊ = 3 * p / 2 := by
  have he : ((3 : ℝ) / 2) * (p : ℝ) = ((3 * p : ℕ) : ℝ) / (2 : ℕ) := by
    push_cast
    ring
  rw [he, Nat.floor_div_eq_div]

/-- The rational slope `3/2` is governed by a genuine two-linear-prime-form
problem, rather than Dirichlet's theorem on either form separately. -/
theorem mem_primeSet_three_halves_iff (p : ℕ) :
    p ∈ primeSet ((3 : ℝ) / 2) ↔ p = 2 ∨ ∃ n : ℕ,
      p = 4 * n + 1 ∧ (4 * n + 1).Prime ∧ (6 * n + 1).Prime := by
  constructor
  · rintro ⟨hp, hq⟩
    rcases hp.eq_two_or_odd with htwo | hodd
    · exact Or.inl htwo
    · right
      let n := p / 4
      by_cases hm : p % 4 = 1
      · have he : p = 4 * n + 1 := by dsimp [n]; omega
        refine ⟨n, he, he ▸ hp, ?_⟩
        rw [floor_three_halves] at hq
        have hf : 3 * p / 2 = 6 * n + 1 := by dsimp [n]; omega
        simpa only [hf] using hq
      · have hm3 : p % 4 = 3 := by omega
        rw [floor_three_halves] at hq
        have hf : 3 * p / 2 = 2 * (3 * n + 2) := by dsimp [n]; omega
        rw [hf] at hq
        exact False.elim ((Nat.not_prime_mul (by decide) (by omega)) hq)
  · rintro (rfl | ⟨n, rfl, hp, hq⟩)
    · change (2 : ℕ).Prime ∧ (⌊((3 : ℝ) / 2) * (2 : ℝ)⌋₊).Prime
      norm_num
    · refine ⟨hp, ?_⟩
      rw [floor_three_halves]
      have hf : 3 * (4 * n + 1) / 2 = 6 * n + 1 := by omega
      simpa only [hf] using hq

/-- For a cutoff at least two, membership is exactly the absence of all
sufficiently large pairs `(4n+1,6n+1)`. -/
theorem three_halves_mem_tail_iff (N : ℕ) (hN : 2 ≤ N) :
    (3 : ℝ) / 2 ∈ tail N ↔ ∀ n : ℕ, N < 4 * n + 1 →
      ¬ ((4 * n + 1).Prime ∧ (6 * n + 1).Prime) := by
  constructor
  · intro ht n hn hpair
    have hm : 4 * n + 1 ∈ primeSet ((3 : ℝ) / 2) :=
      (mem_primeSet_three_halves_iff _).2 (Or.inr ⟨n, rfl, hpair.1, hpair.2⟩)
    exact ht.2 (4 * n + 1) hpair.1 hn hm.2
  · intro h
    refine ⟨by norm_num, ?_⟩
    intro p hp hn hq
    have hm : p ∈ primeSet ((3 : ℝ) / 2) := ⟨hp, hq⟩
    rcases (mem_primeSet_three_halves_iff p).1 hm with htwo | ⟨n, he, hp', hq'⟩
    · omega
    · subst p
      exact h n hn ⟨hp', hq'⟩

/-- Once the input `2` is excluded, `3/2` cannot be a lower prime/prime
endpoint. Its closed-surrogate membership is exactly its literal membership. -/
theorem three_halves_mem_closedSlopes_iff_tail (N : ℕ) (hN : 2 ≤ N) :
    (3 : ℝ) / 2 ∈ closedSlopes N ↔ (3 : ℝ) / 2 ∈ tail N := by
  apply closedSlopes_iff_tail_of_no_endpoint (by norm_num)
  intro p q hp hpN hq hpq heq
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcross : (3 : ℝ) * p = 2 * q := by
    have heq' := (eq_div_iff hp0).1 heq
    nlinarith
  have hcross_nat : 3 * p = 2 * q := by exact_mod_cast hcross
  have hdiv : p ∣ 2 * q := ⟨3, by omega⟩
  have hnot : ¬ p ∣ q := by
    intro hd
    have heqpq := (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
    omega
  have hpdivtwo : p ∣ 2 := ((Nat.Prime.dvd_mul hp).1 hdiv).resolve_right hnot
  have heqtwo : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hpdivtwo
  omega

/-- The same prime-pair reduction applies directly to the closed surrogate. -/
theorem three_halves_mem_closedSlopes_iff (N : ℕ) (hN : 2 ≤ N) :
    (3 : ℝ) / 2 ∈ closedSlopes N ↔ ∀ n : ℕ, N < 4 * n + 1 →
      ¬ ((4 * n + 1).Prime ∧ (6 * n + 1).Prime) :=
  (three_halves_mem_closedSlopes_iff_tail N hN).trans (three_halves_mem_tail_iff N hN)

#print axioms closedSlopes_isClosed
#print axioms irrational_mem_closedSlopes_iff_tail
#print axioms neg_iff_irrational_closedSlopes
#print axioms closedSlopes_difference_endpoint
#print axioms closedSlopes_difference_countable
#print axioms prime_ratio_input_unique
#print axioms endpoint_survives_at_input_cutoff
#print axioms union_tail_eq_union_closedSlopes_above_one
#print axioms closedSlopes_iff_tail_of_no_endpoint
#print axioms tail_isGδ
#print axioms tail_baireSpace
#print axioms rational_nonisolated_tail_disproves
#print axioms uncountable_closedSlopes_gives_irrational_tail
#print axioms uncountable_closedSlopes_disproves
#print axioms finite_stage_integer_interval
#print axioms arbitrarily_large_integer_left_gaps
#print axioms coincident_prime_endpoints_only
#print axioms single_prime_floor_constraint_not_closed
#print axioms three_halves_mem_tail_iff
#print axioms three_halves_mem_closedSlopes_iff

end Erdos972.ClosedSlopes
