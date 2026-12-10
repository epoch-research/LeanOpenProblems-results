import Submission.PrimeCoverEquivalence

/-!
# An exact finite cost for prime covers

An assignment `R : Fin L → Fin (L + 1)` selects a prime `p < L` precisely when
`R p < p`, and then uses that value as its residue modulo `p`. Values at
nonprimes are ignored, and values at least `p` mean that `p` is unused. In
particular, the constant value `L` leaves every prime unused.

The cost of an assignment is the number of selected primes plus the number of
uncovered positions in `[0,L)`. Large primes can cover at most one such position.
Conversely, every uncovered position can be covered by a fresh prime at least
`L`. Thus minimizing this explicitly finite cost gives exactly the least number
of primes in an arbitrary prime cover, with no restriction on their sizes.

This file imports neither `Submission.Spec` nor any conjectural assertion. It
is a finite reduction, not a proof of a quadratic Jacobsthal bound.
-/

namespace PrimeCoverCost

/-- A finite choice of either one residue or an unused marker for every `p < L`.
Only prime indices with value strictly below the index are selected. -/
abbrev Assignment (L : ℕ) := Fin L → Fin (L + 1)

/-- The value of an assignment at a natural index; indices outside its domain
are given the unused sentinel `L`. -/
def residue {L : ℕ} (R : Assignment L) (p : ℕ) : ℕ :=
  if h : p < L then (R ⟨p, h⟩).val else L

/-- The selected primes, all strictly below `L`. -/
def selected {L : ℕ} (R : Assignment L) : Finset ℕ :=
  (Finset.range L).filter (fun p => Nat.Prime p ∧ residue R p < p)

/-- The positions not covered by any selected residue class. -/
def uncovered {L : ℕ} (R : Assignment L) : Finset ℕ :=
  (Finset.range L).filter
    (fun i => ¬ ∃ p ∈ selected R, (p : ℤ) ∣ (i : ℤ) - (residue R p : ℤ))

/-- One unit per selected small prime and one per uncovered position. -/
def assignmentCost {L : ℕ} (R : Assignment L) : ℕ :=
  (selected R).card + (uncovered R).card

/-- The assignment leaving every prime unused, including when `L = 0`. -/
def allUnused (L : ℕ) : Assignment L := fun _ => ⟨L, Nat.lt_succ_self L⟩

@[simp] theorem residue_of_lt {L p : ℕ} (R : Assignment L) (hp : p < L) :
    residue R p = (R ⟨p, hp⟩).val := by
  simp [residue, hp]

@[simp] theorem mem_selected {L p : ℕ} (R : Assignment L) :
    p ∈ selected R ↔ p < L ∧ Nat.Prime p ∧ residue R p < p := by
  simp [selected]

@[simp] theorem mem_uncovered {L i : ℕ} (R : Assignment L) :
    i ∈ uncovered R ↔ i < L ∧
      ¬ ∃ p ∈ selected R, (p : ℤ) ∣ (i : ℤ) - (residue R p : ℤ) := by
  simp [uncovered]

@[simp] theorem residue_allUnused (L p : ℕ) : residue (allUnused L) p = L := by
  simp [residue, allUnused]

@[simp] theorem selected_allUnused (L : ℕ) : selected (allUnused L) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpL, _, hLp⟩ := (mem_selected _).mp hp
  simp only [residue_allUnused] at hLp
  omega

@[simp] theorem uncovered_allUnused (L : ℕ) :
    uncovered (allUnused L) = Finset.range L := by
  simp [uncovered]

@[simp] theorem assignmentCost_allUnused (L : ℕ) :
    assignmentCost (allUnused L) = L := by
  simp [assignmentCost]

/-- A modulus at least the interval length covers at most one position of the
interval in any fixed residue class. Primality is not needed for this fact. -/
theorem eq_of_large_dvd {L p i j : ℕ} {a : ℤ} (hp : L ≤ p)
    (hi : i < L) (hj : j < L)
    (hdi : (p : ℤ) ∣ (i : ℤ) - a) (hdj : (p : ℤ) ∣ (j : ℤ) - a) :
    i = j := by
  have hd : (p : ℤ) ∣ (j : ℤ) - (i : ℤ) := by
    have heq : (j : ℤ) - (i : ℤ) = ((j : ℤ) - a) - ((i : ℤ) - a) := by ring
    rw [heq]
    exact dvd_sub hdj hdi
  exact (Nat.modEq_iff_dvd.mpr hd).eq_of_lt_of_lt (hi.trans_le hp) (hj.trans_le hp)

/-- Adding one fresh prime per member of a finite set preserves the original
residues and increases cardinality by exactly the size of that set. All added
primes can be required to be at least `L`. -/
theorem exists_extension (L : ℕ) (s : Finset ℕ) (r : ℕ → ℤ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (u : Finset ℕ) :
    ∃ t : Finset ℕ, ∃ r' : ℕ → ℤ,
      s ⊆ t ∧ t.card = s.card + u.card ∧
      (∀ p ∈ t, Nat.Prime p) ∧
      (∀ p ∈ s, r' p = r p) ∧
      (∀ p ∈ t, p ∈ s ∨ L ≤ p) ∧
      ∀ i ∈ u, ∃ p ∈ t, (p : ℤ) ∣ (i : ℤ) - r' p := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      exact ⟨s, r, Finset.Subset.refl _, by simp, hprime,
        (fun _ _ => rfl), (fun _ hp => Or.inl hp), by simp⟩
  | @insert i u hi ih =>
      obtain ⟨t, r', hst, hcard, htprime, hr, hlarge, hu⟩ := ih
      obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max L (t.sup id + 1))
      have hpL : L ≤ p := (le_max_left _ _).trans hbound
      have hpt : p ∉ t := by
        intro hpt
        have hle : p ≤ t.sup id := Finset.le_sup (f := id) hpt
        have := (le_max_right L (t.sup id + 1)).trans hbound
        omega
      let r'' : ℕ → ℤ := fun q => if q = p then (i : ℤ) else r' q
      have hr'' : ∀ q ∈ t, r'' q = r' q := by
        intro q hq
        have hqp : q ≠ p := fun h => hpt (h ▸ hq)
        simp [r'', hqp]
      refine ⟨insert p t, r'', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hst.trans (Finset.subset_insert _ _)
      · rw [Finset.card_insert_of_notMem hpt, Finset.card_insert_of_notMem hi, hcard]
        omega
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp
        · exact htprime q hq
      · intro q hq
        exact (hr'' q (hst hq)).trans (hr q hq)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Or.inr hpL
        · exact hlarge q hq
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨p, Finset.mem_insert_self _ _, by simp [r'']⟩
        · obtain ⟨q, hq, hd⟩ := hu j hj
          exact ⟨q, Finset.mem_insert_of_mem hq, by simpa only [hr'' q hq] using hd⟩

/-- Every finite assignment extends to a prime cover with exactly its cost in
primes. The additional primes are distinct, fresh, and at least `L`. -/
theorem assignment_exists_cover {L : ℕ} (R : Assignment L) :
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card = assignmentCost R ∧ (∀ p ∈ s, Nat.Prime p) ∧
      PrimeCoverBasic.Covers s r L := by
  classical
  have hprime : ∀ p ∈ selected R, Nat.Prime p :=
    fun _ hp => ((mem_selected R).mp hp).2.1
  obtain ⟨s, r, hsub, hcard, hsprime, hr, _, hu⟩ :=
    exists_extension L (selected R) (fun p => (residue R p : ℤ)) hprime (uncovered R)
  refine ⟨s, r, hcard, hsprime, ?_⟩
  intro i hi
  by_cases hu' : i ∈ uncovered R
  · exact hu i hu'
  · have hc : ∃ p ∈ selected R, (p : ℤ) ∣ (i : ℤ) - (residue R p : ℤ) := by
      by_contra hc
      exact hu' ((mem_uncovered R).mpr ⟨hi, hc⟩)
    obtain ⟨p, hp, hd⟩ := hc
    exact ⟨p, hsub hp, by simpa only [hr p hp] using hd⟩

/-- The canonical nonnegative representative of an integer residue modulo `p`. -/
def canonicalResidue (p : ℕ) (a : ℤ) : ℕ := (a % (p : ℤ)).toNat

theorem canonicalResidue_lt {p : ℕ} (hp : 0 < p) (a : ℤ) :
    canonicalResidue p a < p := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  exact (Int.toNat_lt (Int.emod_nonneg a (ne_of_gt hp'))).mpr
    (Int.emod_lt_of_pos a hp')

theorem canonicalResidue_modEq {p : ℕ} (hp : 0 < p) (a : ℤ) :
    Int.ModEq (p : ℤ) (canonicalResidue p a : ℤ) a := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rw [canonicalResidue, Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hp'))]
  exact Int.mod_modEq _ _

/-- Canonical representatives preserve exactly the original integer residue
class, including when the original residue is negative. -/
theorem dvd_sub_canonicalResidue_iff {p : ℕ} (hp : 0 < p) (a i : ℤ) :
    (p : ℤ) ∣ i - (canonicalResidue p a : ℤ) ↔ (p : ℤ) ∣ i - a := by
  constructor
  · intro h
    exact Int.modEq_iff_dvd.mp
      ((canonicalResidue_modEq hp a).symm.trans (Int.modEq_iff_dvd.mpr h))
  · intro h
    exact Int.modEq_iff_dvd.mp
      ((canonicalResidue_modEq hp a).trans (Int.modEq_iff_dvd.mpr h))

/-- Keep exactly the primes of `s` below `L`, replacing each integer residue by
its canonical representative. This definition is computable. -/
def assignmentOfCover (L : ℕ) (s : Finset ℕ) (r : ℕ → ℤ)
    (hprime : ∀ p ∈ s, Nat.Prime p) : Assignment L :=
  fun p => if h : p.val ∈ s then
    ⟨canonicalResidue p.val (r p.val),
      (canonicalResidue_lt (hprime p.val h).pos _).trans
        (Nat.lt_succ_of_lt p.isLt)⟩
  else ⟨L, Nat.lt_succ_self L⟩

@[simp] theorem residue_assignmentOfCover_mem {L p : ℕ} (s : Finset ℕ) (r : ℕ → ℤ)
    (hprime : ∀ q ∈ s, Nat.Prime q) (hpL : p < L) (hp : p ∈ s) :
    residue (assignmentOfCover L s r hprime) p = canonicalResidue p (r p) := by
  simp [residue, hpL, assignmentOfCover, hp]

@[simp] theorem residue_assignmentOfCover_notMem {L p : ℕ} (s : Finset ℕ)
    (r : ℕ → ℤ) (hprime : ∀ q ∈ s, Nat.Prime q) (hp : p ∉ s) :
    residue (assignmentOfCover L s r hprime) p = L := by
  by_cases hpL : p < L <;> simp [residue, hpL, assignmentOfCover, hp]

@[simp] theorem selected_assignmentOfCover (L : ℕ) (s : Finset ℕ) (r : ℕ → ℤ)
    (hprime : ∀ p ∈ s, Nat.Prime p) :
    selected (assignmentOfCover L s r hprime) = s.filter (fun p => p < L) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpL, _, hres⟩ := (mem_selected _).mp hp
    have hps : p ∈ s := by
      by_contra hps
      rw [residue_assignmentOfCover_notMem s r hprime hps] at hres
      omega
    exact Finset.mem_filter.mpr ⟨hps, hpL⟩
  · intro hp
    obtain ⟨hps, hpL⟩ := Finset.mem_filter.mp hp
    refine (mem_selected _).mpr ⟨hpL, hprime p hps, ?_⟩
    rw [residue_assignmentOfCover_mem s r hprime hpL hps]
    exact canonicalResidue_lt (hprime p hps).pos _

/-- After keeping all the original small primes, every still-uncovered position
must be covered by an original prime at least `L`. Such a prime cannot serve two
different positions, giving the exact finite cardinality bound. -/
theorem uncovered_assignmentOfCover_card_le {L : ℕ} (s : Finset ℕ) (r : ℕ → ℤ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (hcover : PrimeCoverBasic.Covers s r L) :
    (uncovered (assignmentOfCover L s r hprime)).card ≤
      (s.filter (fun p => L ≤ p)).card := by
  classical
  let R := assignmentOfCover L s r hprime
  have hbad : ∀ i : {i : ℕ // i ∈ uncovered R},
      ∃ p : {p : ℕ // p ∈ s.filter (fun p => L ≤ p)},
        (p.val : ℤ) ∣ (i.val : ℤ) - r p.val := by
    intro i
    obtain ⟨hiL, hi⟩ := (mem_uncovered R).mp i.property
    obtain ⟨p, hps, hd⟩ := hcover i.val hiL
    have hpL : L ≤ p := by
      by_contra hpL
      have hplt : p < L := by omega
      apply hi
      have hsmall : p ∈ selected R := by
        change p ∈ selected (assignmentOfCover L s r hprime)
        rw [selected_assignmentOfCover]
        exact Finset.mem_filter.mpr ⟨hps, hplt⟩
      refine ⟨p, hsmall, ?_⟩
      have hres : residue R p = canonicalResidue p (r p) :=
        residue_assignmentOfCover_mem s r hprime hplt hps
      rw [hres]
      exact (dvd_sub_canonicalResidue_iff (hprime p hps).pos _ _).mpr hd
    exact ⟨⟨p, Finset.mem_filter.mpr ⟨hps, hpL⟩⟩, hd⟩
  choose f hf using hbad
  change (uncovered R).card ≤ (s.filter (fun p => L ≤ p)).card
  apply Finset.card_le_card_of_injective (f := f)
  intro i j hij
  apply Subtype.ext
  have hdj := hf j
  rw [← hij] at hdj
  exact eq_of_large_dvd (Finset.mem_filter.mp (f i).property).2
    ((mem_uncovered R).mp i.property).1 ((mem_uncovered R).mp j.property).1
    (hf i) hdj

/-- Normalizing an arbitrary prime cover gives a finite assignment whose cost
is no larger than the number of primes in the cover. -/
theorem assignmentOfCover_cost_le {L : ℕ} (s : Finset ℕ) (r : ℕ → ℤ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (hcover : PrimeCoverBasic.Covers s r L) :
    assignmentCost (assignmentOfCover L s r hprime) ≤ s.card := by
  unfold assignmentCost
  rw [selected_assignmentOfCover]
  calc
    (s.filter (fun p => p < L)).card +
        (uncovered (assignmentOfCover L s r hprime)).card ≤
        (s.filter (fun p => p < L)).card + (s.filter (fun p => L ≤ p)).card :=
      Nat.add_le_add_left (uncovered_assignmentOfCover_card_le s r hprime hcover) _
    _ = s.card := by
      simpa only [not_lt] using
        (Finset.card_filter_add_card_filter_not (s := s) (fun p => p < L))

/-- Exact finite reduction before taking a minimum. The left side ranges over
only `(L + 1)^L` assignments, including the unique assignment when `L = 0`. -/
theorem exists_assignment_cost_le_iff (L k : ℕ) :
    (∃ R : Assignment L, assignmentCost R ≤ k) ↔
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p) ∧ PrimeCoverBasic.Covers s r L := by
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨s, r, hcard, hprime, hcover⟩ := assignment_exists_cover R
    exact ⟨s, r, by simpa only [hcard] using hR, hprime, hcover⟩
  · rintro ⟨s, r, hcard, hprime, hcover⟩
    exact ⟨assignmentOfCover L s r hprime,
      (assignmentOfCover_cost_le s r hprime hcover).trans hcard⟩

/-- The explicitly enumerable, nonempty finite set of all assignment costs. -/
def costs (L : ℕ) : Finset ℕ :=
  Finset.univ.image (assignmentCost (L := L))

@[simp] theorem mem_costs {L n : ℕ} :
    n ∈ costs L ↔ ∃ R : Assignment L, assignmentCost R = n := by
  simp [costs]

theorem costs_nonempty (L : ℕ) : (costs L).Nonempty :=
  ⟨L, mem_costs.mpr ⟨allUnused L, assignmentCost_allUnused L⟩⟩

/-- The computable minimum number of selected small primes plus uncovered
positions, over all finite assignments. No unbounded search or choice is used
in this definition. -/
def coverCost (L : ℕ) : ℕ := (costs L).min' (costs_nonempty L)

/-- The minimum is attained by a finite assignment. -/
theorem coverCost_attained (L : ℕ) :
    ∃ R : Assignment L, assignmentCost R = coverCost L := by
  exact mem_costs.mp (Finset.min'_mem (costs L) (costs_nonempty L))

/-- Every assignment has cost at least the finite minimum. -/
theorem coverCost_le_assignmentCost {L : ℕ} (R : Assignment L) :
    coverCost L ≤ assignmentCost R := by
  exact Finset.min'_le (costs L) _ (mem_costs.mpr ⟨R, rfl⟩)

/-- A threshold for the minimum is equivalent to a finite witness. -/
theorem coverCost_le_iff_exists_assignment (L k : ℕ) :
    coverCost L ≤ k ↔ ∃ R : Assignment L, assignmentCost R ≤ k := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := coverCost_attained L
    exact ⟨R, by simpa only [hR] using h⟩
  · rintro ⟨R, hR⟩
    exact (coverCost_le_assignmentCost R).trans hR

/-- The exact finite computational reduction for arbitrary prime covers.
There are no positivity assumptions: this includes `L = 0` and `k = 0`. -/
theorem coverCost_le_iff (L k : ℕ) :
    coverCost L ≤ k ↔
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p) ∧ PrimeCoverBasic.Covers s r L :=
  (coverCost_le_iff_exists_assignment L k).trans (exists_assignment_cost_le_iff L k)

/-- The minimum is also attained by an unrestricted prime cover, with exactly
`coverCost L` distinct primes, not merely at most that many. -/
theorem exists_optimal_cover (L : ℕ) :
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card = coverCost L ∧ (∀ p ∈ s, Nat.Prime p) ∧
      PrimeCoverBasic.Covers s r L := by
  obtain ⟨R, hR⟩ := coverCost_attained L
  obtain ⟨s, r, hcard, hprime, hcover⟩ := assignment_exists_cover R
  exact ⟨s, r, hcard.trans hR, hprime, hcover⟩

/-- The finite minimum is a lower bound for the cardinality of every cover. -/
theorem coverCost_le_card {L : ℕ} {s : Finset ℕ} {r : ℕ → ℤ}
    (hprime : ∀ p ∈ s, Nat.Prime p) (hcover : PrimeCoverBasic.Covers s r L) :
    coverCost L ≤ s.card :=
  (coverCost_le_iff L s.card).mpr ⟨s, r, le_rfl, hprime, hcover⟩

/-- The all-unused assignment gives the elementary upper bound `c(L) ≤ L`. -/
theorem coverCost_le_length (L : ℕ) : coverCost L ≤ L := by
  simpa only [assignmentCost_allUnused] using coverCost_le_assignmentCost (allUnused L)

@[simp] theorem coverCost_zero : coverCost 0 = 0 :=
  Nat.eq_zero_of_le_zero (coverCost_le_length 0)

/-- A zero-cost cover exists exactly for the empty interval. -/
@[simp] theorem coverCost_eq_zero_iff (L : ℕ) : coverCost L = 0 ↔ L = 0 := by
  constructor
  · intro h
    obtain ⟨s, r, hcard, _, hcover⟩ :=
      (coverCost_le_iff L 0).mp (by omega)
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [hs] at hcover
    exact (PrimeCoverBasic.covers_empty r L).mp hcover
  · rintro rfl
    exact coverCost_zero

@[simp] theorem coverCost_le_zero_iff (L : ℕ) : coverCost L ≤ 0 ↔ L = 0 := by
  rw [Nat.le_zero, coverCost_eq_zero_iff]

/-- Combining the finite reduction with CRT characterizes intervals without
coprime integers, without mentioning any conjecture-specific definition. -/
theorem coverCost_le_iff_nonCoprime_interval (L k : ℕ) :
    coverCost L ≤ k ↔
    ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧
      ∃ a : ℤ, ∀ i : ℕ, i < L → ¬ (a + (i : ℤ)).natAbs.Coprime n :=
  (coverCost_le_iff L k).trans
    (PrimeCoverBasic.exists_nonCoprime_interval_iff_cover k L).symm

/-- The expanded uniform Jacobsthal-bound condition is precisely `k < c(L)`.
This is a finite reformulation, not an estimate on `c(L)`. -/
theorem isJacobsthalBound_iff_lt_coverCost (k L : ℕ) :
    (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < L ∧ (a + (i : ℤ)).natAbs.Coprime n) ↔
    k < coverCost L := by
  rw [PrimeCoverBasic.isJacobsthalBound_iff_no_cover, ← coverCost_le_iff, not_le]

end PrimeCoverCost
