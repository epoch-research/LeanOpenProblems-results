import Submission.PrimeCover

/-!
# An exact finite criterion for prime-residue covers

Only primes strictly smaller than the interval length need to be searched for.
Each remaining uncovered index costs exactly one additional prime: a prime at
least the interval length can cover at most one index, and distinct fresh primes
can be assigned to all the uncovered indices.

`primeResidueCover_iff_small_primes` is the criterion with natural-number
residues. `primeResidueCover_iff_finite` restricts the prime set to the primes in
`Finset.range m` and the residues to a function `Fin m → Fin m`, normalized at
each selected prime. Both criteria include zero parameters. They do not prove
any particular numerical Jacobsthal bound, and do not import `Submission.Spec`.
-/

namespace JacobsthalBounds

/-- The indices below `m` not covered by any of the selected residue classes. -/
def uncoveredIndices (P : Finset ℕ) (r : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i => ∀ p ∈ P, ¬ Nat.ModEq p i (r p))

@[simp] theorem mem_uncoveredIndices {P : Finset ℕ} {r : ℕ → ℕ} {m i : ℕ} :
    i ∈ uncoveredIndices P r m ↔ i < m ∧ ∀ p ∈ P, ¬ Nat.ModEq p i (r p) := by
  simp [uncoveredIndices]

@[simp] theorem uncoveredIndices_zero (P : Finset ℕ) (r : ℕ → ℕ) :
    uncoveredIndices P r 0 = ∅ := by
  simp [uncoveredIndices]

@[simp] theorem uncoveredIndices_empty (r : ℕ → ℕ) (m : ℕ) :
    uncoveredIndices ∅ r m = Finset.range m := by
  simp [uncoveredIndices]

/-- Changing residues outside the selected prime set does not change the gaps. -/
theorem uncoveredIndices_congr {P : Finset ℕ} {r s : ℕ → ℕ} {m : ℕ}
    (hrs : ∀ p ∈ P, r p = s p) :
    uncoveredIndices P r m = uncoveredIndices P s m := by
  ext i
  simp only [mem_uncoveredIndices]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨hi, fun p hp => by simpa only [hrs p hp] using h p hp⟩
  · rintro ⟨hi, h⟩
    exact ⟨hi, fun p hp => by simpa only [hrs p hp] using h p hp⟩

/-- Reducing each residue modulo its modulus preserves all uncovered indices. -/
@[simp] theorem uncoveredIndices_mod (P : Finset ℕ) (r : ℕ → ℕ) (m : ℕ) :
    uncoveredIndices P (fun p => r p % p) m = uncoveredIndices P r m := by
  ext i
  simp only [mem_uncoveredIndices, Nat.ModEq, Nat.mod_mod]

/-- A residue class of a modulus at least `m` contains at most one index below `m`.
Primality is not needed for this modular injection lemma. -/
theorem eq_of_same_residue_of_length_le_modulus {i j m p a : ℕ}
    (hi : i < m) (hj : j < m) (hmp : m ≤ p)
    (hia : Nat.ModEq p i a) (hja : Nat.ModEq p j a) : i = j :=
  (hia.trans hja.symm).eq_of_lt_of_lt (hi.trans_le hmp) (hj.trans_le hmp)

/-- In any cover, the gaps left by the small moduli inject into the large moduli.
This counting fact also holds without a primality assumption. -/
theorem uncoveredIndices_small_card_le {P : Finset ℕ} {r : ℕ → ℕ} {m : ℕ}
    (hcover : ∀ i : ℕ, i < m → ∃ p ∈ P, Nat.ModEq p i (r p)) :
    (uncoveredIndices (P.filter (fun p => p < m)) r m).card ≤
      (P.filter (fun p => ¬ p < m)).card := by
  classical
  let S := P.filter (fun p => p < m)
  let L := P.filter (fun p => ¬ p < m)
  let U := uncoveredIndices S r m
  have hlarge : ∀ i : U, ∃ p : L, Nat.ModEq (p : ℕ) (i : ℕ) (r p) := by
    intro i
    have hi := mem_uncoveredIndices.mp i.property
    obtain ⟨p, hp, hip⟩ := hcover i hi.1
    refine ⟨⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩, hip⟩
    intro hpm
    exact hi.2 p (Finset.mem_filter.mpr ⟨hp, hpm⟩) hip
  choose f hf using hlarge
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    have hi := mem_uncoveredIndices.mp i.property
    have hj := mem_uncoveredIndices.mp j.property
    have hmod := hf i
    rw [hij] at hmod
    exact eq_of_same_residue_of_length_le_modulus hi.1 hj.1
      (Nat.le_of_not_gt (Finset.mem_filter.mp (f j).property).2) hmod (hf j)
  exact Finset.card_le_card_of_injective hinj

/-- There are infinitely many distinct primes at least `m`, all outside a given
finite forbidden set. In particular they can be assigned to any finite set of
uncovered indices. -/
theorem exists_injective_fresh_primes (P : Finset ℕ) (m : ℕ) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧
      ∀ i, (f i).Prime ∧ m ≤ f i ∧ f i ∉ P := by
  classical
  let T : Set ℕ := {p | p.Prime} \ (↑(P ∪ Finset.range m) : Set ℕ)
  have hT : T.Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (P ∪ Finset.range m).finite_toSet
  let e : ℕ ↪ T := hT.natEmbedding T
  refine ⟨fun i => (e i).val, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro i
    have hi := (e i).property
    refine ⟨hi.1, ?_, ?_⟩
    · apply Nat.le_of_not_gt
      intro him
      exact hi.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr him)))
    · intro hip
      exact hi.2 (Finset.mem_union.mpr (Or.inl hip))

/-- Any partial prime-residue cover can be completed by spending one fresh
prime per uncovered index. The original primes need not be smaller than `m`. -/
theorem primeResidueCover_of_uncovered_card {k m : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hcard : P.card + (uncoveredIndices P r m).card ≤ k) :
    PrimeResidueCover k m := by
  classical
  obtain ⟨f, hf, hfresh⟩ := exists_injective_fresh_primes P m
  let U := uncoveredIndices P r m
  let Q := U.image f
  let s : ℕ → ℕ := fun p => if p ∈ P then r p else Function.invFun f p
  have hdisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hpQ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpQ
    exact (hfresh i).2.2 hp
  have hQcard : Q.card = U.card := Finset.card_image_of_injective U hf
  refine ⟨P ∪ Q, ?_, ?_, s, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hP p hp
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hfresh i).1
  · rw [Finset.card_union_of_disjoint hdisj, hQcard]
    exact hcard
  · intro i hi
    by_cases hiU : i ∈ U
    · refine ⟨f i, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hiU, rfl⟩)), ?_⟩
      have hres : s (f i) = i := by
        simp only [s, if_neg (hfresh i).2.2]
        exact Function.leftInverse_invFun hf i
      rw [hres]
    · have hex : ∃ p ∈ P, Nat.ModEq p i (r p) := by
        by_contra! hnone
        exact hiU (mem_uncoveredIndices.mpr ⟨hi, hnone⟩)
      obtain ⟨p, hp, hip⟩ := hex
      refine ⟨p, Finset.mem_union.mpr (Or.inl hp), ?_⟩
      simpa only [s, if_pos hp] using hip

/-- Exact criterion: search only primes below `m`, charging one extra prime for
each index their residue classes leave uncovered. -/
theorem primeResidueCover_iff_small_primes (k m : ℕ) :
    PrimeResidueCover k m ↔
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p < m) ∧
        ∃ r : ℕ → ℕ, P.card + (uncoveredIndices P r m).card ≤ k := by
  classical
  constructor
  · rintro ⟨P, hP, hcard, r, hcover⟩
    refine ⟨P.filter (fun p => p < m), ?_, r, ?_⟩
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact ⟨hP p hp'.1, hp'.2⟩
    · calc
        (P.filter (fun p => p < m)).card +
            (uncoveredIndices (P.filter (fun p => p < m)) r m).card ≤
            (P.filter (fun p => p < m)).card +
              (P.filter (fun p => ¬ p < m)).card :=
          Nat.add_le_add_left (uncoveredIndices_small_card_le hcover) _
        _ = P.card := Finset.card_filter_add_card_filter_not (fun p => p < m)
        _ ≤ k := hcard
  · rintro ⟨P, hP, r, hcard⟩
    exact primeResidueCover_of_uncovered_card (fun p hp => (hP p hp).1) hcard

/-- The small-prime criterion with the prime set bounded by an explicit finite
set and every selected residue reduced modulo its prime. -/
theorem primeResidueCover_iff_small_primes_normalized (k m : ℕ) :
    PrimeResidueCover k m ↔
      ∃ P : Finset ℕ, P ⊆ (Finset.range m).filter Nat.Prime ∧
        ∃ r : ℕ → ℕ, (∀ p ∈ P, r p < p) ∧
          P.card + (uncoveredIndices P r m).card ≤ k := by
  constructor
  · intro h
    obtain ⟨P, hP, r, hcard⟩ := (primeResidueCover_iff_small_primes k m).mp h
    refine ⟨P, ?_, fun p => r p % p, ?_, ?_⟩
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hP p hp).2, (hP p hp).1⟩
    · intro p hp
      exact Nat.mod_lt _ (hP p hp).1.pos
    · simpa only [uncoveredIndices_mod] using hcard
  · rintro ⟨P, hP, r, _, hcard⟩
    exact primeResidueCover_of_uncovered_card
      (fun p hp => (Finset.mem_filter.mp (hP hp)).2) hcard

/-- Extend a finite residue table by zero outside its domain. -/
def extendFiniteResidues {m : ℕ} (r : Fin m → Fin m) (p : ℕ) : ℕ :=
  if hp : p < m then (r ⟨p, hp⟩).val else 0

@[simp] theorem extendFiniteResidues_apply {m : ℕ} (r : Fin m → Fin m) (p : Fin m) :
    extendFiniteResidues r p = (r p).val := by
  simp [extendFiniteResidues, p.isLt]

/-- A fully finite exact criterion. There are only finitely many subsets of the
primes below `m`, and finitely many residue tables `Fin m → Fin m`. The table is
normalized at each selected prime. For `m = 0`, its domain is empty. -/
theorem primeResidueCover_iff_finite (k m : ℕ) :
    PrimeResidueCover k m ↔
      ∃ P : Finset ℕ, P ⊆ (Finset.range m).filter Nat.Prime ∧
        ∃ r : Fin m → Fin m,
          (∀ p : Fin m, (p : ℕ) ∈ P → (r p : ℕ) < p) ∧
          P.card + (uncoveredIndices P (extendFiniteResidues r) m).card ≤ k := by
  classical
  constructor
  · intro h
    obtain ⟨P, hP, r, hr, hcard⟩ :=
      (primeResidueCover_iff_small_primes_normalized k m).mp h
    let s : Fin m → Fin m := fun p =>
      if hp : (p : ℕ) ∈ P then ⟨r p, (hr p hp).trans p.isLt⟩ else p
    have hs : ∀ p ∈ P, extendFiniteResidues s p = r p := by
      intro p hp
      have hpm : p < m := Finset.mem_range.mp (Finset.mem_filter.mp (hP hp)).1
      simp [extendFiniteResidues, hpm, s, hp]
    refine ⟨P, hP, s, ?_, ?_⟩
    · intro p hp
      simpa only [s, dif_pos hp] using hr p hp
    · rw [uncoveredIndices_congr hs]
      exact hcard
  · rintro ⟨P, hP, r, _, hcard⟩
    exact primeResidueCover_of_uncovered_card
      (fun p hp => (Finset.mem_filter.mp (hP hp)).2) hcard

end JacobsthalBounds
