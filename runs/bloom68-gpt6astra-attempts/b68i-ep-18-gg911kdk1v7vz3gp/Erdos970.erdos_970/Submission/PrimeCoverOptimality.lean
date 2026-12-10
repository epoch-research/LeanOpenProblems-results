import Submission.PrimeCoverCost

/-!
# Global optimality constraints for prime covers

These lemmas allow changing the prime moduli, not only deleting classes from a
fixed cover. In particular, after retaining any core, a fresh prime may cover
some of its residual positions and the remaining positions may be filled with
fresh singleton classes. Global minimum cost must resist every such operation.

No quadratic lower bound for the cost is asserted here.
-/

namespace PrimeCoverCost

/-- Restriction of an interval cannot increase its minimum prime-cover cost. -/
theorem coverCost_mono : Monotone coverCost := by
  intro L M hLM
  obtain ⟨s, r, hs, hp, hc⟩ := exists_optimal_cover M
  have hcL : PrimeCoverBasic.Covers s r L :=
    fun i hi => hc i (hi.trans_le hLM)
  exact (coverCost_le_card hp hcL).trans_eq hs

/-- A new final position can be covered by one fresh prime. -/
theorem coverCost_succ_le (L : ℕ) : coverCost (L + 1) ≤ coverCost L + 1 := by
  classical
  obtain ⟨s, r, hs, hp, hc⟩ := exists_optimal_cover L
  obtain ⟨t, r', hst, ht, htp, hr, _, hu⟩ :=
    exists_extension (L + 1) s r hp {L}
  have hc' : PrimeCoverBasic.Covers t r' (L + 1) := by
    intro i hi
    by_cases h : i < L
    · obtain ⟨p, hps, hd⟩ := hc i h
      exact ⟨p, hst hps, by simpa only [hr p hps] using hd⟩
    · have hiL : i = L := by omega
      subst i
      exact hu L (Finset.mem_singleton_self L)
  have hbound := coverCost_le_card htp hc'
  simpa only [ht, Finset.card_singleton, hs] using hbound

/-- Appending `M` positions costs at most `M` additional primes. -/
theorem coverCost_add_le (L M : ℕ) : coverCost (L + M) ≤ coverCost L + M := by
  induction M with
  | zero => simp
  | succ M ih =>
      have h := (coverCost_succ_le (L + M)).trans (Nat.add_le_add_right ih 1)
      simpa only [Nat.add_assoc] using h

/-- Residual positions after an arbitrary fixed core of prime classes. -/
def holes (s : Finset ℕ) (r : ℕ → ℤ) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun i => ¬ ∃ p ∈ s, (p : ℤ) ∣ (i : ℤ) - r p)

@[simp] theorem mem_holes {s : Finset ℕ} {r : ℕ → ℤ} {L i : ℕ} :
    i ∈ holes s r L ↔ i < L ∧ ¬ ∃ p ∈ s, (p : ℤ) ∣ (i : ℤ) - r p := by
  simp [holes]

/-- Any retained core can be completed using a fresh prime for each hole. -/
theorem coverCost_le_card_add_holes (s : Finset ℕ) (r : ℕ → ℤ) (L : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    coverCost L ≤ s.card + (holes s r L).card := by
  classical
  obtain ⟨t, r', hst, ht, htp, hr, _, hu⟩ :=
    exists_extension L s r hp (holes s r L)
  have hc : PrimeCoverBasic.Covers t r' L := by
    intro i hi
    by_cases h : i ∈ holes s r L
    · exact hu i h
    · have hcovered : ∃ p ∈ s, (p : ℤ) ∣ (i : ℤ) - r p := by
        simpa only [mem_holes, hi, true_and, not_not] using h
      obtain ⟨p, hps, hd⟩ := hcovered
      exact ⟨p, hst hps, by simpa only [hr p hps] using hd⟩
  exact (coverCost_le_card htp hc).trans_eq ht

/-- A fresh prime is allowed to use an arbitrary phase on the residual set. -/
theorem holes_insert (s : Finset ℕ) (r : ℕ → ℤ) (L p : ℕ) (a : ℤ)
    (hps : p ∉ s) :
    holes (insert p s) (Function.update r p a) L =
      (holes s r L).filter (fun (i : ℕ) => ¬ (p : ℤ) ∣ (i : ℤ) - a) := by
  classical
  ext i
  simp only [mem_holes, Finset.mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨⟨hi, ?_⟩, ?_⟩
    · rintro ⟨q, hq, hd⟩
      have hqp : q ≠ p := fun he => hps (he ▸ hq)
      apply h
      exact ⟨q, Finset.mem_insert_of_mem hq, by simpa [hqp] using hd⟩
    · intro hd
      apply h
      exact ⟨p, Finset.mem_insert_self p s, by simpa using hd⟩
  · rintro ⟨⟨hi, h⟩, hpa⟩
    refine ⟨hi, ?_⟩
    rintro ⟨q, hq, hd⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpa (by simpa using hd)
    · have hqp : q ≠ p := fun he => hps (he ▸ hq)
      exact h ⟨q, hq, by simpa [hqp] using hd⟩

/-- Global rebuilding with one fresh prime and singleton fillers. -/
theorem coverCost_le_fresh_prime (s : Finset ℕ) (r : ℕ → ℤ) (L p : ℕ) (a : ℤ)
    (hp : ∀ q ∈ s, Nat.Prime q) (hpp : Nat.Prime p) (hps : p ∉ s) :
    coverCost L ≤ s.card + 1 +
      ((holes s r L).filter (fun (i : ℕ) => ¬ (p : ℤ) ∣ (i : ℤ) - a)).card := by
  have hp' : ∀ q ∈ insert p s, Nat.Prime q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpp
    · exact hp q hq
  have h := coverCost_le_card_add_holes (insert p s) (Function.update r p a) L hp'
  simpa only [Finset.card_insert_of_notMem hps, holes_insert s r L p a hps] using h

/-- Every residue class at a fresh prime has bounded capacity relative to the
true global minimum, even when the retained core did not come from a particular
optimal cover. -/
theorem fresh_prime_capacity (s : Finset ℕ) (r : ℕ → ℤ) (L p : ℕ) (a : ℤ)
    (hp : ∀ q ∈ s, Nat.Prime q) (hpp : Nat.Prime p) (hps : p ∉ s) :
    ((holes s r L).filter (fun (i : ℕ) => (p : ℤ) ∣ (i : ℤ) - a)).card + coverCost L ≤
      s.card + 1 + (holes s r L).card := by
  classical
  have h := coverCost_le_fresh_prime s r L p a hp hpp hps
  have heq := Finset.card_filter_add_card_filter_not (s := holes s r L)
    (fun (i : ℕ) => (p : ℤ) ∣ (i : ℤ) - a)
  omega

/-- The integral averaging constraint at every missing prime. This keeps the
rounding exact rather than replacing the residual set by a density model. -/
theorem holes_card_le_mul (s : Finset ℕ) (r : ℕ → ℤ) (L p : ℕ)
    (hp : ∀ q ∈ s, Nat.Prime q) (hpp : Nat.Prime p) (hps : p ∉ s) :
    (holes s r L).card ≤ p * (s.card + 1 + (holes s r L).card - coverCost L) := by
  classical
  by_contra! hbad
  obtain ⟨a, ha, hbig⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := holes s r L) (t := Finset.range p) (f := fun i : ℕ => i % p)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hpp.pos))
      (by simpa only [Finset.card_range] using hbad)
  have ha' : a < p := Finset.mem_range.mp ha
  have hf : (holes s r L).filter (fun i : ℕ => i % p = a) =
      (holes s r L).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - (a : ℤ)) := by
    apply Finset.filter_congr
    intro i _
    rw [← Nat.modEq_iff_dvd]
    change i % p = a ↔ a % p = i % p
    rw [Nat.mod_eq_of_lt ha']
    exact eq_comm
  rw [hf] at hbig
  have hcap := fresh_prime_capacity s r L p (a : ℤ) hp hpp hps
  omega

/-- If the number of residual holes exceeds the unused rank budget by `a`,
a fresh prime can cover at most `a + 1` of those holes in any one phase. -/
theorem fresh_prime_capacity_of_excess (s : Finset ℕ) (r : ℕ → ℤ) (L p a : ℕ)
    (b : ℤ) (hp : ∀ q ∈ s, Nat.Prime q) (hpp : Nat.Prime p) (hps : p ∉ s)
    (hbudget : s.card + (holes s r L).card = coverCost L + a) :
    ((holes s r L).filter (fun i : ℕ => (p : ℤ) ∣ (i : ℤ) - b)).card ≤ a + 1 := by
  have h := fresh_prime_capacity s r L p b hp hpp hps
  omega

/-- An optimal completion entirely by singleton primes leaves at most `p`
holes for every prime `p` absent from the core. -/
theorem singleton_completion_holes_le_prime (s : Finset ℕ) (r : ℕ → ℤ) (L p : ℕ)
    (hp : ∀ q ∈ s, Nat.Prime q) (hpp : Nat.Prime p) (hps : p ∉ s)
    (hbudget : coverCost L = s.card + (holes s r L).card) :
    (holes s r L).card ≤ p := by
  have h := holes_card_le_mul s r L p hp hpp hps
  have heq : s.card + 1 + (holes s r L).card - coverCost L = 1 := by omega
  simpa only [heq, Nat.mul_one] using h

/-- Every prime divisor of a difference between two holes belongs to the core
when singleton completion is globally optimal. A missing prime hitting the two
holes would save one unit of rank, even if it was not in the original cover. -/
theorem prime_dvd_hole_difference_mem (s : Finset ℕ) (r : ℕ → ℤ) (L p i j : ℕ)
    (hp : ∀ q ∈ s, Nat.Prime q) (hpp : Nat.Prime p)
    (hi : i ∈ holes s r L) (hj : j ∈ holes s r L) (hij : i ≠ j)
    (hd : (p : ℤ) ∣ (i : ℤ) - (j : ℤ))
    (hbudget : coverCost L = s.card + (holes s r L).card) : p ∈ s := by
  classical
  by_contra hps
  have hcap := fresh_prime_capacity_of_excess s r L p 0 (j : ℤ) hp hpp hps
    (by omega)
  have hsub : {i, j} ⊆
      (holes s r L).filter (fun x : ℕ => (p : ℤ) ∣ (x : ℤ) - (j : ℤ)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hi, hd⟩
    · have hxj : x = j := Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_filter.mpr ⟨hj, by simp⟩
  have htwo := Finset.card_le_card hsub
  simp only [Finset.card_pair hij] at htwo
  omega

end PrimeCoverCost
