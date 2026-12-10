import Submission.R970.PhysicalRosserParity
import Submission.R970.PhysicalRosserBridge

/-! # Matching first-stopped moduli with the physical tuple enumeration

Optional companion to `PhysicalRosserParity`. In particular the finite
comparison theorem and `PhysicalRosser.recursive_compact` count the same
first stops, and there are no repeated products on descending prime input.
-/
namespace Erdos970.Rosser
open PhysicalRosser Finset Real ArithmeticFunction

/-- The integer test is exactly the real physical test at a natural level. -/
theorem cubeCut_eq_physicalCut (D : ℕ) : cubeCut D = physicalCut (D:ℝ) := by
  funext d p
  simp only [cubeCut, physicalCut, decide_eq_decide]
  exact_mod_cast (Iff.rfl : d*p^3 ≤ D ↔ d*p^3 ≤ D)

/-- Identifies the whole list, not just its length or its set of products. -/
theorem stoppedModuli_trace (T : Cutoff) (ps : List ℕ) (d : ℕ) (b : Bool) :
    stoppedModuli T ps d b = (trace T true ps d b).map (fun v => d*v.prod) := by
  induction ps generalizing d b with
  | nil => simp [stoppedModuli, trace]
  | cons p ps ih => cases b <;> cases h : T d p <;> simp [trace, stoppedModuli, h, ih, Function.comp_def, mul_assoc]

/-- At the root, a stopped product belongs to a unique decreasing tuple. -/
theorem stoppedModuli_cubeCut_nodup (D : ℕ) {ps : List ℕ} (ho : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p.Prime) : (stoppedModuli (cubeCut D) ps 1 false).Nodup := by
  simpa only [cubeCut_eq_physicalCut, stoppedModuli_trace, one_mul] using
    (trace_product_nodup (D:ℝ) true ho hp)

/-- Thus for classical primes there is at most one negative unit, and it is
present iff `n` itself is emitted by the first-stop recursion. -/
theorem siftFormula_cubeCut_even_unit {D n : ℕ} (ps : List ℕ) (hps : PrimeSegment ps)
    (hn : 0 < n) (hnD : n ≤ D) (heven : Even (cardFactors n)) :
    siftFormula (cubeCut D) (dvdIndicator n) ps 1 false =
      survives n ps - (if n ∈ stoppedModuli (cubeCut D) ps 1 false then 1 else 0) := by
  rw [siftFormula_cubeCut_even ps hps hn hnD heven]
  split_ifs with hm
  · rw [List.count_eq_one_of_mem (stoppedModuli_cubeCut_nodup D hps.descending hps.prime) hm, Nat.cast_one]
  · rw [List.count_eq_zero_of_not_mem hm, Nat.cast_zero]

/-- A tuple in the stopped recursion passes every preceding even test and
first fails on its final even prime, in `PhysicalRosser.FirstStop` notation. -/
theorem stoppedModuli_firstStop {D e : ℕ} {ps : List ℕ}
    (he : e ∈ stoppedModuli (cubeCut D) ps 1 false) :
    ∃ v : List ℕ, v.Sublist ps ∧ v.prod = e ∧ FirstStop (D:ℝ) v := by
  simp only [stoppedModuli_trace, cubeCut_eq_physicalCut, one_mul, List.mem_map] at he
  obtain ⟨v, hv, rfl⟩ := he
  have hok : Legal (D:ℝ) [] := by intro a p t ht; simp at ht
  refine ⟨v, trace_sublist _ _ hv, rfl, ?_⟩
  simpa using trace_sound (D:ℝ) true ps [] hok v (by simpa using hv)

/-- With the usual top cap, all the actual divisor leaves are in `[1,D]`.
This is the level condition needed for applying varying divisor estimates. -/
theorem mem_cubeCut_moduli_size {D : ℕ} (hD : 1 ≤ D) {ps : List ℕ}
    (ho : ps.Pairwise (· > ·)) (hp : ∀ p ∈ ps, p.Prime ∧ p^2 ≤ D) {d : ℕ}
    (hd : d ∈ moduli (cubeCut D) ps 1 false) : 0 < d ∧ d ≤ D := by
  simp only [moduli_trace, cubeCut_eq_physicalCut, one_mul, List.mem_map] at hd
  obtain ⟨v, hv, rfl⟩ := hd
  have hsub := trace_sublist _ _ hv
  have hok : Legal (D:ℝ) [] := by intro a p t ht; simp at ht
  have hlegal : Legal (D:ℝ) v := by simpa using trace_sound (D:ℝ) false ps [] hok v (by simpa using hv)
  refine ⟨List.prod_pos (fun p hm => (hp p (hsub.subset hm)).1.pos), ?_⟩
  exact_mod_cast hlegal.near.level (by exact_mod_cast hD) (ho.sublist hsub)
    (fun p hm => ⟨(hp p (hsub.subset hm)).1, by exact_mod_cast (hp p (hsub.subset hm)).2⟩)

/-- At this top cap the product filter in the weighted theorem is redundant. -/
theorem stopsAtLevel_eq_of_top_cap {D : ℕ} (hD : 1 ≤ D) {ps : List ℕ}
    (ho : ps.Pairwise (· > ·)) (hp : ∀ p ∈ ps, p.Prime ∧ p^2 ≤ D) :
    stopsAtLevel D ps = stoppedModuli (cubeCut D) ps 1 false := by
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨v, hsub, rfl, hv⟩ := stoppedModuli_firstStop he
  apply decide_eq_true
  exact_mod_cast hv.near.level (by exact_mod_cast hD) (ho.sublist hsub)
    (fun p hm => ⟨(hp p (hsub.subset hm)).1, by exact_mod_cast (hp p (hsub.subset hm)).2⟩)

/-- The compact-count theorem with precisely the moduli and stops in the
parity-comparison and weighted-error theorems. The prime pool may be sparse
for this *unsigned* count. -/
theorem cubeCut_recursive_compact : ∃ M : ℝ, 0 < M ∧ ∀ (D : ℕ), 1 < D → ∀ ps : List ℕ,
    ps.Pairwise (· > ·) → (∀ p ∈ ps, p.Prime ∧ p^2 ≤ D) →
    ((moduli (cubeCut D) ps 1 false).map (fun d : ℕ => √((D:ℝ)/d))).sum +
      ((stopsAtLevel D ps).length : ℝ) ≤ M*D/(Real.log D)^2 := by
  obtain ⟨M, hM, H⟩ := recursive_compact
  refine ⟨M, hM, ?_⟩
  intro D hD ps ho hp
  simpa only [stopsAtLevel_eq_of_top_cap hD.le ho hp, stoppedModuli_trace, List.length_map,
    cubeCut_eq_physicalCut] using H (D:ℝ) (by exact_mod_cast hD) ps ho
      (fun p hm => ⟨(hp p hm).1, by exact_mod_cast (hp p hm).2⟩)

end Erdos970.Rosser
