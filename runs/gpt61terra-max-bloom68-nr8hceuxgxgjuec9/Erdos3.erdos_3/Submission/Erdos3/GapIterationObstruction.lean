import Submission.Erdos3.ReciprocalGapCounterexample

/-!
# Gap iteration does not lift to 4-term progressions

There is a 4-AP-free set whose positive 3-AP gap set is all positive integers.
Thus even perfect information about gap-set iterates alone cannot supply the
compatibility required to lift progressions back to the original set.  This
module does not import the conjecture specification.
-/

open scoped BigOperators

namespace Erdos3GapIteration

open Erdos3GapCounterexample

/-- The j-th block is a single 3-AP of step `j+1`. -/
def triple (j : ℕ) : Finset ℕ :=
  (Finset.range 3).image (fun t : ℕ => 3*3^(j+1) + t*(j+1))

/-- The separated union of these 3-point blocks. -/
def E : Set ℕ := ⋃ j : ℕ, (triple j : Set ℕ)

lemma two_mul_succ_lt_pow (j : ℕ) : 2*(j+1) < 3^(j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    have hp : 1 ≤ (3:ℕ)^(j+1) := Nat.one_le_pow _ 3 (by decide)
    omega

lemma triple_window {j x : ℕ} (hx : x ∈ triple j) : x ∈ window (j+1) := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  have ht' : t ≤ 2 := by have := Finset.mem_range.mp ht; omega
  have hmul := Nat.mul_le_mul_right (j+1) ht'
  have hp := two_mul_succ_lt_pow j
  change 3*3^(j+1) ≤ 3*3^(j+1)+t*(j+1) ∧
    3*3^(j+1)+t*(j+1) < 4*3^(j+1)
  omega

/-- Every positive integer appears as the step of one of the 3-AP blocks. -/
theorem E_has_all_gaps : D3 E = {d : ℕ | 0 < d} := by
  ext d
  constructor
  · intro hd
    exact hd.1
  · intro hd
    have hd' : 0 < d := hd
    let j := d-1
    have hj : j+1 = d := by dsimp [j]; omega
    let a := 3*3^(j+1)
    have hmem (t : ℕ) (ht : t < 3) : a+t*d ∈ E := by
      apply Set.mem_iUnion.mpr
      refine ⟨j, ?_⟩
      change a+t*d ∈ triple j
      unfold triple
      apply Finset.mem_image.mpr
      refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
      dsimp only [a]
      rw [hj]
    refine ⟨hd', a, ?_, ?_, ?_⟩
    · simpa using hmem 0 (by decide)
    · simpa using hmem 1 (by decide)
    · simpa using hmem 2 (by decide)

/-- The spectrum can be complete even when 4-APs are absent. -/
theorem E_four_free : ¬ Erdos3Reduction.standardAP E 4 := by
  rintro ⟨a,d,hd,hmem⟩
  have h0 : a ∈ E := by simpa using hmem 0 (by decide)
  have h1 : a+d ∈ E := by simpa using hmem 1 (by decide)
  have h2 : a+2*d ∈ E := by simpa using hmem 2 (by decide)
  have h3 : a+3*d ∈ E := by simpa using hmem 3 (by decide)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h0
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h1
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h2
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h3
  have hfirst := window_three_internal hd (triple_window hi) (triple_window hj) (triple_window hk)
  have hw2 : a+d+d ∈ window (k+1) := by
    convert triple_window hk using 1
    ring
  have hw3 : a+d+2*d ∈ window (l+1) := by
    convert triple_window hl using 1
    ring
  have hlast := window_three_internal hd (triple_window hj) hw2 hw3
  have hik : i = k := by omega
  have hjk : j = k := by omega
  have hlk : l = k := by omega
  subst i
  subst j
  subst l
  let P := (Finset.range 4).image (fun t : ℕ => a+t*d)
  have hinj : Function.Injective (fun t : ℕ => a+t*d) := by
    intro x y hxy
    change a+x*d = a+y*d at hxy
    apply Nat.eq_of_mul_eq_mul_right hd
    omega
  have hcard : P.card = 4 := by
    dsimp [P]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsub : P ⊆ triple k := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    have ht' : t < 4 := Finset.mem_range.mp ht
    interval_cases t
    · simpa using hi
    · simpa using hj
    · simpa using hk
    · simpa using hl
  have htriple : (triple k).card ≤ 3 := by
    unfold triple
    exact (Finset.card_image_le).trans (by simp)
  have hle := Finset.card_le_card hsub
  omega

/-- The positive integers are a fixed point of the 3-AP gap operator. -/
theorem positive_gap_fixed : D3 {n : ℕ | 0 < n} = {n : ℕ | 0 < n} := by
  ext d
  constructor
  · intro h
    exact h.1
  · intro hd
    change 0 < d at hd
    refine ⟨hd, 1, ?_, ?_, ?_⟩
    · change 0 < 1
      omega
    · change 0 < 1+d
      omega
    · change 0 < 1+2*d
      omega

/-- Every positive iterate has the maximally rich spectrum, while E remains
    4-AP-free by `E_four_free`. -/
theorem E_gap_iterates_complete (n : ℕ) :
    (D3^[n+1]) E = {d : ℕ | 0 < d} := by
  induction n with
  | zero => simpa using E_has_all_gaps
  | succ n ih =>
    rw [show n.succ+1 = (n+1).succ by omega,
      Function.iterate_succ_apply', ih, positive_gap_fixed]

/-- A 3-AP start fiber retains both the common difference and its location. -/
def starts3 (S : Set ℕ) (d : ℕ) : Set ℕ :=
  {a | a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S}

/-- A four-term AP is exactly two overlapping three-term APs with the same
    step and consecutive starts. -/
theorem four_iff_overlapping_starts (S : Set ℕ) :
    Erdos3Reduction.standardAP S 4 ↔
      ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, a ∈ starts3 S d ∧ a+d ∈ starts3 S d := by
  constructor
  · rintro ⟨a,d,hd,hmem⟩
    have h0 : a ∈ S := by simpa using hmem 0 (by decide)
    have h1 : a+d ∈ S := by simpa using hmem 1 (by decide)
    have h2 : a+2*d ∈ S := by simpa using hmem 2 (by decide)
    have h3 : a+3*d ∈ S := by simpa using hmem 3 (by decide)
    refine ⟨d,hd,a,⟨h0,h1,h2⟩, ?_⟩
    change a+d ∈ S ∧ a+d+d ∈ S ∧ a+d+2*d ∈ S
    constructor
    · exact h1
    constructor
    · convert h2 using 1
      ring
    · convert h3 using 1
      ring
  · rintro ⟨d,hd,a,h0,h1⟩
    refine ⟨a,d,hd,?_⟩
    intro t ht
    interval_cases t
    · simpa using h0.1
    · simpa using h0.2.1
    · simpa using h0.2.2
    · have h := h1.2.2
      change a+d+2*d ∈ S at h
      convert h using 1
      ring

/-- An indexed enumeration of the separated triple blocks. -/
def tripleEval (p : Σ _j : ℕ, Fin 3) : ℕ :=
  3*3^(p.1+1) + (p.2 : ℕ)*(p.1+1)

lemma E_covered {x : ℕ} (hx : x ∈ E) :
    ∃ p : Σ _j : ℕ, Fin 3, tripleEval p = x := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hj
  exact ⟨⟨j,⟨t,Finset.mem_range.mp ht⟩⟩, he⟩

/-- The reciprocal mass in one triple is at most one geometric term. -/
lemma triple_fiber_bound (j : ℕ) :
    (∑' t : Fin 3, 1/(tripleEval ⟨j,t⟩ : ℝ)) ≤ (1/3 : ℝ)^j := by
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _t : Fin 3, (1/3 : ℝ)^(j+1) := by
      apply Finset.sum_le_sum
      intro t ht
      have hp : (0:ℝ) < (3:ℝ)^(j+1) := by positivity
      have hbase : (3:ℝ)^(j+1) ≤ (tripleEval ⟨j,t⟩ : ℝ) := by
        unfold tripleEval
        push_cast
        have ht : 0 ≤ (t : ℝ) * ((j : ℝ)+1) := by positivity
        nlinarith [le_of_lt hp]
      have h := one_div_le_one_div_of_le hp hbase
      simpa [div_pow] using h
    _ = _ := by simp [pow_succ]; ring

/-- Even the complete-gap, 4-free example has convergent reciprocal sum. -/
theorem E_summable : Summable (fun x : E => 1/(x : ℝ)) := by
  have hfib : Summable (fun j : ℕ =>
      ∑' t : Fin 3, 1/(tripleEval ⟨j,t⟩ : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun t => by positivity))
      triple_fiber_bound
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heval : Summable (fun p : Σ _j : ℕ, Fin 3 => 1/(tripleEval p : ℝ)) := by
    exact (summable_sigma_of_nonneg (fun p => by positivity)).2
      ⟨fun _ => Summable.of_finite, hfib⟩
  let pick : E → (Σ _j : ℕ, Fin 3) := fun x => Classical.choose (E_covered x.property)
  have hpick (x : E) : tripleEval (pick x) = (x : ℕ) :=
    Classical.choose_spec (E_covered x.property)
  have hinj : Function.Injective pick := by
    intro x y hxy
    apply Subtype.ext
    rw [← hpick x, ← hpick y, hxy]
  have hs := heval.comp_injective hinj
  simpa only [Function.comp_def, hpick] using hs

/-- This complete gap set nevertheless has divergent reciprocal sum. -/
theorem E_gaps_not_summable : ¬ Summable (fun d : D3 E => 1/(d : ℝ)) := by
  rw [E_has_all_gaps]
  intro hs
  let f : ℕ → {n : ℕ | 0 < n} := fun n => ⟨n+1, Nat.zero_lt_succ n⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hh := congrArg (fun z : {n : ℕ | 0 < n} => (z : ℕ)) hxy
    dsimp [f] at hh
    omega
  have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)) := by
    have h := hs.comp_injective hf
    simpa [Function.comp_def, f] using h
  have horig : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa using hshift
  exact Real.not_summable_one_div_natCast horig

/-- In particular, gap richness, even gap-set equality with ℕ₊, does not
    imply a four-term progression. -/
theorem all_gaps_no_four : ∃ S : Set ℕ,
    D3 S = {d : ℕ | 0 < d} ∧ ¬ Erdos3Reduction.standardAP S 4 :=
  ⟨E, E_has_all_gaps, E_four_free⟩

/-- The four-free lifting obstruction can even be chosen harmonic-summable. -/
theorem complete_gaps_convergent_set : ∃ S : Set ℕ,
    Summable (fun x : S => 1/(x : ℝ)) ∧
    (¬ Summable (fun d : D3 S => 1/(d : ℝ))) ∧
    ¬ Erdos3Reduction.standardAP S 4 :=
  ⟨E, E_summable, E_gaps_not_summable, E_four_free⟩

end Erdos3GapIteration
