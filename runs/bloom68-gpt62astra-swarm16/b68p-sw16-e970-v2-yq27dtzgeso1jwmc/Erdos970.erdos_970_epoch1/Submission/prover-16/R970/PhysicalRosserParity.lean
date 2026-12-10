import Submission.R970.RosserFinite2

/-!
# Exact comparison with the even-parity sequence at the physical Rosser level

The lower state starts at `d = 1`, `b = false`. Both arguments of `cubeCut`
are physical integers: a checked take is allowed iff `d*p^3 ≤ D`. A rejected
take emits its product `e = d*p` **once**, without any continuation below `p`.

For an even-Ω integer `0 < n ≤ D` the lower polynomial on `1_{d ∣ n}` is the
ordinary survival indicator minus the number of emissions `e = n`. An initial
segment of primes (not an arbitrary subset) is important: a surviving cofactor
at a stop is rough with respect to *all* primes below `p`.
-/

namespace Erdos970.Rosser
open Finset ArithmeticFunction

/-- Physical cutoff for the classical lower Rosser sieve. Equality passes. -/
def cubeCut (D : ℕ) : Cutoff := fun d p => decide (d * p^3 ≤ D)

/-- Products at first-rejected takes, with one entry per stopped tuple. No
entry for a terminal legal leaf, and no choices made after the rejection. -/
def stoppedModuli (T : Cutoff) : List ℕ → ℕ → Bool → List ℕ
  | [], _, _ => []
  | p :: ps, d, false => stoppedModuli T ps d false ++ stoppedModuli T ps (d*p) true
  | p :: ps, d, true => stoppedModuli T ps d true ++
      (if T d p then stoppedModuli T ps (d*p) false else [d*p])

/-- The historical order in `ps` matters. `complete` says that no smaller
prime has been omitted. In particular the empty segment is admitted. -/
structure PrimeSegment (ps : List ℕ) : Prop where
  descending : ps.Pairwise (· > ·)
  prime : ∀ p ∈ ps, p.Prime
  complete : ∀ p ∈ ps, ∀ q, q.Prime → q < p → q ∈ ps

/-- The actual prime list for the strict sifting convention `p < z`. -/
def primesDescending (z : ℕ) : List ℕ := z.primesBelow.sort (· ≥ ·)

lemma primeSegment_primesDescending (z : ℕ) : PrimeSegment (primesDescending z) := by
  have hm (p : ℕ) : p ∈ primesDescending z ↔ p < z ∧ p.Prime :=
    (Finset.mem_sort _).trans Nat.mem_primesBelow
  exact ⟨(Finset.sortedGT_sort _).pairwise, fun p hp => ((hm p).mp hp).2,
    fun p hp q hq hqp => (hm q).mpr ⟨hqp.trans ((hm p).mp hp).1, hq⟩⟩

lemma PrimeSegment.smaller_in_tail {p q : ℕ} {ps : List ℕ} (h : PrimeSegment (p::ps))
    (hq : q.Prime) (hqp : q < p) : q ∈ ps :=
  (List.mem_cons.mp (h.complete p (.head _) q hq hqp)).resolve_left hqp.ne

lemma PrimeSegment.tail {p : ℕ} {ps : List ℕ} (h : PrimeSegment (p::ps)) : PrimeSegment ps :=
  ⟨(List.pairwise_cons.mp h.descending).2, fun q hq => h.prime q (.tail _ hq),
    fun q hq _ hr hrq => h.smaller_in_tail hr (hrq.trans ((List.pairwise_cons.mp h.descending).1 q hq))⟩

/-- The leaf function of the pointwise divisor test. -/
def dvdIndicator (n d : ℕ) : ℝ := if d ∣ n then 1 else 0

/-- The unforced survival indicator. -/
def survives (n : ℕ) (ps : List ℕ) : ℝ := if ∀ p ∈ ps, ¬p ∣ n then 1 else 0

/-- Abstract exact slack recursion. `S` is the exact sifted row and `V e` is
its value at an omitted take with product `e`. Upper/lower signs alternate;
a stop always contributes with the same sign as the root slack. -/
theorem siftFormula_firstStops (T : Cutoff) (N V : ℕ → ℝ) (S : List ℕ → ℕ → ℝ)
    (ok : List ℕ → ℕ → Bool → Prop)
    (hN : ∀ d b, ok [] d b → S [] d = N d)
    (hrec : ∀ p ps d b, ok (p::ps) d b → S (p::ps) d = S ps d - S ps (d*p))
    (hstate : ∀ p ps d b, ok (p::ps) d b → ok ps d b ∧ ok ps (d*p) (!b))
    (hstop : ∀ p ps d, ok (p::ps) d true → T d p = false → S ps (d*p) = V (d*p))
    (ps : List ℕ) (d : ℕ) (b : Bool) (hok : ok ps d b) :
    siftFormula T N ps d b = if b then S ps d + ((stoppedModuli T ps d b).map V).sum
      else S ps d - ((stoppedModuli T ps d b).map V).sum := by
  induction ps generalizing d b with
  | nil => cases b <;> simp [siftFormula, stoppedModuli, hN d _ hok]
  | cons p ps ih =>
    obtain ⟨hs, ht⟩ := hstate p ps d b hok
    have es := ih d b hs
    have et := ih (d*p) (!b) ht
    have hr := hrec p ps d b hok
    cases b with
    | false =>
      simp only [Bool.not_false] at et
      simp [siftFormula, stoppedModuli, hr, es, et]; ring
    | true =>
      simp only [Bool.not_true] at et
      cases hT : T d p with
      | false => simp [siftFormula, stoppedModuli, hT, hr, es, hstop _ _ _ hok hT]
      | true => simp [siftFormula, stoppedModuli, hT, hr, es, et]; ring

private def row (n : ℕ) (ps : List ℕ) (d : ℕ) : ℝ :=
  if d ∣ n ∧ ∀ q ∈ ps, ¬q ∣ n then 1 else 0

private lemma row_cons {n p d : ℕ} {ps : List ℕ} (hp : p.Prime) (hc : ¬p ∣ d) :
    row n (p::ps) d = row n ps d - row n ps (d*p) := by
  have hm : d*p ∣ n ↔ d ∣ n ∧ p ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
      fun ⟨h₁,h₂⟩ => (hp.coprime_iff_not_dvd.mpr hc).symm.mul_dvd_of_dvd_of_dvd h₁ h₂⟩
  by_cases h₁ : d ∣ n <;> by_cases h₂ : p ∣ n <;> simp [row, hm, h₁, h₂]

private lemma prime_liouville {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp only [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

private structure PState (ps : List ℕ) (d : ℕ) (b : Bool) : Prop where
  seg : PrimeSegment ps
  fresh : ∀ q ∈ ps, ¬q ∣ d
  parity : liouville d = if b then -1 else 1

private lemma stateStep {ps : List ℕ} {p d : ℕ} {b : Bool} (h : PState (p::ps) d b) :
    PState ps d b ∧ PState ps (d*p) (!b) := by
  refine ⟨⟨h.seg.tail, fun q hq => h.fresh q (.tail _ hq), h.parity⟩,
    ⟨h.seg.tail, ?_, ?_⟩⟩
  · intro q hq
    have hq' := h.seg.tail.prime q hq
    apply hq'.not_dvd_mul (h.fresh q (.tail _ hq))
    intro hqp
    exact ((List.pairwise_cons.mp h.seg.descending).1 q hq).ne
      ((Nat.prime_dvd_prime_iff_eq hq' (h.seg.prime p (.head _))).mp hqp)
  · rw [liouville_apply_mul, prime_liouville (h.seg.prime p (.head _)), h.parity]
    cases b <;> norm_num

/-- At a rejected take the cofactor is strictly below `p²`. It cannot be
prime (the two Liouville signs agree), and if it were composite, its least
prime factor would both be below `p` and divide the supposedly surviving `n`. -/
private lemma stop_iff {D n d p : ℕ} {ps : List ℕ} (hn : 0 < n) (hnD : n ≤ D)
    (hL : liouville n = 1) (hs : PState (p::ps) d true) (hT : cubeCut D d p = false) :
    (d*p ∣ n ∧ ∀ q ∈ ps, ¬q ∣ n) ↔ d*p = n := by
  have he := (stateStep hs).2
  have hLe : liouville (d*p) = 1 := he.parity
  have hfail : D < d * p^3 := by simpa [cubeCut] using hT
  constructor
  · rintro ⟨⟨m, rfl⟩, hrough⟩
    have hlt : m < p^2 := Nat.lt_of_mul_lt_mul_left (calc
      d*p*m ≤ D := hnD
      _ < d*p^3 := hfail
      _ = d*p*(p^2) := by ring)
    have hLm : liouville m = 1 := by rwa [liouville_apply_mul, hLe, one_mul] at hL
    by_contra hne
    have hm : m ≠ 1 := by rintro rfl; simp at hne
    have hnp : ¬ m.Prime := fun hp => by have := prime_liouville hp; omega
    have hmin : m.minFac < p := by
      by_contra! hle
      exact hlt.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (Nat.pos_of_mul_pos_left hn) hnp))
    exact hrough _ (hs.seg.smaller_in_tail (Nat.minFac_prime hm) hmin)
      ((Nat.minFac_dvd m).trans (dvd_mul_left ..))
  · rintro rfl; exact ⟨dvd_rfl, he.fresh⟩

private lemma sum_match (l : List ℕ) (n : ℕ) :
    (l.map (fun e => if e = n then (1:ℝ) else 0)).sum = (l.count n : ℝ) := by
  induction l with
  | nil => simp
  | cons e l ih => by_cases h : e = n <;> simp [h, ih, add_comm]

/-- Pointwise identity on the positive Liouville class, with stop multiplicity.
No `z² ≤ D` assumption is needed for the comparison itself. -/
theorem siftFormula_cubeCut_liouville {D n : ℕ} (ps : List ℕ) (hps : PrimeSegment ps)
    (hn : 0 < n) (hnD : n ≤ D) (hL : liouville n = 1) :
    siftFormula (cubeCut D) (dvdIndicator n) ps 1 false =
      survives n ps - ((stoppedModuli (cubeCut D) ps 1 false).count n : ℝ) := by
  let V (e : ℕ) : ℝ := if e = n then 1 else 0
  have HH := siftFormula_firstStops (cubeCut D) (dvdIndicator n) V (row n) PState
    (fun d _ _ => by simp [row, dvdIndicator])
    (fun p _ _ _ h => row_cons (h.seg.prime p (.head _)) (h.fresh p (.head _)))
    (fun _ _ _ _ h => stateStep h)
    (fun _ _ _ h ht => by simp only [row, V, stop_iff hn hnD hL h ht])
    ps 1 false ⟨hps, fun q hq => (hps.prime q hq).not_dvd_one, liouville_apply_one⟩
  simpa [V, row, survives, sum_match] using HH

/-- Same identity stated with the literal parity of Ω (counting multiplicity). -/
theorem siftFormula_cubeCut_even {D n : ℕ} (ps : List ℕ) (hps : PrimeSegment ps)
    (hn : 0 < n) (hnD : n ≤ D) (heven : Even (cardFactors n)) :
    siftFormula (cubeCut D) (dvdIndicator n) ps 1 false =
      survives n ps - ((stoppedModuli (cubeCut D) ps 1 false).count n : ℝ) :=
  siftFormula_cubeCut_liouville ps hps hn hnD (by rw [liouville_apply hn.ne', heven.neg_one_pow])

/-! ## Summing the pointwise equality -/

/-- Exact linearity in the divisor data, without a sign condition on weights. -/
theorem siftFormula_weighted_sum {ι : Type*} (T : Cutoff) (s : Finset ι)
    (w : ι → ℝ) (N : ι → ℕ → ℝ) (ps : List ℕ) (d : ℕ) (b : Bool) :
    siftFormula T (fun e => ∑ i ∈ s, w i * N i e) ps d b =
      ∑ i ∈ s, w i * siftFormula T (N i) ps d b := by
  induction ps generalizing d b with
  | nil => simp [siftFormula]
  | cons p ps ih =>
    cases b <;> cases hT : T d p <;> simp [siftFormula, hT, ih, mul_sub, sum_sub_distrib]

/-- Evaluate the same polynomial on weighted divisor counts in a finite set. -/
theorem siftFormula_weighted_divisors (T : Cutoff) (s : Finset ℕ) (w : ℕ → ℝ)
    (ps : List ℕ) (d : ℕ) (b : Bool) :
    siftFormula T (fun e => ∑ n ∈ s with e ∣ n, w n) ps d b =
      ∑ n ∈ s, w n * siftFormula T (dvdIndicator n) ps d b := by
  simpa [dvdIndicator, sum_filter, mul_ite] using
    siftFormula_weighted_sum T s w dvdIndicator ps d b

/-- Exactly those stopped tuples whose product is at most `D`. No distinctness
convention is implicit in the count. -/
def stopsAtLevel (D : ℕ) (ps : List ℕ) : List ℕ :=
  (stoppedModuli (cubeCut D) ps 1 false).filter (· ≤ D)

private lemma sum_weighted_count (s : Finset ℕ) (w : ℕ → ℝ) (l : List ℕ) :
    ∑ n ∈ s, w n * (l.count n : ℝ) = (l.map fun e => if e ∈ s then w e else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp [List.count_cons, mul_add, sum_add_distrib, mul_ite, ih, add_comm]

private lemma stopSum_filter {D : ℕ} (s : Finset ℕ) (w : ℕ → ℝ) (l : List ℕ)
    (h : ∀ n ∈ s, w n ≠ 0 → n ≤ D) :
    (l.map fun e => if e ∈ s then w e else 0).sum =
      ((l.filter (· ≤ D)).map fun e => if e ∈ s then w e else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases he : e ≤ D
    · simp [he, ih]
    · have hz : (if e ∈ s then w e else 0) = 0 := by
        split_ifs with hem
        · exact not_not.mp (fun hn => he (h e hem hn))
        · rfl
      simp [he, ih, hz]

/-- Exact total slack for an arbitrary finite set and arbitrary signed weights
on the positive Liouville class at level `D`. The RHS includes a tuple's
weight iff its product belongs to the finite domain. -/
theorem siftFormula_cubeCut_weighted_exact {D : ℕ} (ps : List ℕ) (hps : PrimeSegment ps)
    (s : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ n ∈ s, w n ≠ 0 → 0 < n ∧ n ≤ D ∧ liouville n = 1) :
    (∑ n ∈ s, w n * survives n ps) -
      siftFormula (cubeCut D) (fun d => ∑ n ∈ s with d ∣ n, w n) ps 1 false =
      ((stopsAtLevel D ps).map fun e => if e ∈ s then w e else 0).sum := by
  rw [siftFormula_weighted_divisors, ← sum_sub_distrib]
  calc
    _ = ∑ n ∈ s, w n * ((stoppedModuli (cubeCut D) ps 1 false).count n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      by_cases hz : w n = 0
      · simp [hz]
      · obtain ⟨hpos, hle, hL⟩ := hs n hn hz
        rw [siftFormula_cubeCut_liouville ps hps hpos hle hL]; ring
    _ = _ := (sum_weighted_count ..).trans
      (stopSum_filter s w _ fun n hn hz => (hs n hn hz).2.1)

/-- Two-sided finite weighted estimate. The majorant is `2*K` times the
number of first-stopped tuples of product **at most `D`**, not all leaves. -/
theorem siftFormula_cubeCut_weighted {D : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (ps : List ℕ) (hps : PrimeSegment ps) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n ∧ w n ≤ 2*K)
    (hs : ∀ n ∈ s, w n ≠ 0 → 0 < n ∧ n ≤ D ∧ liouville n = 1) :
    let E := (∑ n ∈ s, w n * survives n ps) -
      siftFormula (cubeCut D) (fun d => ∑ n ∈ s with d ∣ n, w n) ps 1 false
    0 ≤ E ∧ E ≤ 2*K * ((stopsAtLevel D ps).length : ℝ) := by
  dsimp only
  rw [siftFormula_cubeCut_weighted_exact ps hps s w hs]
  constructor
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    split_ifs with he
    · exact (hw e he).1
    · rfl
  · have H (e : ℕ) : (if e ∈ s then w e else 0) ≤ 2*K := by
      split_ifs with he
      · exact (hw e he).2
      · positivity
    simpa [List.map_const', nsmul_eq_mul, mul_comm (2*K)] using
      (List.sum_le_sum (l := stopsAtLevel D ps) (g := fun _ => 2*K) fun e _ => H e)

/-- Usual interval form, bounding even the sum of *absolute* pointwise
errors. On `Ioc 0 D` only the parity support condition has to be supplied. -/
theorem siftFormula_cubeCut_weighted_l1 {D : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (ps : List ℕ) (hps : PrimeSegment ps) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Ioc 0 D, 0 ≤ w n ∧ w n ≤ 2*K)
    (hs : ∀ n ∈ Ioc 0 D, w n ≠ 0 → liouville n = 1) :
    (∑ n ∈ Ioc 0 D, w n * |survives n ps - siftFormula (cubeCut D) (dvdIndicator n) ps 1 false|) ≤
      2*K * ((stopsAtLevel D ps).length : ℝ) := by
  have H := (siftFormula_cubeCut_weighted hK ps hps (Ioc 0 D) w hw
    (fun n hn hz => ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2, hs n hn hz⟩)).2
  rw [siftFormula_weighted_divisors, ← sum_sub_distrib] at H
  refine le_trans (le_of_eq (sum_congr rfl ?_)) H
  intro n hn
  by_cases hz : w n = 0
  · simp [hz]
  · rw [siftFormula_cubeCut_liouville ps hps (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2 (hs n hn hz)]
    simp only [sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    ring

/-! ## Error at individual divisor leaves -/

private lemma take_error {x y z t A B : ℝ} (hl : |x-z| ≤ A) (hr : |y-t| ≤ B) :
    |(x-y) - (z-t)| ≤ A+B := by
  rw [sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add hl hr)

/-- A local Lipschitz estimate for *any* two leaf functions and *any* cutoff.
Only errors on actually visited moduli are needed. The list sum, like the
polynomial itself, counts multiplicities even if primes are repeated. -/
theorem siftFormula_error_weighted_leaves_between (T : Cutoff) (N M err : ℕ → ℝ)
    (ps : List ℕ) (d : ℕ) (b : Bool)
    (hE : ∀ r ∈ moduli T ps d b, |N r - M r| ≤ err r) :
    |siftFormula T N ps d b - siftFormula T M ps d b| ≤ ((moduli T ps d b).map err).sum := by
  induction ps generalizing d b with
  | nil => simpa [siftFormula, moduli] using hE d (by simp [moduli])
  | cons p ps ih =>
    cases b <;> cases hT : T d p <;> simp [siftFormula, moduli, hT] at hE ⊢
    all_goals first
      | exact ih _ _ hE
      | exact take_error (ih _ _ (fun r hr => hE r (.inl hr))) (ih _ _ (fun r hr => hE r (.inr hr)))

/-- Evaluation on the exact reciprocal model, at either state. -/
theorem siftFormula_reciprocal (T : Cutoff) (X : ℝ) (ps : List ℕ) (d : ℕ) (b : Bool) :
    siftFormula T (fun r => X / (r:ℝ)) ps d b = X/d * main T (fun p => 1/(p:ℝ)) ps d b := by
  induction ps generalizing d b with
  | nil => simp [siftFormula, main]
  | cons p ps ih =>
    have hf : X / ((d*p : ℕ):ℝ) = X/d * (1/(p:ℝ)) := by push_cast; ring
    cases b <;> cases hT : T d p <;>
      simp only [siftFormula, main, hT, ih, hf, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_sub, mul_assoc]

/-- Variable-error generalization of `siftFormula_error`, for the `X/d`
model. No uniform bound, and no hypotheses away from `moduli`, are needed. -/
theorem siftFormula_error_weighted_leaves (T : Cutoff) (N : ℕ → ℝ) (X : ℝ) (err : ℕ → ℝ)
    (ps : List ℕ) (d : ℕ) (b : Bool)
    (hE : ∀ r ∈ moduli T ps d b, |N r - X / (r:ℝ)| ≤ err r) :
    |siftFormula T N ps d b - X/d * main T (fun p => 1/(p:ℝ)) ps d b| ≤
      ((moduli T ps d b).map err).sum := by
  rw [← siftFormula_reciprocal]
  exact siftFormula_error_weighted_leaves_between T N _ err ps d b hE

end Erdos970.Rosser
