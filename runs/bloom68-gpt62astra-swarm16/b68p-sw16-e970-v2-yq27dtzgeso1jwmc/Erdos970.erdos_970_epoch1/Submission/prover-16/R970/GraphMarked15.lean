import Submission.R970.FundamentalBags10
import Submission.R970.GraphPolyScore15

/-!
# From the ordinary stopped polynomials to physical graph indices

`B.lower` for `F` and `U.upper` for `F ∪ E` are the actual f299 supports.
The *single* signed test lives on their union. Its prime-word score at shift
one is bounded by the number of `j ∈ [1,N]` for which the integer
`graphX a b P + P*j` misses all labels in `F` and hits some label in `E`.
Neither disjoint supports nor disjoint prime sets are assumed.
-/
noncomputable section
namespace Erdos970.GraphAnnular
open Finset GraphSlope GraphPoly
open scoped GraphSlope

/-- Difference of the two zero-extended signed coefficient functions. -/
def testCoeff (L U : Finset ℕ) (d : ℕ) : ℝ :=
  FundamentalUnits.coeff L d - FundamentalUnits.coeff U d

theorem testCoeff_overlap {L U : Finset ℕ} {d : ℕ} (hl : d ∈ L) (hu : d ∈ U) :
    testCoeff L U d = 0 := by simp [testCoeff, FundamentalUnits.coeff, hl, hu]

theorem abs_testCoeff_le (L U : Finset ℕ) (d : ℕ) : |testCoeff L U d| ≤ 2 := by
  have oneBound (A : Finset ℕ) : |FundamentalUnits.coeff A d| ≤ 1 := by
    by_cases hd : d ∈ A <;> simp [FundamentalUnits.coeff, hd]
  exact (abs_sub ..).trans (by linarith only [oneBound L, oneBound U])

/-- This identity includes the case of overlap, for *any* evaluation. -/
theorem test_eval (L U : Finset ℕ) (v : ℕ → ℝ) :
    (∑ d ∈ L ∪ U, testCoeff L U d * v d) = Fundamental.eval L v - Fundamental.eval U v := by
  have extend (A : Finset ℕ) (h : A ⊆ L ∪ U) :
      (∑ d ∈ L ∪ U, FundamentalUnits.coeff A d * v d) = Fundamental.eval A v := by
    rw [FundamentalUnits.eval_eq_coeff]
    exact (sum_subset h (fun d _ hd => by simp [hd])).symm
  simp only [testCoeff, sub_mul, sum_sub_distrib, extend L subset_union_left,
    extend U subset_union_right]

/-- Per-site model main (not multiplied by the length). -/
def delta (L U : Finset ℕ) : ℝ :=
  Fundamental.eval L EulerBridge.recip - Fundamental.eval U EulerBridge.recip

theorem delta_eq_sum (L U : Finset ℕ) :
    delta L U = ∑ d ∈ L ∪ U, testCoeff L U d / d := by
  simpa only [delta, EulerBridge.recip, mul_one_div] using (test_eval L U EulerBridge.recip).symm

theorem test_main (N : ℕ) (L U : Finset ℕ) :
    Radial.main N (L ∪ U) (testCoeff L U) = (N : ℝ) * delta L U := by
  rw [delta_eq_sum, mul_sum, Radial.main]
  exact sum_congr rfl fun d _ => by ring

/-- The Euler gap below is where a client's annulus mass estimate plugs in. -/
def gap (eps : ℝ) (F E : Finset ℕ) : ℝ :=
  (1-eps) * Fundamental.euler F - (1+eps) * Fundamental.euler (F ∪ E)

section Brackets
variable {F E : Finset ℕ} {D : ℕ} {eps : ℝ}
variable (B : Fundamental.Bracket F D eps) (U : Fundamental.Bracket (F ∪ E) D eps)

theorem gap_le_delta : gap eps F E ≤ delta B.lower U.upper :=
  sub_le_sub B.harmonic.1 U.harmonic.2

theorem test_support {d : ℕ} (hd : d ∈ B.lower ∪ U.upper) :
    Squarefree d ∧ d.primeFactors ⊆ F ∪ E ∧ d ≤ D := by
  rcases mem_union.mp hd with hl | hu
  · obtain ⟨hs, hf, hD⟩ := B.support d (mem_union_left _ hl)
    exact ⟨hs, hf.trans subset_union_left, hD⟩
  · exact U.support d (mem_union_right _ hu)

theorem test_support_level : B.lower ∪ U.upper ⊆ Icc 1 D := by
  intro d hd
  obtain ⟨hs, _, hD⟩ := test_support B U hd
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, hD⟩

/-- One Boolean mask, one signed test. This is a sitewise lower bound before
summing, not a bound on a difference of separately averaged discrepancies. -/
theorem test_le_marked (H : Finset ℕ) :
    (∑ d ∈ B.lower ∪ U.upper, testCoeff B.lower U.upper d * Fundamental.allHit H d) ≤
      Fundamental.marked F E H := by
  rw [test_eval, Fundamental.marked_eq_sub]
  exact sub_le_sub (B.pointwise H).1 (U.pointwise H).2
end Brackets

/-- f299 stores primes as naturals; the graph word uses the prime subtype. -/
def coords (T : Finset ℕ) : Finset Nat.Primes := T.subtype Nat.Prime

@[simp] theorem mem_coords {p : Nat.Primes} {T : Finset ℕ} : p ∈ coords T ↔ (p : ℕ) ∈ T :=
  mem_subtype

theorem dvd_period_of_support {d : ℕ} {T : Finset ℕ} (hs : Squarefree d)
    (hf : d.primeFactors ⊆ T) : d ∣ period (coords T) := by
  let M := period (coords T)
  have h : d.primeFactors ⊆ M.primeFactors := by
    dsimp only [M]; rw [primeFactors_period]
    intro p hp
    exact mem_image.mpr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, mem_coords.mpr (hf hp), rfl⟩
  have hv := prod_dvd_prod_of_subset _ _ id h
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hs] using hv.trans (Nat.prod_primeFactors_dvd M)

/-- The actual unscaled integer site on a graph slope. -/
def site (a b : ℤ) (P j : ℕ) : ℤ := graphX a b P + (P : ℤ) * j

/-- Actual residue comparison at an integer, with the proof needed to look
up its label. It is false off the primes. -/
def Hits (r : Labels) (x : ℤ) (p : ℕ) : Prop := ∃ h : p.Prime, (x : ZMod p) = r ⟨p, h⟩

/-- No CRT-word or synthetic slope in this predicate. -/
def MarkedAt (F E : Finset ℕ) (r : Labels) (x : ℤ) : Prop :=
  (∀ p ∈ F, ¬ Hits r x p) ∧ ∃ p ∈ E, Hits r x p

open scoped Classical in
/-- Distinct *indices*, not hits counted with the multiplicity of mark primes. -/
def markedIndices (N : ℕ) (F E : Finset ℕ) (a b : ℤ) (P : ℕ) (r : Labels) : Finset ℕ :=
  (Icc 1 N).filter fun j => MarkedAt F E r (site a b P j)

@[simp] theorem mem_markedIndices {N j : ℕ} {F E : Finset ℕ} {a b : ℤ} {P : ℕ} {r : Labels} :
    j ∈ markedIndices N F E a b P r ↔
      (1 ≤ j ∧ j ≤ N) ∧ (∀ p ∈ F, ¬ Hits r (site a b P j) p) ∧ ∃ p ∈ E, Hits r (site a b P j) p := by
  classical
  unfold markedIndices
  rw [mem_filter, mem_Icc]
  rfl

open scoped Classical in
def hitMask (T : Finset ℕ) (r : Labels) (x : ℤ) : Finset ℕ := T.filter (Hits r x)

/-- Undo division by `P` locally. This includes primes dividing `b`: only
`P`, never `b`, is inverted in a small coordinate. -/
theorem primeWord_hit_iff {S : Finset Nat.Primes} (a b : ℤ) (P j : ℕ) (r : Labels)
    (p : S) (hP : P.Prime) (hp : (p : ℕ) < P) :
    (j : ZMod (p : ℕ)) = primeWord S a b P r p ↔ Hits r (site a b P j) (p : ℕ) := by
  have hn : (P : ZMod (p : ℕ)) ≠ 0 := fun hz =>
    (hP.eq_one_or_self_of_dvd _ ((ZMod.natCast_eq_zero_iff ..).mp hz)).elim p.val.2.ne_one hp.ne
  rw [primeWord, eq_div_iff hn]
  constructor
  · intro h
    refine ⟨p.val.2, ?_⟩
    change (site a b P j : ZMod (p : ℕ)) = r p.val
    push_cast [site]
    linear_combination h
  · rintro ⟨_, h⟩
    change (site a b P j : ZMod (p : ℕ)) = r p.val at h
    push_cast [site] at h
    linear_combination h

/-- All prime-factor requests in the word are exactly the f299 `allHit` test
on the mask of physical hits. There is no independence assumption. -/
theorem word_all_iff (T : Finset ℕ) (a b : ℤ) (P j d : ℕ) (r : Labels)
    (hd : d ≠ 0) (hf : d.primeFactors ⊆ T)
    (hP : P.Prime) (hsmall : ∀ p ∈ T, p < P) :
    (∀ p : coords T, (p : ℕ) ∣ d → (j : ZMod (p : ℕ)) = primeWord (coords T) a b P r p) ↔
      d.primeFactors ⊆ hitMask T r (site a b P j) := by
  classical
  constructor
  · intro h q hq
    let p : coords T := ⟨⟨q, Nat.prime_of_mem_primeFactors hq⟩, mem_coords.mpr (hf hq)⟩
    exact mem_filter.mpr ⟨hf hq, (primeWord_hit_iff a b P j r p hP (hsmall q (hf hq))).mp
      (h p (Nat.dvd_of_mem_primeFactors hq))⟩
  · intro h p hpd
    have hm := mem_coords.mp p.property
    exact (primeWord_hit_iff a b P j r p hP (hsmall _ hm)).mpr
      (mem_filter.mp (h (Nat.mem_primeFactors.mpr ⟨p.val.2, hpd, hd⟩))).2

private theorem sum_one_range (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range N, f (1+j)) = ∑ j ∈ Icc 1 N, f j := by
  simpa only [Nat.Ico_zero_eq_range, zero_add, Ico_add_one_right_eq_Icc] using sum_Ico_add f 0 N 1

/-- Exact finite bridge: the shift `1` in `trialScore` corresponds to the
closed interval `Icc 1 N` of physical indices. -/
theorem trialScore_eq_sites (N : ℕ) (T A : Finset ℕ) (c : ℕ → ℝ) (a b : ℤ) (P : ℕ) (r : Labels)
    (hd : ∀ d ∈ A, d ≠ 0 ∧ d.primeFactors ⊆ T) (hP : P.Prime) (hsmall : ∀ p ∈ T, p < P) :
    trialScore N 1 A c (primeWord (coords T) a b P r) =
      ∑ j ∈ Icc 1 N, ∑ d ∈ A, c d * Fundamental.allHit (hitMask T r (site a b P j)) d := by
  classical
  rw [trialScore, sum_comm (s := Icc 1 N)]
  apply sum_congr rfl; intro d hm
  rw [← mul_sum]
  congr 1
  rw [← sum_one_range, ← sum_boole]
  apply sum_congr rfl; intro j _
  have h := word_all_iff T a b P (1+j) d r (hd d hm).1 (hd d hm).2 hP hsmall
  unfold Fundamental.allHit
  apply if_congr _ rfl rfl
  refine Iff.trans ?_ h
  apply forall_congr'; intro p
  have e : ((1 + (j : ℤ) : ℤ) : ZMod (p : ℕ)) = ((1+j : ℕ) : ZMod (p : ℕ)) := by push_cast; rfl
  rw [e]

open scoped Classical in
theorem marked_hitMask (F E : Finset ℕ) (r : Labels) (x : ℤ) :
    Fundamental.marked F E (hitMask (F ∪ E) r x) = if MarkedAt F E r x then 1 else 0 := by
  have miss : Disjoint F (hitMask (F ∪ E) r x) ↔ ∀ p ∈ F, ¬ Hits r x p := by
    rw [disjoint_left]
    exact ⟨fun h p hp hh => h hp (mem_filter.mpr ⟨mem_union_left E hp, hh⟩),
      fun h p hp hh => h p hp (mem_filter.mp hh).2⟩
  have hit : ¬ Disjoint E (hitMask (F ∪ E) r x) ↔ ∃ p ∈ E, Hits r x p := by
    rw [not_disjoint_iff]
    exact ⟨fun ⟨p,hp,hh⟩ => ⟨p,hp,(mem_filter.mp hh).2⟩,
      fun ⟨p,hp,hh⟩ => ⟨p,hp,mem_filter.mpr ⟨mem_union_right F hp,hh⟩⟩⟩
  unfold Fundamental.marked
  exact if_congr (and_congr miss hit) rfl rfl

/-- The signed score on *each genuine prime slope* is bounded by a single
natural count of marked physical indices. No per-divisor discrepancy required. -/
theorem trialScore_le_markedIndices {F E : Finset ℕ} {D : ℕ} {eps : ℝ}
    (B : Fundamental.Bracket F D eps) (U : Fundamental.Bracket (F ∪ E) D eps)
    (N : ℕ) (a b : ℤ) (P : ℕ) (r : Labels) (hP : P.Prime) (hsmall : ∀ p ∈ F ∪ E, p < P) :
    trialScore N 1 (B.lower ∪ U.upper) (testCoeff B.lower U.upper)
      (primeWord (coords (F ∪ E)) a b P r) ≤ ((markedIndices N F E a b P r).card : ℝ) := by
  classical
  rw [trialScore_eq_sites N _ _ _ a b P r (fun d hd =>
    ⟨(test_support B U hd).1.ne_zero, (test_support B U hd).2.1⟩) hP hsmall]
  refine (sum_le_sum (fun j _ => test_le_marked B U (hitMask (F ∪ E) r (site a b P j)))).trans_eq ?_
  simp only [marked_hitMask, sum_boole, markedIndices]

end Erdos970.GraphAnnular
