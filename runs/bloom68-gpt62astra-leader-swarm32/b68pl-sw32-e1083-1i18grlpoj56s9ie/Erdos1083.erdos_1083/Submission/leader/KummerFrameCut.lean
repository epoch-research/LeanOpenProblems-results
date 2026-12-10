import Submission.PolynomialFrameDerivation
import Submission.KummerPieces

/-! Weighted frame cuts for finite power maps.  All coordinates of weight greater than
one are frame-constant, so the pulled-back vector field has polynomial coefficients.
A bounded transverse equation for the complete union over a prime contracts to a bounded
weighted transverse equation downstairs.  Branch coordinates need only be generically
nonzero; no irreducibility of the full inverse image is assumed. -/

namespace Erdos1083.KummerFrameCut
open MvPolynomial KummerPieces
noncomputable section
variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K

@[simp] theorem lift_var (w : σ → ℕ) (i : σ) :
    lift w (X i : R) = X i ^ w i := by
  classical
  have h : raiseExp w (Finsupp.single i 1) = Finsupp.single i (w i) := by
    ext j
    by_cases hj : i = j <;> simp [hj]
  rw [X_pow_eq_monomial]
  exact (lift_monomial w (Finsupp.single i 1) (1 : K)).trans (congrArg (fun m ↦ monomial m 1) h)

/-- Velocity on root coordinates above a field that fixes the heavy variables. -/
def up (w : σ → ℕ) (v : σ → R) : σ → R :=
  fun i ↦ if w i = 1 then lift w (v i) else 0

section Derivative
variable {k : Type*} [Field k] [Algebra k K]

/-- Pullback of the polynomial frame field through a Kummer cover. -/
theorem commute (d : Derivation k K K) (w : σ → ℕ) (v : σ → R)
    (hv : ∀ i, w i ≠ 1 → v i = 0) (f : R) :
    FrameDerivation.lift d (up w v) (lift w f) = lift w (FrameDerivation.lift d v f) := by
  have hx (i : σ) : FrameDerivation.lift d (up w v) (lift w (X i)) = lift w (v i) := by
    rw [lift_var]
    by_cases h : w i = 1
    · simp [h, up]
    · simp [Derivation.leibniz_pow, h, hv i h, up]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      FrameDerivation.lift_X, hf, hx]

/-- Noninvariance of a prime gives a witness on *every* prime above it. -/
theorem nonstable_above (d : Derivation k K K) (w : σ → ℕ) (v : σ → R)
    (hv : ∀ i, w i ≠ 1 → v i = 0) {P Q : Ideal R} (hPQ : P = Q.comap (lift w))
    {g : R} (hg : g ∈ P) (hdg : FrameDerivation.lift d v g ∉ P) :
    lift w g ∈ Q ∧ FrameDerivation.lift d (up w v) (lift w g) ∉ Q := by
  rw [commute d w v hv]
  subst P
  exact ⟨hg,hdg⟩
end Derivative

/-- Character components have weighted degree at most the original ordinary degree. -/
theorem wt_piece_le (w : σ → ℕ) (hw : ∀ i, 0 < w i) (e : Index w) (F : R) :
    weightedTotalDegree w (piece w hw e F) ≤ F.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h := piece_weight_le w hw e F hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m _ (by simp)]
  simpa only [smul_eq_mul, mul_comm] using (Nat.le_add_left _ _).trans h

section Prime
variable [IsAlgClosed K] [CharZero K]

omit [Fintype σ] in
/-- Full-size root grid above any point off the heavy branch divisor. Light coordinates may vanish. -/
private theorem grid (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → K)
    (hy : ∀ i, w i ≠ 1 → y i ≠ 0) :
    ∃ S : σ → Finset K, (∀ i, w i ≤ (S i).card) ∧ (∀ i, ∀ z ∈ S i, z ^ w i = y i) := by
  classical
  let S (i : σ) := if w i = 1 then {y i} else Polynomial.nthRootsFinset (w i) (y i)
  refine ⟨S, ?_, ?_⟩
  · intro i
    by_cases h : w i = 1
    · simp [S,h]
    · have : NeZero ((w i : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
      obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (w i)
      simp only [S, h, if_false, Polynomial.nthRootsFinset]
      rw [← Multiset.toFinset_eq (hζ.nthRoots_nodup (hy i h)), Finset.card_mk,
        hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i))]
  · intro i z hz
    by_cases h : w i = 1
    · simpa [S,h] using hz
    · exact (Polynomial.mem_nthRootsFinset (hw i) (y i)).mp (by simpa [S,h] using hz)

/-- Every residue piece of a polynomial on the reduced full inverse image vanishes
on the original prime.  This statement includes singular primes and reducible covers. -/
theorem piece_mem_of_mem_radical (w : σ → ℕ) (hw : ∀ i, 0 < w i) (P : Ideal R)
    [hp : P.IsPrime] (hX : ∀ i, w i ≠ 1 → X i ∉ P) {F : R}
    (hF : F ∈ (P.map (lift w)).radical) (e : Index w) : piece w hw e F ∈ P := by
  classical
  let S := Finset.univ.filter (fun i ↦ w i ≠ 1)
  let H : R := ∏ i ∈ S, X i
  have hH : H ∉ P := fun h ↦ by
    obtain ⟨i,hi,hi'⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hX i (Finset.mem_filter.mp hi).2 hi'
  apply (hp.mem_or_mem (x := H) (y := piece w hw e F) ?_).resolve_left hH
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) P]
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  rw [map_mul, aeval_eq_eval]
  by_cases h : eval y H = 0
  · simp [h]
  apply mul_eq_zero_of_right
  have hy0 (i : σ) (hi : w i ≠ 1) : y i ≠ 0 := by
    intro h0
    apply h
    simp only [H, map_prod, eval_X]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩) h0
  obtain ⟨A,hA,hpow⟩ := grid w hw y hy0
  apply (vanishes_on_fiber_iff w hw y A hA hpow F).1 _ e
  intro z hz
  have heq : (fun i ↦ z i ^ w i) = y := funext fun i ↦ hpow i _ (hz i)
  have hle : P.map (lift w) ≤ RingHom.ker (eval z) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change eval z (lift w f) = 0
    rw [eval_lift, heq]
    exact (mem_zeroLocus_iff.mp hy) f hf
  have : F ∈ (RingHom.ker (eval z)).radical := Ideal.radical_mono hle hF
  rwa [(RingHom.ker_isPrime (eval z)).radical] at this

/-- A proper bounded-degree separator for two full inverse images descends; the comparison
prime need not avoid branch hyperplanes. -/
theorem exists_weighted_separator (w : σ → ℕ) (hw : ∀ i, 0 < w i) (P Q : Ideal R)
    [P.IsPrime] (hX : ∀ i, w i ≠ 1 → X i ∉ P) {F : R}
    (hF : F ∈ (P.map (lift w)).radical) (hQ : F ∉ (Q.map (lift w)).radical) :
    ∃ g ∈ P, weightedTotalDegree w g ≤ F.totalDegree ∧ g ∉ Q := by
  classical
  by_contra! h
  apply hQ
  apply Ideal.le_radical
  rw [← reconstruct w hw F]
  apply Ideal.sum_mem
  intro e _
  apply Ideal.mul_mem_left
  exact Ideal.mem_map_of_mem _ (h _ (piece_mem_of_mem_radical w hw P hX hF e) (wt_piece_le w hw e F))

/-- A transverse ordinary-degree equation on the full Kummer lift yields a transverse
weighted-degree equation downstairs. -/
theorem exists_weighted_transverse {k : Type*} [Field k] [Algebra k K]
    (d : Derivation k K K) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (v : σ → R)
    (hv : ∀ i, w i ≠ 1 → v i = 0) (P Q : Ideal R) [P.IsPrime]
    (hX : ∀ i, w i ≠ 1 → X i ∉ P) (hPQ : P ≤ Q.comap (lift w)) {F : R}
    (hF : F ∈ (P.map (lift w)).radical) (hQ : FrameDerivation.lift d (up w v) F ∉ Q) :
    ∃ g ∈ P, weightedTotalDegree w g ≤ F.totalDegree ∧ FrameDerivation.lift d v g ∉ P := by
  classical
  by_contra! h
  apply hQ
  rw [← reconstruct w hw F, map_sum]
  apply Ideal.sum_mem
  intro e _
  have hg := piece_mem_of_mem_radical w hw P hX hF e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, commute d w v hv]
  exact Q.add_mem (Q.mul_mem_left _ (hPQ (h _ hg (wt_piece_le w hw e F))))
    (Q.mul_mem_right _ (hPQ hg))
end Prime
end
end Erdos1083.KummerFrameCut

#print axioms Erdos1083.KummerFrameCut.commute
#print axioms Erdos1083.KummerFrameCut.nonstable_above
#print axioms Erdos1083.KummerFrameCut.exists_weighted_separator
#print axioms Erdos1083.KummerFrameCut.exists_weighted_transverse
