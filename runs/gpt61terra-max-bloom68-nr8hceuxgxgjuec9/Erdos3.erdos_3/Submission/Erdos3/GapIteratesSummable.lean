import Submission.Erdos3.ReciprocalGapCounterexample

/-!
# All iterated 3-AP gap sets of the counterexample are summable

A union of initial multiples of nested positive moduli is closed under the
3-AP-gap operator.  The counterexample's gap set sits in such a summable
cover, so every positive gap iterate has a convergent reciprocal sum.  The
module does not import the conjecture specification.
-/

open scoped BigOperators

namespace Erdos3GapIterates

open Erdos3GapCounterexample

/-- Union of initial intervals of multiples of the prescribed moduli. -/
def nestedRanges (q R : ℕ → ℕ) : Set ℕ :=
  ⋃ m : ℕ, {n : ℕ | ∃ t, 0 < t ∧ t ≤ R m ∧ n = q m*t}

/-- Initial multiples of a chain of moduli are closed under taking 3-AP gaps. -/
theorem nestedRanges_gap_closed (q R : ℕ → ℕ)
    (hq : ∀ m, 0 < q m) (hchain : ∀ i j, i ≤ j → q i ∣ q j) :
    D3 (nestedRanges q R) ⊆ nestedRanges q R := by
  intro d hd
  obtain ⟨hdpos,x,hx,h1,h2⟩ := hd
  obtain ⟨l, s, hs, hsR, hxe⟩ := Set.mem_iUnion.mp hx
  have hxpos : 0 < x := by rw [hxe]; exact Nat.mul_pos (hq l) hs
  obtain ⟨i, u, hu, huR, huEq⟩ := Set.mem_iUnion.mp h1
  obtain ⟨j, v, hv, hvR, hvEq⟩ := Set.mem_iUnion.mp h2
  have haux (m t : ℕ) (hdiv : q m ∣ d) (htR : t ≤ R m)
      (hsmall : d < q m*t) : d ∈ nestedRanges q R := by
    obtain ⟨w, hw⟩ := hdiv
    have hdEq : d = q m*w := hw
    have hwpos : 0 < w := by
      rw [hdEq] at hdpos
      exact Nat.pos_of_mul_pos_left hdpos
    have hmul := Nat.mul_le_mul_left (q m) htR
    have hwR : w ≤ R m := by
      apply Nat.le_of_mul_le_mul_left _ (hq m)
      omega
    exact Set.mem_iUnion.mpr ⟨m,w,hwpos,hwR,hdEq⟩
  rcases le_total i j with hij | hji
  · have hdiv1 : q i ∣ x+d := by
      rw [huEq]
      exact dvd_mul_right _ _
    have hdiv2 : q i ∣ x+2*d := by
      apply (hchain i j hij).trans
      rw [hvEq]
      exact dvd_mul_right _ _
    have hdivd : q i ∣ d := by
      have hs := Nat.dvd_sub hdiv2 hdiv1
      have he : (x+2*d)-(x+d) = d := by omega
      simpa [he] using hs
    apply haux i u hdivd huR
    omega
  · have hdiv1 : q j ∣ x+d := by
      apply (hchain j i hji).trans
      rw [huEq]
      exact dvd_mul_right _ _
    have hdiv2 : q j ∣ x+2*d := by
      rw [hvEq]
      exact dvd_mul_right _ _
    have hdivd : q j ∣ d := by
      have hs := Nat.dvd_sub hdiv2 hdiv1
      have he : (x+2*d)-(x+d) = d := by omega
      simpa [he] using hs
    apply haux j v hdivd hvR
    omega

/-- A summable nested-multiple cover for the counterexample's gap set. -/
def gapCover : Set ℕ := nestedRanges (fun m => 3^m) gapIndex

lemma gapCover_iff (d : ℕ) : d ∈ gapCover ↔
    ∃ p : Σ m : ℕ, Fin (gapIndex m), gapEval p = d := by
  constructor
  · intro hd
    obtain ⟨m,t,ht,htR,he⟩ := Set.mem_iUnion.mp hd
    refine ⟨⟨m,⟨t-1,by omega⟩⟩, ?_⟩
    unfold gapEval
    rw [he]
    change 3^m * ((t-1)+1) = 3^m*t
    congr 1
    omega
  · rintro ⟨⟨m,t⟩, he⟩
    apply Set.mem_iUnion.mpr
    refine ⟨m, (t : ℕ)+1, by omega, by have := t.isLt; omega, ?_⟩
    simpa [gapEval] using he.symm

lemma gaps_in_cover : D3 A ⊆ gapCover := by
  intro d hd
  exact (gapCover_iff d).mpr (gap_covered hd)

lemma gapCover_closed : D3 gapCover ⊆ gapCover := by
  apply nestedRanges_gap_closed
  · intro m
    positivity
  · intro i j hij
    exact Nat.pow_dvd_pow 3 hij

lemma gapCover_summable : Summable (fun d : gapCover => 1/(d : ℝ)) := by
  let pick : gapCover → (Σ m : ℕ, Fin (gapIndex m)) :=
    fun d => Classical.choose ((gapCover_iff d).mp d.property)
  have hpick (d : gapCover) : gapEval (pick d) = (d : ℕ) :=
    Classical.choose_spec ((gapCover_iff d).mp d.property)
  have hinj : Function.Injective pick := by
    intro d e hde
    apply Subtype.ext
    rw [← hpick d, ← hpick e, hde]
  have hs := gap_cover_summable.comp_injective hinj
  simpa only [Function.comp_def, hpick] using hs

/-- The 3-AP gap operator is monotone. -/
lemma D3_mono {S T : Set ℕ} (h : S ⊆ T) : D3 S ⊆ D3 T := by
  rintro d ⟨hd,a,ha,hb,hc⟩
  exact ⟨hd,a,h ha,h hb,h hc⟩

/-- Every positive iterate stays within the same summable cover. -/
theorem iterates_in_cover (r : ℕ) : (D3^[r+1]) A ⊆ gapCover := by
  induction r with
  | zero => simpa using gaps_in_cover
  | succ r ih =>
    rw [show r.succ+1 = (r+1).succ by omega, Function.iterate_succ_apply']
    exact (D3_mono ih).trans gapCover_closed

/-- Although A has divergent reciprocal sum, every positive iterate of its
    3-AP gap set has a convergent reciprocal sum. -/
theorem all_positive_iterates_summable (r : ℕ) :
    Summable (fun d : (D3^[r+1]) A => 1/(d : ℝ)) := by
  let f : ((D3^[r+1]) A) → gapCover := fun d => ⟨d, iterates_in_cover r d.property⟩
  have hinj : Function.Injective f := by
    intro d e hde
    apply Subtype.ext
    have he := congrArg (fun x : gapCover => (x : ℕ)) hde
    simpa [f] using he
  have hs := gapCover_summable.comp_injective hinj
  simpa only [Function.comp_def, f] using hs

end Erdos3GapIterates
