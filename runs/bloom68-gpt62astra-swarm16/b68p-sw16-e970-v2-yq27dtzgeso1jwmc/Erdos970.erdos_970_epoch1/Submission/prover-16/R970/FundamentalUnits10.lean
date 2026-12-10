import Submission.R970.FundamentalUnitsModel
import Submission.R970.FundamentalUnitsLevel

/-!
# Finite two-sided fundamental lemma for prime-unit coordinates

`fundamental` chooses one exponent depending only on the relative tolerance.
For each sieve set and each admissible local denominator, the *same two*
coefficient sets give the Boolean-site inequalities and the relative Euler
mean estimates. The denominators are not the labels of the monomials.
-/
namespace Erdos970.FundamentalUnits
open EulerLoss EulerBridge Rosser Finset
open Fundamental (sgn eval misses allHit)
noncomputable section

/-- Coefficient at an arbitrary index; `eval` sums just on its support `S`. -/
def coeff (S : Finset ℕ) (d : ℕ) : ℝ := if d ∈ S then sgn d else 0

@[simp] theorem coeff_of_notMem {S : Finset ℕ} {d : ℕ} (h : d ∉ S) : coeff S d = 0 :=
  if_neg h

theorem coeff_of_mem {S : Finset ℕ} {d : ℕ} (h : d ∈ S) : coeff S d = 1 ∨ coeff S d = -1 := by
  rw [coeff, if_pos h]
  have he := Fundamental.abs_sgn d
  rcases le_total 0 (sgn d) with hp | hn
  · exact Or.inl ((abs_of_nonneg hp).symm.trans he)
  · rw [abs_of_nonpos hn] at he; exact Or.inr (by linarith)

theorem eval_eq_coeff (S : Finset ℕ) (N : ℕ → ℝ) :
    eval S N = ∑ d ∈ S, coeff S d * N d :=
  sum_congr rfl (fun d hd => by rw [coeff, if_pos hd])

/-- Two squarefree divisor polynomials. The model inequalities are split into
outer relative-error estimates and the inner ordering about the exact mass. -/
structure Bracket (P : Finset ℕ) (den : ℕ → ℕ) (D : ℕ) (eps : ℝ) where
  lower : Finset ℕ
  upper : Finset ℕ
  support : ∀ d ∈ lower ∪ upper, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ D
  pointwise : ∀ hit : Finset ℕ,
    eval lower (allHit hit) ≤ misses P hit ∧ misses P hit ≤ eval upper (allHit hit)
  harmonic : (1-eps) * euler den P ≤ eval lower (model den) ∧
    eval upper (model den) ≤ (1+eps) * euler den P
  encloses : eval lower (model den) ≤ euler den P ∧ euler den P ≤ eval upper (model den)

private theorem signed_leaves (T : Cutoff) (N : ℕ → ℝ) (ps : List ℕ) (d : ℕ) (b : Bool)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime ∧ ¬ p ∣ d) (hd : d ≠ 0) :
    ((moduli T ps d b).map (fun x => sgn x * N x)).sum = sgn d * siftFormula T N ps d b := by
  induction ps generalizing d b with
  | nil => simp [moduli, siftFormula]
  | cons p l ih =>
    have h := hp p (.head l)
    have ht := fun q hq => hp q (.tail _ hq)
    have hn' := (List.nodup_cons.mp hn).2
    have h₁ := ih d b hn' ht hd
    have h₂ := ih (d*p) (!b) hn' (tailFacts hn h.1 ht) (mul_ne_zero hd h.1.ne_zero)
    have hsg : sgn (d*p) = -sgn d := by simp [sgn, depth_mul_prime h.1 hd h.2, pow_succ]
    cases b <;> cases hT : T d p <;>
      simp only [moduli,siftFormula,hT,Bool.false_eq_true,↓reduceIte,List.map_append,
        List.sum_append,List.map_nil,List.sum_nil,sub_zero,add_zero,
        Bool.not_false,Bool.not_true] at h₁ h₂ ⊢ <;> simp [h₁,h₂,hsg] <;> ring

/-- Evaluation of any nodup root leaf list, in the shared `Fundamental.eval` format. -/
theorem eval_root {ps : List ℕ} {T : Cutoff} {b : Bool} (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) (hds : (moduli T ps 1 b).Nodup) (N : ℕ → ℝ) :
    eval (moduli T ps 1 b).toFinset N = siftFormula T N ps 1 b := by
  rw [eval, List.sum_toFinset _ hds, signed_leaves]
  · simp [sgn]
  · exact hn
  · exact fun p hm => ⟨hp p hm, (hp p hm).not_dvd_one⟩
  · simp

theorem root_for_hit (P hit : Finset ℕ) (T : Cutoff) (hp : ∀ p ∈ P, p.Prime) :
    let ps := P.sort (· ≥ ·)
    siftFormula T (allHit hit) ps 1 false ≤ misses P hit ∧
    misses P hit ≤ siftFormula T (allHit hit) ps 1 true := by
  classical
  let S (l : List ℕ) (d : ℕ) : ℝ :=
    if d.primeFactors ⊆ hit ∧ ∀ q ∈ l, q ∉ hit then 1 else 0
  have hroot : S (P.sort (· ≥ ·)) 1 = misses P hit := by
    simp [S,misses, Finset.disjoint_left]
  rw [← hroot]
  apply siftFormula_bounds T (S:=S) (fun l d => (∀ p ∈ l, p.Prime) ∧ d ≠ 0)
  · intro d _; simp [S,allHit]
  · intro p l d hd
    have hp' := hd.1 p (.head l)
    simp only [S,Nat.primeFactors_mul hd.2 hp'.ne_zero,hp'.primeFactors, Finset.union_subset_iff,
      Finset.singleton_subset_iff,List.forall_mem_cons]
    by_cases h1 : d.primeFactors ⊆ hit <;> by_cases h2 : p ∈ hit <;>
      by_cases h3 : ∀ q ∈ l, q ∉ hit <;> simp [h1,h2,h3]
  · intro p l d h
    have ht := fun q hq => h.1 q (.tail _ hq)
    exact ⟨⟨ht,h.2⟩,ht,mul_ne_zero h.2 (h.1 p (.head _)).ne_zero⟩
  · intro l d; dsimp [S]; split <;> norm_num
  · exact ⟨fun p hm => hp p ((mem_sort ..).mp hm), one_ne_zero⟩

/-- The budget/level certificate can be chosen separately from the application. -/
theorem bracket_at_level {B eps : ℝ} {J : ℕ} (hB : 3 ≤ B) (hresp : 4/B ≤ eps)
    (hJ : AtLevel B J) {w : ℕ} (hw : 2 ≤ w) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ w) {den : ℕ → ℕ} (hd : Admissible P den) :
    Nonempty (Bracket P den (w^J) eps) := by
  let L := P.sort (· ≥ ·)
  let K := L.map den
  have hn : L.Nodup := sort_nodup ..
  have hp : ∀ p ∈ L, p.Prime := fun p hm => (hP p ((mem_sort ..).mp hm)).1
  have hg : ∀ n ∈ K, 1 < n := gt_on_map (fun p hp => (hd p ((mem_sort ..).mp hp)).1)
  let T := optCut (B * a K) (denAfter den L)
  let S (b : Bool) := (moduli T L 1 b).toFinset
  have hS (b : Bool) := hJ w hw P hP den hd b
  have hscore (b : Bool) (N : ℕ → ℝ) : eval (S b) N = siftFormula T N L 1 b :=
    eval_root hn hp (hS b).1 N
  have hv := (v_bounds_of_gt hg).1
  have hW (b : Bool) : W K b (B*a K) ≤ eps * v K :=
    (W_relative_of_gt hg hB b).trans (mul_le_mul_of_nonneg_right hresp hv.le)
  have he : euler den P = v K := (v_map_sort den P).symm
  have hh (b : Bool) : eval (S b) (model den) =
      v K + (if b then W K b (B*a K) else -W K b (B*a K)) :=
    (hscore b _).trans (model_sift_root den L (B * a K) b hn hp)
  refine ⟨{ lower := S false, upper := S true, support := ?_, pointwise := ?_,
            harmonic := ?_, encloses := ?_ }⟩
  · intro d hd'
    rcases mem_union.mp hd' with h|h
    · exact (hS false).2 d (List.mem_toFinset.mp h)
    · exact (hS true).2 d (List.mem_toFinset.mp h)
  · intro hit
    simpa only [hscore] using root_for_hit P hit T (fun p hp => (hP p hp).1)
  · simp only [he, hh, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith [hW true,hW false]
  · simp only [he, hh, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith [W_nonneg_of_gt hg true (B*a K), W_nonneg_of_gt hg false (B*a K)]

/-- One absolute polynomial exponent for every endpoint, every subset of sieve
primes, and every admissible assignment `p ↦ p` or `p ↦ p-1`. -/
theorem fundamental (eps : ℝ) (heps : 0 < eps) : ∃ J : ℕ, ∀ (w : ℕ), 2 ≤ w →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ w) →
    ∀ den : ℕ → ℕ, Admissible P den → Nonempty (Bracket P den (w^J) eps) := by
  let B := 4/eps + 4
  have h₄ : 0 < 4/eps := by positivity
  have hB : 3 ≤ B := by dsimp [B]; linarith
  have hresp : 4/B ≤ eps := by
    rw [div_le_iff₀ (show 0<B by linarith)]
    dsimp [B]; field_simp; nlinarith
  obtain ⟨J, hJ⟩ := exists_level B (by linarith)
  exact ⟨J, fun _ hw _ hP _ hd => bracket_at_level hB hresp hJ hw hP hd⟩

/-- Actual product-law expectations of the two site polynomials, not scores
from two different choices of weights. -/
theorem Bracket.product_mean {P : Finset ℕ} {den : ℕ → ℕ} {D : ℕ} {eps : ℝ}
    (br : Bracket P den D eps) :
    let lo := mean den P (fun hit => eval br.lower (allHit hit))
    let hi := mean den P (fun hit => eval br.upper (allHit hit))
    (1-eps)*euler den P ≤ lo ∧ lo ≤ euler den P ∧ euler den P ≤ hi ∧ hi ≤ (1+eps)*euler den P := by
  simp only [mean_eval den P br.lower (fun d hd => (br.support d (mem_union_left _ hd)).2.1),
             mean_eval den P br.upper (fun d hd => (br.support d (mem_union_right _ hd)).2.1)]
  exact ⟨br.harmonic.1, br.encloses.1, br.encloses.2, br.harmonic.2⟩

/-- Equivalent site-mask interface: no finiteness assumption on the set of all
hits across the primes; only membership at the sieve coordinates matters. -/
theorem Bracket.pointwise_pred {P : Finset ℕ} {den : ℕ → ℕ} {D : ℕ} {eps : ℝ}
    (br : Bracket P den D eps) (hit : ℕ → Prop) [DecidablePred hit] :
    let N (d : ℕ) : ℝ := if ∀ p ∈ d.primeFactors, hit p then 1 else 0
    let I : ℝ := if ∀ p ∈ P, ¬hit p then 1 else 0
    eval br.lower N ≤ I ∧ I ≤ eval br.upper N := by
  let H := P.filter hit
  have hm : Disjoint P H ↔ ∀ p ∈ P, ¬hit p := by
    rw [disjoint_left]
    exact ⟨fun h p hp hh => h hp (mem_filter.mpr ⟨hp,hh⟩),
      fun h p hp hph => h p hp (mem_filter.mp hph).2⟩
  have hs (d : ℕ) (hd : d ∈ br.lower ∪ br.upper) :
      d.primeFactors ⊆ H ↔ ∀ p ∈ d.primeFactors, hit p :=
    ⟨fun h p hp => (mem_filter.mp (h hp)).2,
      fun h p hp => mem_filter.mpr ⟨(br.support d hd).2.1 hp, h p hp⟩⟩
  have he (s : Finset ℕ) (hsub : s ⊆ br.lower ∪ br.upper) : eval s (allHit H) =
      eval s (fun d => if ∀ p ∈ d.primeFactors, hit p then 1 else 0) := by
    unfold eval; apply sum_congr rfl; intro d hd
    change sgn d * allHit H d = sgn d * (if ∀ p ∈ d.primeFactors, hit p then 1 else 0)
    by_cases h : d.primeFactors ⊆ H
    · rw [allHit, if_pos h, if_pos ((hs d (hsub hd)).mp h)]
    · rw [allHit, if_neg h, if_neg (fun hh => h ((hs d (hsub hd)).mpr hh))]
  simpa only [misses, hm, he _ subset_union_left, he _ subset_union_right] using br.pointwise H

end
end Erdos970.FundamentalUnits
