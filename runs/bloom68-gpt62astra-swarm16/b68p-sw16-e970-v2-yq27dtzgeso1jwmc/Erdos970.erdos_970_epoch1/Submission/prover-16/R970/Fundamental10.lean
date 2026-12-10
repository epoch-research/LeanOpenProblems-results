import Submission.R970.FundamentalLevel

/-!
# Two finite sieve polynomials supported below a fixed power of the sieve range

Both signs come from the optimally trimmed Euler–Rosser descent. The
upper-state bound follows by prefixing a dummy `2` *in the loss kernel only*.
The pointwise bounds and their Euler means concern the same polynomials. Thus
level-restricted discrepancies suffice on arbitrary nonnegative weighted sites.
-/

namespace Erdos970.Fundamental
open EulerLoss EulerBridge Rosser Finset
noncomputable section

private theorem W_hi {L : List ℕ} (hn : L.Nodup) (hp : ∀ p ∈ L, p.Prime) {S : ℝ}
    (hS : 3 * a L ≤ S) : W L true S ≤ 4 / (S + a L) := by
  have h := @W_le_two_div (2 :: L) (List.forall_mem_cons.mpr ⟨by norm_num,
    fun p hm => (hp p hm).one_lt⟩) (S + a L)
  have h2 : a (2 :: L) = 2 * a L := by
    norm_num [a, v, div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hu := h (by rw [h2]; linarith)
  rw [W,add_sub_cancel_right] at hu
  have hw := raw_nonneg (optCut (S+a L) (after L)) L 1 false hp
  rw [optCut_raw L _ hn hp] at hw
  norm_num at hu
  rw [show 4 / (S + a L) = 2 * (2 / (S + a L)) by ring]
  linarith

/-- Raw losses relative to the Euler density. -/
theorem W_relative {L : List ℕ} (hn : L.Nodup) (hp : ∀ p ∈ L, p.Prime) {B : ℝ}
    (hB : 3 ≤ B) (b : Bool) : W L b (B*a L) ≤ (4/B)*v L := by
  have hV := (v_bounds L hp).1
  have hA : 0 < a L := one_div_pos.mpr hV
  have hB' : 0 < B := by linarith
  have he : 4 / (B * a L) = (4/B)*v L := by unfold a; field_simp
  apply le_trans _ he.le
  cases b with
  | false =>
    have h2 : 2*a L ≤ B*a L := mul_le_mul_of_nonneg_right (by linarith) hA.le
    exact (W_le_two_div (fun p hm => (hp p hm).one_lt) h2).trans
      (div_le_div_of_nonneg_right (by norm_num) (mul_pos hB' hA).le)
  | true =>
    exact (W_hi hn hp (mul_le_mul_of_nonneg_right hB hA.le)).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hB' hA) (by linarith))

/-- The nonzero coefficient on a squarefree product is its Möbius sign. -/
def sgn (h : ℕ) : ℝ := (-1) ^ h.primeFactors.card

@[simp] theorem abs_sgn (h : ℕ) : |sgn h| = 1 := by simp [sgn, abs_pow]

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

private theorem harmonic_sift (T : Cutoff) (ps : List ℕ) (d : ℕ) (b : Bool) :
    siftFormula T recip ps d b = recip d * main T recip ps d b := by
  induction ps generalizing d b with
  | nil => simp [siftFormula,main]
  | cons p ps ih =>
    cases b <;> cases hT : T d p <;>
      simp [siftFormula, main, hT, ih, recip, div_eq_mul_inv, mul_inv_rev, mul_sub, mul_assoc,
        mul_left_comm]

/-- `S` is the actual set of nonzero coefficients; `eval S N` is the score
from physical forced counts `N d`. -/
def eval (S : Finset ℕ) (N : ℕ → ℝ) : ℝ := ∑ d ∈ S, sgn d * N d

def euler (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1/(p:ℝ))

private theorem v_sort (P : Finset ℕ) : v (P.sort (· ≥ ·)) = euler P := by
  have h (ps : List ℕ) : v ps = (ps.map fun p : ℕ => 1 - 1/(p:ℝ)).prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [v,ih]
  rw [h,← List.prod_toFinset (fun p : ℕ => 1-1/(p:ℝ)) (sort_nodup ..), sort_toFinset, euler]

private lemma eval_root {ps : List ℕ} {T : Cutoff} {b : Bool} (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) (hds : (moduli T ps 1 b).Nodup) (N : ℕ → ℝ) :
    eval (moduli T ps 1 b).toFinset N = siftFormula T N ps 1 b := by
  rw [eval, List.sum_toFinset _ hds, signed_leaves]
  · simp [sgn]
  · exact hn
  · exact fun p hm => ⟨hp p hm, (hp p hm).not_dvd_one⟩
  · simp

def misses (P hit : Finset ℕ) : ℝ := if Disjoint P hit then 1 else 0

def allHit (hit : Finset ℕ) (d : ℕ) : ℝ := if d.primeFactors ⊆ hit then 1 else 0

/-- Two supported polynomials with actual coefficients of absolute value one,
evaluated either on one real site or on the Euler model. -/
structure Bracket (P : Finset ℕ) (D : ℕ) (eps : ℝ) where
  lower : Finset ℕ
  upper : Finset ℕ
  support : ∀ d ∈ lower ∪ upper, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ D
  pointwise : ∀ hit : Finset ℕ,
    eval lower (allHit hit) ≤ misses P hit ∧ misses P hit ≤ eval upper (allHit hit)
  harmonic : (1-eps) * euler P ≤ eval lower recip ∧ eval upper recip ≤ (1+eps)*euler P

private theorem root_for_hit (P hit : Finset ℕ) (T : Cutoff) (hp : ∀ p ∈ P, p.Prime) :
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

/-- The relative tolerance controls one polynomial level independent of `w`,
the sieve primes, and the actual phase assignment. -/
theorem fundamental (eps : ℝ) (heps : 0 < eps) : ∃ J : ℕ, ∀ (w : ℕ), 2 ≤ w →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ w) → Nonempty (Bracket P (w^J) eps) := by
  let B := 4/eps + 4
  have h4 : 0 < 4/eps := by positivity
  have hB : 3 ≤ B := by dsimp [B]; linarith
  have hresp : 4/B ≤ eps := by
    rw [div_le_iff₀ (show 0<B by linarith)]
    dsimp [B]; field_simp; nlinarith
  obtain ⟨J,hJ⟩ := FundamentalLevel.exists_level B (by linarith)
  refine ⟨J, ?_⟩
  intro w hw P hP
  let ps := P.sort (· ≥ ·)
  have hn : ps.Nodup := sort_nodup ..
  have hp : ∀ p ∈ ps, p.Prime := fun p hm => (hP p ((mem_sort ..).mp hm)).1
  let T := optCut (B*a ps) (after ps)
  let S (b : Bool) := (moduli T ps 1 b).toFinset
  have hS (b : Bool) := hJ w hw P hP b
  have hscore (b : Bool) (N : ℕ → ℝ) : eval (S b) N = siftFormula T N ps 1 b :=
    eval_root hn hp (hS b).1 N
  have hv := (v_bounds ps hp).1
  have hW (b : Bool) : W ps b (B*a ps) ≤ eps * v ps :=
    (W_relative hn hp hB b).trans (mul_le_mul_of_nonneg_right hresp hv.le)
  have hh (b : Bool) : eval (S b) recip =
      v ps + (if b then W ps b (B*a ps) else -W ps b (B*a ps)) := by
    have hlt (p : ℕ) (hm : p ∈ ps) : recip p < 1 := by linarith [one_sub_recip_pos p (hp p hm)]
    rw [hscore, harmonic_sift, main_eq_mass_loss T ps 1 b hlt, mass_eq,
      ← optCut_raw_root ps (B*a ps) b hn hp]
    cases b <;> simp [recip,raw,T] <;> ring
  refine ⟨{ lower := S false, upper := S true, support := ?_, pointwise := ?_, harmonic := ?_ }⟩
  · intro d hd
    rcases mem_union.mp hd with h|h
    · exact (hS false).2 d (List.mem_toFinset.mp h)
    · exact (hS true).2 d (List.mem_toFinset.mp h)
  · intro hit
    simpa only [hscore] using root_for_hit P hit T (fun p hp => (hP p hp).1)
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    rw [← v_sort P]
    change (1-eps)*v ps ≤ _ ∧ _ ≤ (1+eps)*v ps
    constructor <;> linarith [hW true,hW false]

end
end Erdos970.Fundamental
