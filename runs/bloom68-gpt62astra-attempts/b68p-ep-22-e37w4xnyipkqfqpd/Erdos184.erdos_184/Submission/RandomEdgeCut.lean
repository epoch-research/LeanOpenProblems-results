import Submission.RandomEdgeCount
import Submission.RandomUnion

/-! # Uniformly colored edge slices preserve Cut

Each test of order `k` chooses one `k`-set and a second set of size at most `k`.
We cover the latter family by the powersets of the `k`-sets: at most `2^k n^k`
choices. The label coloring is on all of `Sym2 V`, not resampled on each subgraph. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
open ElementaryBucketSampling (countTo)
variable {V : Type*} [DecidableEq V]

/-- A finite cover for the second sets in size-`k` cut tests. -/
def smallSets (S : Finset V) (k : ℕ) : Finset (Finset V) := (S.powersetCard k).biUnion powerset

theorem mem_smallSets {S W : Finset V} {k : ℕ} (h : W ⊆ S) (hw : W.card ≤ k) (hk : k ≤ S.card) :
    W ∈ smallSets S k := by
  obtain ⟨T,hWT,hTS,hTk⟩ := exists_subsuperset_card_eq h hw hk
  exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨hTS,hTk⟩,mem_powerset.mpr hWT⟩

theorem card_smallSets_le (S : Finset V) (k : ℕ) {n : ℕ} (hn : S.card ≤ n) :
    (smallSets S k).card ≤ (2*n)^k := by
  calc _ ≤ ∑ T ∈ S.powersetCard k, T.powerset.card := card_biUnion_le
       _ = ∑ _T ∈ S.powersetCard k, 2^k := by
            apply sum_congr rfl; intro T hT; rw [card_powerset,(mem_powersetCard.mp hT).2]
       _ = (S.card.choose k)*2^k := by simp [card_powersetCard]
       _ ≤ n^k * 2^k := Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn k))
       _ = _ := by rw [mul_pow,Nat.mul_comm]

variable [Fintype V] {m : ℕ} [NeZero m]

/-- Failure for an entire edge slice, with the raw geometric sum (so the failure exponent
can be chosen by the caller). The factor in order `k` is `(2n)^(2k) exp(-p t k / 16)`. -/
theorem prob_not_edgeCut_sum (E : Edges V) (S : Finset V) (c : Finset (Fin m)) {α t : ℝ}
    {n : ℕ} (hn : S.card ≤ n) (hα : α ≤ 1) (hG : Cut E S α t) :
    prob (fun ω => ¬ Cut (sample E c ω) S α (density c*t/2)) ≤
      ∑ j ∈ range S.card, ((2*(n:ℝ))^2*Real.exp (-(density c*t)/16))^(j+1) := by
  let q := Real.exp (-(density c*t)/16)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  let valid (X W : Finset V) := W ⊆ S ∧ X.card ≤ S.card / 2 ∧ sz W < α*sz X
  let F (X W : Finset V) (ω : Sym2 V → Fin m) := valid X W ∧
    countTo (nb (sample E c ω) S) X (S \ (X ∪ W)) ≤ (density c*t/2)*sz X
  let B (X : Finset V) (ω : Sym2 V → Fin m) := ∃ W ∈ smallSets S X.card, F X W ω
  have hX (X : Finset V) (hXS : X ⊆ S) (hne : X.Nonempty) :
      prob (B X) ≤ 1 * ((2*(n:ℝ))*q)^X.card := by
    have hW (W : Finset V) : prob (F X W) ≤ q^X.card := by
      by_cases hv : valid X W
      · have hcross := hG X hXS W hv.1 hne hv.2.1 hv.2.2
        exact (prob_mono (fun _ h => h.2)).trans (prob_edge_test E c hcross.le)
      · calc prob (F X W) ≤ prob (fun _ : Sym2 V → Fin m => False) := prob_mono fun _ h => hv h.1
             _ ≤ _ := by rw [prob_false]; positivity
    calc prob (B X) ≤ _ := prob_exists_le_sum _ _
         _ ≤ ∑ _W ∈ smallSets S X.card, q^X.card := sum_le_sum fun W _ => hW W
         _ = ((smallSets S X.card).card : ℝ)*q^X.card := by simp
         _ ≤ (2*(n:ℝ))^X.card * q^X.card :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_smallSets_le S X.card hn) (by positivity)
         _ = _ := by rw [one_mul,← mul_pow]
  have hsum := prob_by_size S B hn zero_le_one (by positivity) hX
  rw [one_mul] at hsum
  calc _ ≤ prob (fun ω => ∃ X ⊆ S, X.Nonempty ∧ B X ω) := by
            apply prob_mono; intro ω hbad
            by_contra hnone; apply hbad; intro X hXS W hWS hne hhalf hsmall
            by_contra! hfail
            have hx0 : 0 ≤ sz X := Nat.cast_nonneg _
            have hle : sz W ≤ sz X := hsmall.le.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hα hx0))
            exact hnone ⟨X,hXS,hne,W,mem_smallSets hWS (Nat.cast_le.mp hle) (card_le_card hXS),
              ⟨hWS,hhalf,hsmall⟩,hfail⟩
       _ ≤ _ := hsum
       _ ≤ _ := by
            apply sum_le_sum; intro j _; apply pow_le_pow_left₀ (by positivity)
            change (n:ℝ)*((2*n)*q) ≤ (2*n)^2*q
            nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) hq]

/-- With `p*t ≥ 672 log(2n)`, edge slicing has polynomially small failure probability.
For a singleton color `p=1/m`, hence the retained tolerance is `t/(2m)`. -/
theorem prob_not_edgeCut_le (E : Edges V) (S : Finset V) (c : Finset (Fin m)) {α t : ℝ}
    {n : ℕ} (hn : 2 ≤ n) (hSn : S.card ≤ n) (hα : α ≤ 1)
    (hpt : 672*logOrder n ≤ density c*t) (hG : Cut E S α t) :
    prob (fun ω => ¬ Cut (sample E c ω) S α (density c*t/2)) ≤ failBound n := by
  let q := (2*(n:ℝ))^2*Real.exp (-(density c*t)/16)
  have hpos : 0 < 2*(n:ℝ) := by
    have : 0 < n := by omega
    positivity
  have hpow : (2*(n:ℝ))^2 = Real.exp (2*logOrder n) := by
    simpa [logOrder,Real.exp_log hpos] using (Real.exp_nat_mul (logOrder n) 2).symm
  have hq : q ≤ (n:ℝ)*Real.exp (-40*logOrder n) := calc
    _ = Real.exp (2*logOrder n - (density c*t)/16) := by
          dsimp [q]; rw [hpow,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-40*logOrder n) := Real.exp_le_exp.mpr (by linarith only [hpt])
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨hhalf,hfit⟩ := log_budget hn
  apply (prob_not_edgeCut_sum E S c hSn hα hG).trans
  apply (sum_geom_succ_le (by dsimp [q]; positivity) (hq.trans hhalf) S.card).trans
  linarith only [hq,hfit,show 0 ≤ (n:ℝ)*Real.exp (-40*logOrder n) by positivity,Real.exp_pos (-25*logOrder n)]

end
end EG.Random
