import Submission.RollSlices11
import Submission.RollCount18

/-! # Orientation and exact far-epoch testing families

For a site in epoch `t+1`, far means at least one summand is below `N t`. Such a
pair has a unique orientation with its small summand first. The truly tiny pairs can
be bounded without testing any small-summand epochs; for the rest we test only
one count for each possible pair of large and small epochs.
-/

open Finset Erdos66.ArchWeights

namespace Erdos66.Roll

variable (M : Model)

lemma Model.activeCount_eq_onCount (on : Key → Bool) (r s : ℕ) (E : Finset (ℕ × ℕ)) :
    M.activeCount on r s E = (M.onCount r s E on : ℝ) := M.activeCount_card ..

/-- Small endpoint in `r`, large endpoint in `s`, not so small as to be tiny. -/
noncomputable def Model.midPairs (n r s : ℕ) := M.pairs n r s fun x _ ↦ M.L s ≤ x

/-- Possible old-epoch tests, independent of the actual target site and the realization. -/
def Model.midEpochs (t s : ℕ) := (range t).filter fun r ↦ M.L s < M.N (r+1)

/-- Ordered far equals twice the small-first restricted count. -/
lemma Model.remote_eq_twice_small (hl : Monotone M.left) (on : Key → Bool) {t n : ℕ} (hn : M.N (t+1) ≤ n) :
    realCount (M.selected on) (remote (M.nearCut t) n) =
    2 * ((M.selectedAt n (fun a _ ↦ a < M.N t) on).card : ℝ) := by
  classical
  let U := M.selectedAt n (fun a _ ↦ a < M.N t) on
  let V := M.selectedAt n (fun _ b ↦ b < M.N t) on
  have hsize := M.four_N_le_N_succ hl t
  have hdis : Disjoint U V := by
    apply disjoint_left.mpr
    intro e hu hv
    obtain ⟨hs,_,_,hx⟩ := M.mem_selectedAt_iff.mp hu
    obtain ⟨_,_,_,hy⟩ := M.mem_selectedAt_iff.mp hv
    omega
  have hswap : V.card = U.card := by
    apply card_bij' (fun e _ ↦ e.swap) (fun e _ ↦ e.swap)
    all_goals intro e he
    all_goals try rfl
    all_goals
      simp only [U,V,M.mem_selectedAt_iff,Prod.fst_swap,Prod.snd_swap] at he ⊢
      exact ⟨(Nat.add_comm ..).trans he.1,he.2.2.1,he.2.1,he.2.2.2⟩
  have hcard : realCount (M.selected on) (remote (M.nearCut t) n) = ((U ∪ V).card:ℝ) := by
    unfold realCount; rw [sum_boole]; norm_cast
    congr 1; ext e
    have hpos := M.N_pos t
    simp only [ArchWeights.remote,mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,U,V,mem_union,M.mem_selectedAt_iff]
    have hr (x : ℕ) : x ≤ M.nearCut t ↔ x < M.N t := by unfold Model.nearCut; omega
    simp only [hr]; tauto
  rw [hcard, card_union_of_disjoint hdis, hswap]
  change ((U.card+U.card:ℕ):ℝ) = 2 * U.card; push_cast; ring

/-- No dyadic subdivisions inside the probability tests: summing over whole old
epochs and just two new epochs counts every nontiny small-first pair exactly. -/
lemma Model.mid_count (hl : Monotone M.left) (on : Key → Bool) {t n : ℕ}
    (hn : M.N (t+1) ≤ n) (hn' : n < M.N (t+2)) :
    (M.selectedAt n (fun a b ↦ a < M.N t ∧ M.L (M.epoch b) ≤ a) on).card =
      ∑ u : Bool, ∑ r ∈ M.midEpochs t (adj t u),
        M.onCount r (adj t u) (M.midPairs n r (adj t u)) on := by
  classical
  let keep := fun a b ↦ a < M.N t ∧ M.L (M.epoch b) ≤ a
  let T : Finset ℕ := {t, t+1}
  have hmid (r s : ℕ) (hr : r < t) : M.pairs n r s keep = M.midPairs n r s := by
    ext e
    unfold Model.midPairs
    simp only [M.mem_pairs_iff]
    have hN := M.N_mono hl (show r+1 ≤ t by omega)
    dsimp [keep]
    constructor
    · rintro ⟨hs,ha1,ha2,hb1,hb2,hra,hrb,_,hL⟩
      exact ⟨hs,ha1,ha2,hb1,hb2,hra,hrb,M.epoch_eq_of_mem hl hb1 hb2 ▸ hL⟩
    · rintro ⟨hs,ha1,ha2,hb1,hb2,hra,hrb,hL⟩
      exact ⟨hs,ha1,ha2,hb1,hb2,hra,hrb,ha2.trans_le hN,(M.epoch_eq_of_mem hl hb1 hb2).symm ▸ hL⟩
  have hold (s : ℕ) : ∑ r ∈ range t, M.onCount r s (M.pairs n r s keep) on =
      ∑ r ∈ M.midEpochs t s, M.onCount r s (M.midPairs n r s) on := by
    rw [Model.midEpochs,sum_filter]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [hmid r s (mem_range.mp hr)]
    split_ifs with hh
    · rfl
    · have hzero : M.midPairs n r s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨_,_,ha,_,_,_,_,hL⟩ := M.mem_pairs_iff.mp he
        omega
      simp [hzero,Model.onCount]
  have h := M.card_selectedAt_eq_sum_onCount hl n keep on (range t) T
  have hT : ∀ e ∈ M.selectedAt n keep on, M.epoch e.1 ∈ range t := by
    intro e he
    obtain ⟨_,ha,_,hst,-⟩ := M.mem_selectedAt_iff.mp he
    exact mem_range.mpr ((M.N_strictMono hl).lt_iff_lt.mp ((M.N_epoch_le ((M.mem_selected_iff _ _).mp ha).1).trans_lt hst))
  have hS : ∀ e ∈ M.selectedAt n keep on, M.epoch e.2 ∈ T := by
    intro e he
    obtain ⟨hs,_,_,hst,-⟩ := M.mem_selectedAt_iff.mp he
    have hsep := M.four_N_le_N_succ hl t
    have hj : M.N t ≤ e.2 := by have : e.1 < M.N t := hst; omega
    have hh := M.epoch_center_choice hl (t:=t+1) hn' hj (by omega : e.2 ≤ n)
    simpa [T] using hh
  specialize h hT hS
  rw [sum_comm] at h
  simp_rw [hold] at h
  simpa [T, adj, Fintype.sum_bool, add_comm] using h

/-- Only a single small-first tiny count and two short epoch sums remain in the
actual remote part. The tiny term here is taken over *all* small-first tiny pairs,
not just those with first summand below `N t`. -/
lemma Model.far_sum_le (hl : Monotone M.left) (on : Key → Bool) {t n : ℕ}
    (hn : M.N (t+1) ≤ n) (hn' : n < M.N (t+2)) :
    realCount (M.selected on) (remote (M.nearCut t) n) ≤
      2 * (((M.selectedAt n (fun a b ↦ a < M.L (M.epoch b)) on).card:ℝ) +
      ∑ u : Bool, ∑ r ∈ M.midEpochs t (adj t u), M.activeCount on r (adj t u) (M.midPairs n r (adj t u))) := by
  classical
  let U := M.selectedAt n (fun a _ ↦ a < M.N t) on
  let V := M.selectedAt n (fun a b ↦ a < M.L (M.epoch b)) on
  let W := M.selectedAt n (fun a b ↦ a < M.N t ∧ M.L (M.epoch b) ≤ a) on
  have hsub : U ⊆ V ∪ W := by
    intro e he
    obtain ⟨hs,ha,hb,hp⟩ := M.mem_selectedAt_iff.mp he
    by_cases h : e.1 < M.L (M.epoch e.2)
    · apply mem_union_left; change e ∈ M.selectedAt ..
      exact M.mem_selectedAt_iff.mpr ⟨hs,ha,hb,h⟩
    · apply mem_union_right; change e ∈ M.selectedAt ..
      exact M.mem_selectedAt_iff.mpr ⟨hs,ha,hb,hp,le_of_not_gt h⟩
  have hcard : U.card ≤ V.card + W.card := (card_le_card hsub).trans (card_union_le V W)
  have hw : W.card = _ := M.mid_count hl on hn hn'
  rw [hw] at hcard
  rw [M.remote_eq_twice_small hl on hn]
  gcongr
  simp only [M.activeCount_eq_onCount]
  exact_mod_cast hcard

/-- Uniform mid-epoch cardinality and per-graph thresholds imply the total raw
far bound, for the same fixed mask as the near comparisons. This is the input to
`Model.finiteTarget`. -/
theorem Model.far_test_bound (hl : Monotone M.left) (on : Key → Bool) {n t J : ℕ} {T X : ℝ}
    (hn : M.N (t+1) ≤ n) (hn' : n < M.N (t+2)) (hX : 0 ≤ X)
    (hJ : ∀ u, (M.midEpochs t (adj t u)).card ≤ J)
    (htiny : ((M.selectedAt n (fun a b ↦ a < M.L (M.epoch b)) on).card:ℝ) ≤ T)
    (hmid : ∀ u, ∀ r ∈ M.midEpochs t (adj t u), M.activeCount on r (adj t u) (M.midPairs n r (adj t u)) ≤ X) :
    realCount (M.selected on) (remote (M.nearCut t) n) ≤ 2*T + 4*(J:ℝ)*X := by
  have h := M.far_sum_le hl on hn hn'
  have hb (u : Bool) : ∑ r ∈ M.midEpochs t (adj t u), M.activeCount on r (adj t u) (M.midPairs n r (adj t u)) ≤ (J:ℝ)*X := by
    calc _ ≤ ∑ _r ∈ M.midEpochs t (adj t u), X := sum_le_sum (hmid _)
         _ = ((M.midEpochs t (adj t u)).card:ℝ)*X := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ u) hX
  simp only [Fintype.sum_bool] at h
  linarith only [h,htiny,hb false,hb true]

/-- All near graph and distant-epoch tests outside their finite list of exceptions
imply the normalized approximation for this actual target and this actual table. -/
theorem Model.finiteTarget_tests (hl : Monotone M.left) {p on t n ρ ε τ σ} {J : ℕ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hn : M.N (t+1) ≤ n) (hn' : n < M.N (t+2))
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hh : ∀ uv, M.NearControl on p t n uv ρ (ε*Real.log n) (ε*Real.log n) (ε*Real.log n) (ε*Real.log n))
    (hJ : ∀ u, (M.midEpochs t (adj t u)).card ≤ J)
    (htiny : ((M.selectedAt n (fun a b ↦ a < M.L (M.epoch b)) on).card:ℝ) ≤ τ*Real.log n)
    (hmid : ∀ u, ∀ r ∈ M.midEpochs t (adj t u), M.activeCount on r (adj t u) (M.midPairs n r (adj t u)) ≤ (σ/(J+1))*Real.log n) :
    |(AdditiveCombinatorics.sumRep (M.selected on) n : ℝ) - Real.log n| ≤
      (2*ρ+16*ε+(2*τ+4*σ)+8*Real.sqrt (2*(M.N t:ℝ)/(M.N (t+1):ℝ))+6/Real.log (M.N (t+1))) * Real.log n := by
  have hnpos := (M.N_pos _).trans_le hn
  have hl0 := Real.log_nonneg (by exact_mod_cast hnpos : (1:ℝ) ≤ n)
  have hj : 0 < (J:ℝ)+1 := by positivity
  have hcoef : (J:ℝ) * (σ/((J:ℝ)+1)) ≤ σ := by rw [← mul_div_assoc, div_le_iff₀ hj]; linarith
  apply M.finiteTarget hl hp0 hp1 hn hn' hρ hh
  have h := M.far_test_bound hl on hn hn' (by positivity) hJ htiny hmid
  linarith only [h,mul_le_mul_of_nonneg_right hcoef hl0]

end Erdos66.Roll
