import Submission.FinalPools
import Submission.SignatureCover
import Submission.DesignEntropy

/-! # Same-block representatives of the actual good and bad tables

The block is the stage of `n / 2`, not of `n`. For a near pair, the maximum
endpoint stage is either the block or its successor. Thus six ordered stage
pairs suffice, even though the occupied pairs can vary with the target.
-/

noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- The same block map used in the half-target estimates. -/
abbrev halfBlock (n : ℕ) : ℕ := W.S.occ 32 (n / 2)

theorem tendsto_halfBlock : Tendsto W.halfBlock atTop atTop :=
  (W.S.tendsto_occ 32).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))

lemma eventually_L_halfBlock_le_log : ∀ᶠ n : ℕ in atTop, W.S.L (W.halfBlock n) ≤ Real.log n := by
  filter_upwards [eventually_ge_atTop (2 * W.S.B 32)] with n hn
  have h := (W.S.occ_spec (lag := 32) (n := n/2) (by omega)).1
  exact Real.log_le_log (Nat.cast_pos.mpr (W.S.B_pos _)) (Nat.cast_le.mpr
    ((W.S.B_strict.monotone (Nat.le_add_right _ 32)).trans (h.trans (Nat.div_le_self ..))))

/-- The common coordinate set. Coincident startup labels are counted only once. -/
def halfBlockPairs (j : ℕ) : Finset (ℕ × ℕ) :=
  {(j-1,j), (j,j-1), (j,j), (j,j+1), (j+1,j), (j+1,j+1)}

lemma mem_halfBlockPairs {j s t : ℕ} : (s,t) ∈ halfBlockPairs j ↔
    Pools.Adj s t ∧ j ≤ max s t ∧ max s t ≤ j+1 := by
  simp only [halfBlockPairs, mem_insert, mem_singleton, Prod.mk.injEq, Pools.Adj]
  omega

lemma card_halfBlockPairs (j : ℕ) : (halfBlockPairs j).card ≤ 6 := card_le_six

lemma lt_halfBlock_top (n : ℕ) : n < 2 * W.S.B (W.halfBlock n + 33) := by
  have h := (W.S.occ_eq_iff'.mp (rfl : W.S.occ 32 (n/2) = W.halfBlock n)).2
  change n/2 < W.S.B (W.halfBlock n + 33) at h
  omega

/-- A strict step between divisible positive prefixes at least doubles their
size. In particular this upper bound also holds below the first shell. -/
lemma occ_le_halfBlock_succ (n : ℕ) : W.S.occ 32 n ≤ W.halfBlock n + 1 := by
  let j := W.halfBlock n
  have hstep : 2 * W.S.B (j+33) ≤ W.S.B (j+34) := by
    by_contra! h
    exact (W.S.B_strict (show j+33 < j+34 by omega)).ne
      (Nat.eq_of_dvd_of_lt_two_mul (W.S.B_pos _).ne' (W.S.B_dvd_B (by omega)) h).symm
  have hn := (W.lt_halfBlock_top n).trans_le hstep
  rcases (W.S.occ_eq_iff'.mp (rfl : W.S.occ 32 n = _)).1 with h0 | hl
  · omega
  · change W.S.occ 32 n ≤ j+1
    by_contra! h
    exact hn.not_ge ((W.S.B_strict.monotone (show j+34 ≤ W.S.occ 32 n+32 by omega)).trans hl)

/-- One and the same six-coordinate list covers the actual near pools at
*all* targets of this block, without equating their lists of occupied pairs. -/
theorem halfBlock_covers (n : ℕ) : Pools.Covers W.lay n (halfBlockPairs (W.halfBlock n)) := by
  intro z hz
  obtain ⟨hsum, hadj, _, _⟩ := Pools.mem_near.mp hz
  refine mem_halfBlockPairs.mpr ⟨hadj, ?_, ?_⟩
  · have hm : n/2 ≤ max z.1 z.2 := by omega
    exact ((W.S.occ_mono 32) hm).trans_eq (W.S.occ_mono 32).map_max
  · exact (max_le (W.S.occ_mono 32 (show z.1 ≤ n by omega))
      (W.S.occ_mono 32 (show z.2 ≤ n by omega))).trans (W.occ_le_halfBlock_succ n)

lemma representative_stageStable (s : ℕ) : W.lay.StageStable s :=
  fun _ _ _ _ e => (W.aligned.stage_stable e).mp

/-- The calendar makes consecutive bottoms move at most one digit; its tiered
reserve pays for the entire larger tag prefix at the smaller physical bottom. -/
lemma representative_near_of_adj {s t : ℕ} (ha : Pools.Adj s t) : W.lay.Near s t := by
  have low {i j : ℕ} (h : i ≤ j+1) : W.lay.lo i ≤ W.lay.lo j+1 :=
    Nat.succ_le_succ ((W.S.W.bottom_mono h).trans (W.S.W.bottom_step j).2)
  refine ⟨W.aligned.lo_le_hi _, W.aligned.lo_le_hi _, low ha.1, low ha.2,
    Nat.succ_le_succ ha.1, Nat.succ_le_succ ha.2, ?_⟩
  have topMono : Monotone W.lay.hi := fun _ _ h => Nat.succ_le_succ h
  have botMono : Monotone W.lay.lo := fun _ _ h => Nat.succ_le_succ (W.S.W.bottom_mono h)
  rw [← topMono.map_max, ← botMono.map_min, W.aligned.labels, W.aligned.bottom]
  exact W.S.tiered_U_dvd_near (by obtain ⟨_, _⟩ := ha; omega)

variable (hE : ∀ t, t+1 ≤ E t) (hch : ∀ t K h R : ℕ, (K:ℝ) ≤ charge t K h R 0)
include hE hch

open Classical in
/-- Normalize the entropy at `j` even for pairs with maximum `j+1`. -/
theorem halfBlock_signature_subexp : Seam.UniformSignatureSubexp
    (fun j => range (2 * W.S.B (j+33))) halfBlockPairs
    (fun _ (q : ℕ × ℕ) => W.lay.signature q.1 q.2) W.S.L := by
  intro η hη
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (W.signature_subexp hE hch 34 2 (η/2) (half_pos hη))
  filter_upwards [eventually_ge_atTop J, W.S.W.divergent.eventually_ge_atTop (32*1)] with j hj hk
  intro q hq
  obtain ⟨ha, hlow, hhigh⟩ := mem_halfBlockPairs.mp hq
  let m := max q.1 q.2
  have hN : 2 * W.S.B (j+33) ≤ 2 * W.S.B (m+34) :=
    Nat.mul_le_mul_left 2 (W.S.B_strict.monotone (by dsimp only [m]; omega))
  have h := hJ m (hj.trans hlow) q.1 q.2 _ (by obtain ⟨_, _⟩ := ha; dsimp only [m]; omega)
    (le_max_left ..) (by obtain ⟨_, _⟩ := ha; dsimp only [m]; omega) (le_max_right ..) hN
    (W.representative_near_of_adj ha)
  have hL : W.S.L m ≤ 2 * W.S.L j :=
    (W.S.L_strict.monotone hhigh).trans (W.S.lag_le_two j 1 (by decide) hk)
  apply h.trans (Real.exp_le_exp.mpr ?_)
  calc η/2 * W.S.L m ≤ η/2 * (2 * W.S.L j) := mul_le_mul_of_nonneg_left hL (half_pos hη).le
       _ = _ := by ring

open Classical in
/-- Representatives are actual target integers, in the indicated fiber, with
both multiset tables preserved by the *same* representative. This stronger
form covers startup targets too; entropy is, as usual, an eventual bound. -/
theorem exists_finalRepresentatives_all : ∃ H : ℕ → Finset ℕ,
    (∀ k n', n' ∈ H k → W.halfBlock n' = k) ∧ Seam.Subexp H W.S.L ∧
    ∀ n, ∃ n' ∈ H (W.halfBlock n), W.halfBlock n' = W.halfBlock n ∧
      Seam.table W.lay.key (Pools.good W.lay n) = Seam.table W.lay.key (Pools.good W.lay n') ∧
      Seam.table W.lay.key (Pools.bad W.lay n) = Seam.table W.lay.key (Pools.bad W.lay n') := by
  classical
  obtain ⟨H, hsub, _, hH, hc⟩ := Seam.exists_block_signature_cover W.halfBlock
    (fun j => range (2 * W.S.B (j+33))) halfBlockPairs (fun _ (q : ℕ × ℕ) => W.lay.signature q.1 q.2)
    W.S.L 6 (fun n => mem_range.mpr (W.lt_halfBlock_top n)) (.of_forall fun j => (W.S.L_pos j).le)
    card_halfBlockPairs (W.halfBlock_signature_subexp hE hch)
  refine ⟨H, fun k n' hn' => (mem_filter.mp (hsub k hn')).2, hH, ?_⟩
  intro n
  obtain ⟨n', hn', he, hsig⟩ := hc n
  refine ⟨n', hn', he, Pools.tables_eq_of_signature (W.halfBlock_covers n) ?_
    (fun _ _ ha => W.representative_near_of_adj ha)
    (fun q _ _ => ⟨W.representative_stageStable q.1, W.representative_stageStable q.2⟩)
    (fun q hq _ => hsig q hq)⟩
  simpa only [he] using W.halfBlock_covers n'

open Classical in
/-- Eventual formulation for `Seam.NearControl`, retaining the same-block
certificate on every sampled target. -/
theorem exists_finalRepresentatives : ∃ H : ℕ → Finset ℕ,
    (∀ k n', n' ∈ H k → W.halfBlock n' = k) ∧ Seam.Subexp H W.S.L ∧
    ∀ᶠ n : ℕ in atTop, ∃ n' ∈ H (W.halfBlock n), W.halfBlock n' = W.halfBlock n ∧
      Seam.table W.lay.key (Pools.good W.lay n) = Seam.table W.lay.key (Pools.good W.lay n') ∧
      Seam.table W.lay.key (Pools.bad W.lay n) = Seam.table W.lay.key (Pools.bad W.lay n') := by
  obtain ⟨H, hf, hH, hc⟩ := W.exists_finalRepresentatives_all hE hch
  exact ⟨H, hf, hH, .of_forall hc⟩

end Erdos66.Assembly.Design
