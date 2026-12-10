import Submission.RollNorm10
import Submission.RollGrid9
import Submission.Control

/-! # Uniform transfer from the raw product-grid to the near-target clock -/

namespace Erdos66.Roll.Norm10
open Finset Filter
open scoped Topology

/-- First and last occupied slots of the common master grid of two wall charts. -/
def bot (M : Model) (r s : ℕ) : ℕ := min (M.left r) (M.left s)
def len (M : Model) (r s : ℕ) : ℕ := max r s - bot M r s

lemma bot_add_len (M : Model) (r s : ℕ) : bot M r s + len M r s = max r s :=
  Nat.add_sub_of_le ((min_le_left ..).trans ((M.left_le r).trans (le_max_left ..)))

/-- Relative grid discrepancy estimated by averaging the signed field charts. -/
def GridClose (M : Model) (r s : ℕ) : Prop := ∀ z,
    |M.gridDensity (bot M r s) (len M r s) r s (fun _ _ => True) z - 1| ≤
      ((max (M.k r) (M.k s):ℕ):ℝ)^(-(1/8):ℝ)

/-- Nested stage demand. The target precision can be arbitrarily small at each
fixed width, since at that width the label round tends to infinity. -/
def stageGood (ε : ℕ → ℝ) (d j : ℕ) (_ : ℝ) : Prop :=
    (((2:ℝ)^(j-1))^(-(1/8):ℝ) ≤ min 1 (ε d / 2)) ∧
    (((d:ℝ)+2)/(2:ℝ)^(j-1) ≤ min (1/2) (ε d / 24))

lemma stageGood_admissible (ε : ℕ → ℝ) (hε : ∀ᶠ d : ℕ in atTop, 0 < ε d) : Test.admissible (stageGood ε) := by
  filter_upwards [hε] with d hd
  have ht : Tendsto (fun j : ℕ => (2:ℝ)^(j-1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp (tendsto_sub_atTop_nat 1)
  have h1 : Tendsto (fun j : ℕ => ((2:ℝ)^(j-1))^(-(1/8):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp ht
  have h2 : Tendsto (fun j : ℕ => ((d:ℝ)+2)/(2:ℝ)^(j-1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  filter_upwards [h1.eventually_le_const (show 0 < min 1 (ε d/2) by positivity),
    h2.eventually_le_const (show 0 < min (1/2) (ε d/24) by positivity)] with j hj hj'
  exact Eventually.of_forall fun _ => ⟨hj,hj'⟩

variable (M : Model) (G : Grid9) (hl : M.left = G.left) (hb : M.b = G.buffer) (hk : M.k = G.k)

include hl hb hk in
/-- Lower prefixes absorb both endpoint label moduli even at a round boundary. -/
lemma adj_dvd {v r s : ℕ} (hr : r ∈ Icc (v-1) v) (hs : s ∈ Icc (v-1) v) :
    M.k r ∣ M.U (bot M r s) ∧ M.k s ∣ M.U (bot M r s) := by
  have he c : 2 ∣ M.b c := by simpa only [hb] using G.buffer_even c
  have hr' := mem_Icc.mp hr; have hs' := mem_Icc.mp hs
  have aux (x t : ℕ) (hxt : t ≤ x+1) : M.k t ∣ M.U (M.left x) := by
    rw [hk]; exact G.k_dvd_L_of_close M he hl (by omega)
  unfold bot
  rcases le_total (M.left r) (M.left s) with h | h
  · rw [min_eq_left h]; exact ⟨aux _ _ (by omega),aux _ _ (by omega)⟩
  · rw [min_eq_right h]; exact ⟨aux _ _ (by omega),aux _ _ (by omega)⟩

include hl hb in
/-- The whole near grid belongs to at most two adjacent creation rounds; hence each
buffer in it is at least `2^(j-1)` and its length is at most the near width plus one. -/
lemma adj_loss {v r s : ℕ} (hr : r ∈ Icc (v-1) v) (hs : s ∈ Icc (v-1) v) :
    M.bufferLoss (bot M r s) (len M r s) ≤ ((G.width v : ℝ)+2)/(2:ℝ)^(G.round v-1) := by
  have hr' := mem_Icc.mp hr; have hs' := mem_Icc.mp hs
  have hnear : v ≤ bot M r s + G.width v + 1 := by
    have hir := G.width_mono hr'.2; have his := G.width_mono hs'.2
    unfold bot; rw [hl]; unfold Grid9.left; omega
  have hnlen : len M r s ≤ G.width v + 2 := by unfold len; omega
  have hz : 0 < (2:ℝ)^(G.round v-1) := by positivity
  apply le_trans (M.bufferLoss_le hz ?_) (div_le_div_of_nonneg_right (by exact_mod_cast hnlen) hz.le)
  intro i _
  have hround := G.local_round (s:=bot M r s+i) (t:=v) (by change v ≤ bot M r s + i + (6*G.width v+10); omega)
  rw [hb]
  unfold Grid9.buffer
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show G.round v-1≤G.round (bot M r s+i)+1 by omega))

include hk in
lemma adj_q {v r s : ℕ} (hr : r ∈ Icc (v-1) v) :
    (2:ℝ)^(G.round v-1) ≤ max (M.k r) (M.k s) := by
  have h := mem_Icc.mp hr
  have hv := G.local_round (s:=r) (t:=v) (by change v ≤ r + (6*G.width v+10); omega)
  calc _ ≤ (M.k r:ℝ) := by rw [hk]; unfold Grid9.k; exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show G.round v-1 ≤ G.round r by omega)
       _ ≤ _ := by exact_mod_cast (le_max_left (M.k r) (M.k s))

include hl hb hk in
/-- On the chosen `Grid9` all four near epoch-pair slices, including the mixed ones,
inherit an arbitrary relative tolerance prescribed as a function of the width. -/
lemma stage_near {v r s : ℕ} (hr : r ∈ Icc (v-1) v) (hs : s ∈ Icc (v-1) v)
    {ε : ℕ → ℝ} {l : ℝ} (H : stageGood ε (G.width v) (G.round v) l) (hg : GridClose M r s) (n : ℕ) :
    |M.cycleDensity (M.U (max r s)) r s (fun _ _ => True) n - 1| ≤ ε (G.width v) := by
  obtain ⟨hL,hR⟩ := adj_dvd M G hl hb hk hr hs
  have h1 := adj_loss M G hl hb hr hs
  have h2 := adj_q M G hk (s:=s) hr
  obtain ⟨hsig,hbf⟩ := H
  have h3 := (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (show (-(1/8):ℝ) ≤ 0 by norm_num)).trans hsig
  have h4 := h1.trans hbf
  have hc := M.cycleDensity_close (B := fun _ _ => True) (u := bot M r s) (min_le_left ..) ((le_max_left ..).trans_eq (bot_add_len M r s).symm) hL
    (min_le_right ..) ((le_max_right ..).trans_eq (bot_add_len M r s).symm) hR (by positivity) (le_min_iff.mp h3).1 (le_min_iff.mp h4).1 hg n
  rw [bot_add_len] at hc
  linarith [(le_min_iff.mp h3).2, (le_min_iff.mp h4).2]

include hl hb hk in
lemma eventual_near {ε : ℕ → ℝ} (H : M.meets G.width G.round (stageGood ε))
    (hg : ∀ᶠ v : ℕ in atTop, ∀ r ∈ Icc (v-1) v, ∀ s ∈ Icc (v-1) v, GridClose M r s) :
    ∀ᶠ v : ℕ in atTop, ∀ r ∈ Icc (v-1) v, ∀ s ∈ Icc (v-1) v, ∀ n,
      |M.cycleDensity (M.U (max r s)) r s (fun _ _ => True) n - 1| ≤ ε (G.width v) := by
  have hgood := M.meets_self H (fun t => Real.log (M.U (t-6*G.width t-10))) (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hgood,hg] with v hv hg'
  intro r hr s hs n
  exact stage_near M G hl hb hk hr hs hv (hg' _ hr _ hs) n

end Erdos66.Roll.Norm10
#print axioms Erdos66.Roll.Norm10.stageGood_admissible
#print axioms Erdos66.Roll.Norm10.eventual_near
