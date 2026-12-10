import Submission.FinalNearBasic
import Submission.BadMassGeom

/-! # Near control on the half-target blocks

The geometric bad pool has exactly the same ordered edge names as `Pools.bad`.
Its maximum star degree can thus be used directly in the exponential bound,
without constructing or coloring a common graph for different representatives. -/

noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

lemma bad_pool_eq_rareEdges (n : ℕ) : Pools.bad W.lay n = W.rareEdges n := by
  ext z
  simp only [Pools.mem_bad, W.mem_rareEdges, Pools.mem_near, NearMean.mem_nearEdges,
    Pools.Adj, NearMean.Adj]

open Classical in
lemma bad_pool_mass_eq (n : ℕ) :
    Seam.mass (W.S.keyProb 32 W.lay) (Seam.support W.lay.key) (Pools.bad W.lay n) = W.rareMass n := by
  rw [← Seam.pairWeight_eq_mass _ _ _ (fun _ hz => (Pools.mem_bad.mp hz).2.2), W.bad_pool_eq_rareEdges]
  rfl

open Classical in
theorem bad_pool_degree (n : ℕ) (v : Geom.Layout.Key) :
    ((Pools.bad W.lay n).filter fun z => v ∈ Seam.support W.lay.key z).card ≤ W.rareMaxDegree n := by
  rw [W.bad_pool_eq_rareEdges]
  simpa only [rareStar, Seam.support, Seam.endsOf, mem_insert, mem_singleton, Function.comp_apply, eq_comm]
    using W.rareStar_card_le_max n v

/-- The cap at the successor stage costs one extra factor of four. -/
theorem bad_pool_colors (hLoop : ∀ t K h R m : ℕ, (8 : ℝ)^m ≤ charge t K h R m)
    (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ n, W.halfBlock n = j →
    ((2 * W.rareMaxDegree n + 1 : ℕ) : ℝ) ≤ Real.exp (η * W.S.L j) := by
  filter_upwards [W.rareBlockDegree_le, W.bad_colors hLoop 72 η hη] with j hd pay n hn
  apply pay
  calc W.rareMaxDegree n ≤ 18 * 4 ^ W.S.W.m (j+1) := by
         simpa only [sup_singleton] using hd {n} (by simpa using hn)
       _ ≤ 18 * 4 ^ (W.S.W.m j + 1) :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (W.S.W.length_step j))
       _ = 72 * 4 ^ W.S.W.m j := by rw [pow_succ]; ring

open Classical in
/-- Even the full exponential, before subtracting one, is affordable on the
log scale of the half-target block, uniformly over all its targets. -/
theorem bad_pool_scaled_mass_small (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
    (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ n, W.halfBlock n = j →
    Real.exp ((2 * W.rareMaxDegree n + 1 : ℕ) : ℝ) *
      Seam.mass (W.S.keyProb 32 W.lay) (Seam.support W.lay.key) (Pools.bad W.lay n) ≤ η * W.S.L j := by
  filter_upwards [W.rareBlockMax_small hE hr (η/2) (half_pos hη)] with j h n hn
  rw [W.bad_pool_mass_eq]
  let x : ℝ := ((2 * W.rareMaxDegree n + 1 : ℕ) : ℝ)
  have hs : (Real.exp x - 1) * W.rareMass n ≤ (η/2) * W.S.L j := by
    simpa only [x, sup_singleton] using h {n} (by simpa using hn) n hn
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast (Nat.le_add_left 1 (2 * W.rareMaxDegree n))
  have he : 2 ≤ Real.exp x := (by linarith only [hx] : (2 : ℝ) ≤ x+1).trans (Real.add_one_le_exp x)
  change Real.exp x * W.rareMass n ≤ η * W.S.L j
  nlinarith only [hs, mul_nonneg (sub_nonneg.mpr he) (W.rareMass_nonneg n)]

open Classical in
/-- Assemble the actual near certificate from any same-block family preserving
both tables. The three representative arguments have exactly the types returned
by `W.exists_finalRepresentatives`. -/
def nearControl_of_reps (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
    (hLoop : ∀ t K h R m : ℕ, (8 : ℝ)^m ≤ charge t K h R m) {H : ℕ → Finset ℕ}
    (hf : ∀ j i, i ∈ H j → W.halfBlock i = j) (hh : Seam.Subexp H W.S.L)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ i ∈ H (W.halfBlock n), W.halfBlock i = W.halfBlock n ∧
      Seam.table W.lay.key (Pools.good W.lay n) = Seam.table W.lay.key (Pools.good W.lay i) ∧
      Seam.table W.lay.key (Pools.bad W.lay n) = Seam.table W.lay.key (Pools.bad W.lay i)) :
    Seam.NearControl W.lay.key (W.S.keyProb 32 W.lay) (Pools.good W.lay) (Pools.bad W.lay) where
  block := W.halfBlock
  H := H
  u := W.S.L
  block_top := W.tendsto_halfBlock
  scale := .of_forall W.blockIndex_le_L
  scale_log := ⟨1, zero_lt_one, by simpa only [one_mul] using W.eventually_L_halfBlock_le_log⟩
  entropy := hh
  cover := ht.mono (fun _ ⟨i, hi, _, he⟩ => ⟨i, hi, he⟩)
  C := 12
  good_degree := .of_forall (fun _ i _ => W.good_pool_degree i)
  D := fun _ i => W.rareMaxDegree i
  bad_degree := .of_forall (fun _ i _ => W.bad_pool_degree i)
  bad_colors η hη := (W.bad_pool_colors hLoop η hη).mono fun j h i hi => h i (hf j i hi)
  bad_mass η hη := by
    filter_upwards [W.bad_pool_scaled_mass_small hE hr η hη] with j h i hi
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Seam.mass_nonneg ..)).trans
      (h i (hf j i hi))

private lemma succ_le_pay_rareNeed (k : ℕ) : k+1 ≤ pay rareNeed k := by
  have h : k+1 ≤ rawNeed k := (show k+1 ≤ 100*(k+2) by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have := (le_pay rawNeed (Nat.le_add_right k 4)).trans (pay_rawNeed_le_rareNeed k)
  omega

open Classical in
/-- The ready-to-use near field: precision payments and the two charge columns
suffice. The required growth of `E` already follows from the rare payment. -/
def finalNearControl (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
    (hLoop : ∀ t K h R m : ℕ, (8 : ℝ)^m ≤ charge t K h R m)
    (hEntCharge : ∀ t K h R : ℕ, (K : ℝ) ≤ charge t K h R 0) :
    Seam.NearControl W.lay.key (W.S.keyProb 32 W.lay) (Pools.good W.lay) (Pools.bad W.lay) :=
  let reps := W.exists_finalRepresentatives (fun t => (succ_le_pay_rareNeed t).trans (hE t)) hEntCharge
  W.nearControl_of_reps hE hr hLoop reps.choose_spec.1 reps.choose_spec.2.1 reps.choose_spec.2.2

end Erdos66.Assembly.Design
