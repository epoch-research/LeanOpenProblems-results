import Submission.CommonActiveCode
import Submission.NearWeightTests
import Submission.StageCostLimit

/-! # Simultaneous coding of all near graph weights at a fixed stage

Only digits belonging to the common active window need a compressed tile code.
All other physical target digits cost at most their full radix. The estimates are
in terms of the *sum* of log descriptor costs on the common window, without
imposing any rate per bit of a local prime or multiplying by the key count.
-/

namespace Erdos66.NearRows
open Finset Roll DigitDP

/-- Cost in nats: ordinary radix digits outside the common window, and a
uniform tag-table code from each common slot. `desc` is e.g. `Tile.descriptorCost`. -/
noncomputable def cost (c : Chart) (k : ℕ) (desc : ℕ → ℕ) : ℝ :=
    Real.log (c.place (c.commonLo k)) +
      (Real.log (c.place (k+1)) - Real.log (c.place (c.commonHi k))) +
      ∑ j ∈ c.shared k, Real.log (desc j)

lemma canonical_budget_log {κ : Type*} (S : ℕ → DigitDP.Slot κ) (k : ℕ) :
    Real.log (budget canonicalCode (Chart.slotList S k)) =
      ∑ j ∈ range (k+1), Real.log (canonicalCode (S j)).size := by
  have hb (d : ℕ) : budget canonicalCode ((List.range d).map S) =
      ∏ j ∈ range d, (canonicalCode (S j)).size := by
    induction d with
    | zero => simp [budget]
    | succ d ih => simp [budget,List.range_succ,prod_range_succ] at ih ⊢; simp [ih]
  unfold Chart.slotList
  rw [hb,Nat.cast_prod, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (codeSize_pos _).ne')]

lemma shared_subset_range (c : Chart) (k : ℕ) : c.shared k ⊆ range (k+1) := by
  intro j hj
  have h := (c.mem_shared k j).mp hj
  exact mem_range.mpr ((h.2.trans_le ((min_le_left _ _).trans (c.hhi k))).trans (Nat.lt_succ_self _))

lemma cost_bound {κ : Type*} (c : Chart) (k : ℕ) (S : ℕ → DigitDP.Slot κ)
    (hr : ∀ j, (S j).r = (c.slot j).r) (desc : ℕ → ℕ)
    (hcode : ∀ j ∈ c.shared k, ∃ D : Code (S j), D.size ≤ desc j) :
    Real.log (budget canonicalCode (Chart.slotList S k)) ≤ cost c k desc := by
  classical
  rw [canonical_budget_log]
  let g (j : ℕ) : ℝ := Real.log (canonicalCode (S j)).size
  have hout := c.fine_entropy k (fun j => if j ∈ c.shared k then 0 else g j) 0 (le_refl _)
    (fun j _ hj => by simp [hj])
    (fun j _ hj => by
      simp only [hj, if_false, g, ← hr]
      exact Real.log_le_log (Nat.cast_pos.mpr (codeSize_pos _)) <|
        Nat.cast_le.mpr (canonicalCode_le (fullCode (S j))))
  simp only [zero_mul,add_zero] at hout
  have hR : (range (k+1)).filter (· ∈ c.shared k) = c.shared k := by
    ext j; simp only [mem_filter,mem_range]; exact and_iff_right_of_imp (fun hj => mem_range.mp (shared_subset_range c k hj))
  calc
    _ ≤ ∑ j ∈ range (k+1), ((if j ∈ c.shared k then 0 else g j) +
          (if j ∈ c.shared k then Real.log (desc j) else 0)) := by
      apply sum_le_sum; intro j _
      by_cases hj : j ∈ c.shared k
      · obtain ⟨D,hD⟩ := hcode j hj
        simp only [hj,if_true,zero_add]
        exact Real.log_le_log (Nat.cast_pos.mpr (codeSize_pos _)) <|
          Nat.cast_le.mpr ((canonicalCode_le D).trans hD)
      · simp [hj,g]
    _ ≤ _ := by rw [sum_add_distrib, ← sum_filter, hR, cost]; exact add_le_add_left hout _

/-- A complete physical fine-target cover, including total and heavy kernel
values, independent of how large a high outside cell or vertex universe is. -/
theorem tests_of_costs (c : Chart) (k : ℕ) (t : ℕ → Tile) (ht : ∀ j, c.slot j=(t j).toSlot)
    {err : ℕ → ℝ} (hg : ∀ j ∈ c.shared k, (t j).Good (err j)) :
    ∃ T ⊆ Ico (c.place k) (c.place (k+1)),
      (#T : ℝ) ≤ Real.exp (cost c k (fun j => (t j).s^2*(4*(t j).H^2+1)^(8*(t j).K^2))) ∧
      ∀ n ∈ Ico (c.place k) (c.place (k+1)), ∃ m ∈ T, W c k m = W c k n := by
  classical
  let L := Chart.slotList (pairSlot c k) k
  let B := budget canonicalCode L
  let E (n : ℕ) : Fin B := ⟨signature canonicalCode L n,signature_lt _ L n⟩
  have hB : 0 < B := (Nat.zero_le _).trans_lt (E 0).isLt
  have hsum := cost_bound c k (pairSlot c k) (fun j => rfl)
    (fun j => (t j).s^2*(4*(t j).H^2+1)^(8*(t j).K^2)) (fun j hj => by
      obtain ⟨D, he⟩ := c.exists_near_local_code (κ := VPair c k) k t ht
        pairLeft pairRight pair_stages (hg j hj) hj
      exact ⟨D, he.le⟩)
  obtain ⟨T,hsub,hcard,hcov⟩ := weight_tests_of_code c k E (fun {n m} he p => by
    have hs := ways_eq_of_signature canonicalCode (l := L) (n := n) (m := m) (congrArg Fin.val he)
    exact congrFun (congrFun (congrFun hs p) 0) 0)
  refine ⟨T,hsub,(show (#T:ℝ) ≤ B by exact_mod_cast hcard).trans
    ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hB)).mp hsum),?_⟩
  intro n hn
  obtain ⟨m,hm,h⟩ := hcov n hn
  refine ⟨m,hm,?_⟩
  funext u v
  by_cases huv : u ∈ V c k ∧ v ∈ V c k
  · exact h u huv.1 v huv.2
  · have h1 : ¬0 < W c k m u v := fun h => huv (W_pos_vertices (mem_Ico.mp (hsub hm)).2 h)
    have h2 : ¬0 < W c k n u v := fun h => huv (W_pos_vertices (mem_Ico.mp hn).2 h)
    omega

/-- When the two passive range lengths and the active description budget are
all bounded by constants times `w`, the whole stage entropy is `o(log place)`. -/
theorem tendsto_cost_div (c : Chart) {desc : ℕ → ℕ} {w : ℕ → ℝ} {A B : ℝ}
    (hw : Filter.Tendsto (fun k => w k / Real.log (c.place k)) Filter.atTop (nhds 0))
    (hends : ∀ᶠ k in Filter.atTop, ∀ i, i=k ∨ i=k-1 →
      Real.log (c.place (c.lo i)) ≤ A*w k ∧ Real.log (c.place (k+1))-Real.log (c.place (c.hi i)) ≤ B*w k)
    {C : ℝ} (hdesc : ∀ᶠ k in Filter.atTop, (∑ j ∈ c.active k, Real.log (desc j)) ≤ C*w k) :
    Filter.Tendsto (fun k => cost c k desc / Real.log (c.place k)) Filter.atTop (nhds 0) := by
  open Filter in
  have h := c.tendsto_stageCost_div_log hw hends (η := fun _ => (0:ℝ)) tendsto_const_nhds
  have h2 : Filter.Tendsto (fun k => (∑ j ∈ c.shared k, Real.log (desc j)) / Real.log (c.place k))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (g := fun k => C*(w k/Real.log (c.place k))) ?_ ?_ (by simpa using hw.const_mul C)
    · exact Filter.Eventually.of_forall (fun _ => div_nonneg (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
        (Real.log_natCast_nonneg _))
    · filter_upwards [hdesc] with k hk
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg inter_subset_left
        (fun _ _ _ => Real.log_natCast_nonneg _)).trans hk) (Real.log_natCast_nonneg _)
  simpa only [cost,Chart.stageCost,zero_mul,add_zero,add_div] using h.add h2

end Erdos66.NearRows
