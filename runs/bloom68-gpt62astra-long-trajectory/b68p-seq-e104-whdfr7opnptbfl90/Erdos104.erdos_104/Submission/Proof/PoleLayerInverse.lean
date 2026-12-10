import Submission.Proof.PoleLayerBudget

/-! # Inverse large-block estimate without one-place sparsity

A large-block bill greater than `θ` times the two-budget capacity produces a
mixed subtable at a *single* place. Count only physical pins in its actual
nominations. There is no bound assumed on the numbers of labels in a residue.
-/

namespace Audit104.PoleLayer
open Finset
open scoped Classical
noncomputable section
variable {P E V K : Type*}

/-- Actual pin support, not the entire eligible lists of a layer. -/
def Table.usedPins (T : Table P E) (S : Finset E) := S.image T.p ∪ (S.image T.q ∪ S.image T.r)

namespace Model
variable {T : Table P E} (D : Model T V K) [Fintype E]

private theorem used_le (l : V × ℕ) (b : K) : (T.usedPins (D.block l b)).card ≤ D.u l + D.c l b := by
  apply (card_le_card (t := D.polar l ∪ D.cluster l b) ?_).trans (card_union_le ..)
  apply union_subset_union
  · exact image_subset_iff.mpr fun _ he ↦ (D.block_support he).1
  · exact union_subset (image_subset_iff.mpr fun _ he ↦ (D.block_support he).2.1)
      (image_subset_iff.mpr fun _ he ↦ (D.block_support he).2.2.1)

omit [Fintype E] in
private theorem mem_used {S : Finset E} {e : E} (he : e ∈ S) :
    T.p e ∈ T.usedPins S ∧ T.q e ∈ T.usedPins S ∧ T.r e ∈ T.usedPins S :=
  ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he)),
    mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he))⟩

private theorem m_le_used_sq (l : V × ℕ) (b : K) : D.m l b ≤ (T.usedPins (D.block l b)).card^2 := by
  rw [sq, ← card_product]
  exact card_le_card_of_injOn T.edge (fun _ he ↦ mem_product.mpr (mem_used he).2) T.qr_inj.injOn

variable [Fintype V]
/-- A witness to the inverse alternative. `N` is the size of the used-pin list,
not the number of hubs/endpoint labels offered by the layer. With `L ≍ n/k`,
the last bound also gives a lower bound on the parent scale. -/
def InverseWitness (L : ℕ) (θ : ℝ) : Prop :=
  ∃ l ∈ D.layers, ∃ b ∈ D.largeKeys L l,
    let S := T.usedPins (D.block l b)
    D.block l b ⊆ D.mixedOn l.1 S ∧ θ * L < S.card ∧
      θ^2 * (S.card : ℝ)^2 < D.m l b ∧ θ^2 * (L : ℝ)^2 < D.m l b

theorem inverse_of_largeMass {L : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hmass : θ * D.budget < D.largeMass L) : D.InverseWitness L θ := by
  have hcost : (∑ l ∈ D.layers, ∑ b ∈ D.largeKeys L l, D.cost l b) ≤ D.budget :=
    (sum_le_sum fun _ _ ↦ sum_le_sum_of_subset (filter_subset ..)).trans D.total_cost_le_budget
  have havg := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcost) hθ.le).trans_lt hmass
  unfold largeMass at havg
  simp only [Nat.cast_sum, mul_sum] at havg
  obtain ⟨l, hl, hbills⟩ := exists_lt_of_sum_lt havg
  obtain ⟨b, hb, hbill⟩ := exists_lt_of_sum_lt hbills
  have hmpos : 0 < D.m l b := by
    exact_mod_cast (mul_nonneg hθ.le (Nat.cast_nonneg (D.cost l b))).trans_lt hbill
  obtain ⟨e, he⟩ := card_pos.mp hmpos
  rw [cost, if_pos (D.two_le_c he), Nat.cast_mul, Nat.cast_add] at hbill
  let s : ℝ := D.c l b + D.u l
  let N := (T.usedPins (D.block l b)).card
  have hL : (L : ℝ) ≤ s := by
    have h := (mem_filter.mp hb).2
    dsimp only [s]
    exact_mod_cast (show L ≤ D.c l b + D.u l by omega)
  have hN : (N : ℝ) ≤ s := by simpa [N, s, add_comm] using (Nat.cast_le (α := ℝ)).mpr (D.used_le l b)
  have hc : 0 < (D.c l b : ℝ) := by exact_mod_cast (show 0 < D.c l b from Nat.zero_lt_two.trans_le (D.two_le_c he))
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsθ := mul_nonneg hθ.le hs
  have hmc : (D.m l b : ℝ) ≤ (D.c l b : ℝ)^2 := by exact_mod_cast D.m_le_sq l b
  have hbill' : θ * s * D.c l b < D.m l b := by dsimp only [s]; linarith only [hbill]
  have hbalance : θ * s < D.c l b := lt_of_mul_lt_mul_right
    (by simpa only [sq] using hbill'.trans_le hmc) hc.le
  have hlower : (θ*s)^2 < (D.m l b : ℝ) := calc
    _ ≤ θ*s*(D.c l b) := by rw [sq]; exact mul_le_mul_of_nonneg_left hbalance.le hsθ
    _ < _ := hbill'
  have hmN : (D.m l b : ℝ) ≤ (N : ℝ)^2 := by exact_mod_cast D.m_le_used_sq l b
  have hused : θ*s < N := by
    by_contra! h
    exact (not_le_of_gt (hlower.trans_le hmN)) (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
  have bound {x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) : θ^2*x^2 < D.m l b := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hθ.le hx) (mul_le_mul_of_nonneg_left hxs hθ.le) 2).trans_lt hlower
  refine ⟨l, hl, b, hb, ?_, (mul_le_mul_of_nonneg_left hL hθ.le).trans_lt hused,
    bound (Nat.cast_nonneg N) hN, bound (Nat.cast_nonneg L) hL⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (D.block_support hx).2.2.2, mem_used hx⟩

end Model
end
end Audit104.PoleLayer
