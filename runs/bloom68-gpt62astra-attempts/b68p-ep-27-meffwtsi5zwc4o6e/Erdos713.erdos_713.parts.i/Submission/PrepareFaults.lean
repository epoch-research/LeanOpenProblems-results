import Submission.PrepareMoments

/-! Classifying local failures, including wedges with equal endpoints. The
monotonicity here is in the radius at a *fixed graph*, not in the graph. -/
namespace E713.Prepare
open Finset SimpleGraph Gate
noncomputable section
variable {X : Type*} [Fintype X]

theorem badWedges_mono (G : SimpleGraph X) {σ τ : ℝ} (hr : σ ≤ τ) (t : ℕ) :
    badWedges G σ t ≤ badWedges G τ t := by
  classical
  have sub (b : X) : near G τ b ⊆ near G σ b := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hw).2).imp_right fun h =>
      (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)).trans h⟩
  apply sum_le_sum; intro b _; apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  have cardle : ((nb G x ∩ nb G y) \ near G σ b).card ≤ ((nb G x ∩ nb G y) \ near G τ b).card :=
    card_le_card (sdiff_subset_sdiff_right _ (sub b))
  by_cases h : x ≠ y ∧ t ≤ ((nb G x ∩ nb G y) \ near G σ b).card
  · simp [h.1,h.2,h.2.trans cardle]
  · simp [h]

open Classical in
private theorem count_pair_wedges (G : SimpleGraph X) (P : X → X → Prop) :
    (∑ b, ∑ x ∈ nb G b, ∑ y ∈ nb G b, if P x y then 1 else 0) =
      ∑ x, ∑ y, if P x y then co G x y else 0 := by
  let f (b x y : X) : ℕ := if G.Adj b x ∧ G.Adj b y ∧ P x y then 1 else 0
  have loc (b : X) : (∑ x ∈ nb G b, ∑ y ∈ nb G b, if P x y then 1 else 0) =
      ∑ x, ∑ y, f b x y := by
    unfold nb; rw [sum_filter]; apply sum_congr rfl; intro x _
    by_cases hx : G.Adj b x
    · rw [if_pos hx,sum_filter]; apply sum_congr rfl; intro y _
      by_cases hy : G.Adj b y <;> simp [f,hx,hy]
    · simp [f,hx]
  simp_rw [loc]
  rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro y _
  by_cases h : P x y
  · simp only [f,h,and_true,if_true,← card_filter]; unfold co; congr 1; ext b
    simp [nb, G.adj_comm b x, G.adj_comm b y]
  · simp [f,h]

/-- An off-diagonal failure with too few external witnesses must be on a
low-codegree pair. The diagonal is charged only once per directed edge. -/
theorem faults_le {n k : ℕ} (G : SimpleGraph (Fin n)) {a β τ : ℝ}
    (splitBound : (1-β)*(r k : ℝ) + extra k ≤ (1-a)*(r k : ℝ)) :
    (∑ b, faults G k τ β b) ≤ arcs G + lowMass G ((1-a)*r k) + badWedges G τ (extra k) := by
  -- `co` and `badWedges` use classical equality on a general finite type;
  -- `faults` uses the concrete equality test on `Fin n`.
  have eqDec : (fun x y : Fin n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  have hp (b x y : Fin n) :
      (if (((nb G x ∩ nb G y) ∩ near G τ b).card : ℝ) < (1-β)*r k then 1 else 0 : ℕ) ≤
        (if y = x then 1 else 0) + (if (co G x y : ℝ) < (1-a)*r k then 1 else 0) +
        (if x ≠ y ∧ extra k ≤ ((nb G x ∩ nb G y) \ near G τ b).card then 1 else 0) := by
    by_cases inside : (((nb G x ∩ nb G y) ∩ near G τ b).card : ℝ) < (1-β)*r k
    · rw [if_pos inside]
      by_cases eq : y = x
      · rw [if_pos eq]; omega
      rw [if_neg eq]
      by_cases low : (co G x y : ℝ) < (1-a)*r k
      · rw [if_pos low]; omega
      rw [if_neg low]
      by_cases ext : extra k ≤ ((nb G x ∩ nb G y) \ near G τ b).card
      · rw [if_pos ⟨Ne.symm eq, ext⟩]
      have parts : (((nb G x ∩ nb G y) ∩ near G τ b).card : ℝ) +
          (((nb G x ∩ nb G y) \ near G τ b).card : ℝ) = co G x y := by
        unfold co; rw [eqDec]
        exact_mod_cast card_inter_add_card_sdiff (nb G x ∩ nb G y) (near G τ b)
      have outside : (((nb G x ∩ nb G y) \ near G τ b).card : ℝ) < extra k := by
        exact_mod_cast lt_of_not_ge ext
      exfalso; linarith only [inside, low, parts, outside, splitBound]
    · simp only [if_neg inside, Nat.zero_le]
  have diag (b : Fin n) : (∑ x ∈ nb G b, ∑ y ∈ nb G b, if y = x then (1 : ℕ) else 0) =
      (nb G b).card := calc
    _ = ∑ _ ∈ nb G b, 1 := sum_congr rfl fun x hx => by simp [hx]
    _ = _ := by simp
  have hs := sum_le_sum (s := univ) fun b _ => sum_le_sum (s := nb G b) fun x _ =>
    sum_le_sum (s := nb G b) fun y _ => hp b x y
  simp only [sum_add_distrib,diag] at hs
  rw [count_pair_wedges G (fun x y => (co G x y : ℝ) < (1-a)*r k)] at hs
  unfold faults arcs lowMass badWedges
  rw [eqDec]
  convert! hs using 20

end
end E713.Prepare
