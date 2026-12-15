import Submission.MomentBase
import Submission.Digits

/-! Exposing the fresh translations of a candidate one at a time. -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {μ : Law Table} {b i : ℕ}

private lemma uniform_prob {X : Type} (s : Finset X) (hs : s.Nonempty) (P : X → Prop)
    [DecidablePred P] : (Law.uniform s hs).prob P = ((s.filter P).card : ℝ) / s.card := by
  simp only [Law.prob, Law.uniform, ← mul_sum, div_eq_inv_mul]
  rw [← sum_boole]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Subtracting a uniform shift gives a uniform digit. The inverse map sends
an accepted digit `z` to the representative of `y - z`. -/
private lemma shift_prob (B : Book) (b i : ℕ) (y : ℤ) :
    (B.shifts (B.node b i y)).prob (fun r ↦ (y : ZMod (B.D i)) - r ∈ (B.des i).S) =
      ((B.des i).S.card : ℝ) / B.D i := by
  simp only [shifts, node, uniform_prob, card_range]
  congr 2
  let x := (y : ZMod (B.D i))
  refine card_nbij' (fun r : ℕ ↦ x - r) (fun z ↦ (x - z).val) ?_ ?_ ?_ ?_
  · exact fun _ hr ↦ (mem_filter.mp hr).2
  · intro z hz
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
    simpa only [x, ZMod.natCast_zmod_val, sub_sub_cancel, mem_coe] using hz
  · intro r hr
    dsimp only
    rw [sub_sub_cancel, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hr).1)]
  · intro z _
    dsimp only
    rw [ZMod.natCast_zmod_val, sub_sub_cancel]

/-- A live digit contributes its density whenever the rest of the event does
not depend on its node. -/
private lemma prob_passes (hμ : μ.Indep (B.nodes b) B.shifts) (hi : i ∈ B.live b)
    (y : ℤ) (P : Table → Prop)
    (hP : ∀ σ τ : Table, (∀ v ≠ B.node b i y, σ v = τ v) → (P σ ↔ P τ)) :
    μ.prob (fun τ ↦ P τ ∧ B.passes τ b i y) =
      μ.prob P * (((B.des i).S.card : ℝ) / B.D i) := by
  classical
  rw [← shift_prob B b i y]
  unfold Law.prob
  rw [hμ _ (B.node_mem hi y), ← μ.avg_mul]
  apply congrArg μ.avg
  funext τ
  rw [mul_comm, ← Law.avg_mul]
  apply congrArg (B.shifts (B.node b i y)).avg
  funext r
  simp only [passes, digit, shiftAt, if_pos hi, Function.update_self]
  rw [hP _ τ]
  · by_cases hp : P τ <;> simp [hp]
  · intro v hv
    simp [Function.update, hv]

/-- Freshness separates the node from all candidates in `T`. Its index also
separates it from the remaining tests at `y`. -/
private lemma fresh_fixed {T : Finset ℤ} {y : ℤ} {J : Finset ℕ}
    (hi : i ∈ B.fresh b T y) (hj : i ∉ J)
    (σ τ : Table) (h : ∀ v ≠ B.node b i y, σ v = τ v) :
    ((∀ z ∈ T, B.eligible σ b z) ∧ ∀ j ∈ J, B.passes σ b j y) ↔
      ((∀ z ∈ T, B.eligible τ b z) ∧ ∀ j ∈ J, B.passes τ b j y) := by
  have test (j : ℕ) (z : ℤ) (hne : B.node b j z ≠ B.node b i y) :
      B.passes σ b j z ↔ B.passes τ b j z := by
    simp only [passes, digit, shiftAt, h _ hne]
  have index {j : ℕ} {z : ℤ} (he : B.node b j z = B.node b i y) : j = i :=
    congrArg (fun v : Node ↦ v.2.1) he
  refine and_congr ?_ ?_
  · refine forall_congr' fun z ↦ imp_congr_right fun hz ↦
      forall_congr' fun j ↦ imp_congr_right fun _ ↦ test j z ?_
    intro he
    obtain rfl := index he
    exact (mem_filter.mp hi).2 z hz he.symm
  · refine forall_congr' fun j ↦ imp_congr_right fun hJ ↦ test j y ?_
    exact fun he ↦ hj (index he ▸ hJ)

/-- Remove the tests in `I` from the event, accumulating their densities. -/
private lemma prob_expose (hμ : μ.Indep (B.nodes b) B.shifts) (T : Finset ℤ) (y : ℤ)
    {I : Finset ℕ} (hI : I ⊆ B.fresh b T y) :
    μ.prob (fun τ ↦ (∀ z ∈ T, B.eligible τ b z) ∧ B.eligible τ b y) =
      μ.prob (fun τ ↦ (∀ z ∈ T, B.eligible τ b z) ∧
        ∀ j ∈ B.active b \ I, B.passes τ b j y) * B.density I := by
  induction I using Finset.induction_on with
  | empty => simp [eligible, density]
  | @insert i I hi ih =>
    have hif := hI (mem_insert_self i I)
    have hil := (mem_filter.mp hif).1
    let J := B.active b \ insert i I
    let P (τ : Table) := (∀ z ∈ T, B.eligible τ b z) ∧ ∀ j ∈ J, B.passes τ b j y
    have hJ : i ∉ J := by simp [J]
    have hrem : B.active b \ I = insert i J := by
      dsimp only [J]
      rw [sdiff_insert, insert_erase (mem_sdiff.mpr ⟨B.live_sub b hil, hi⟩)]
    calc
      _ = μ.prob (fun τ ↦ P τ ∧ B.passes τ b i y) * B.density I := by
        rw [ih ((subset_insert i I).trans hI), hrem]
        simp only [P, forall_mem_insert, and_left_comm, and_comm]
      _ = _ := by
        rw [prob_passes hμ hil y P (fresh_fixed hif hJ)]
        simp only [P, J, density, prod_insert hi, mul_assoc]

private lemma step_bound {s : Finset ℤ} {t : ℕ} {A : ℝ}
    (hμ : μ.Indep (B.nodes b) B.shifts) (hOK : B.StepOK b s t A) :
    StepBound μ s (fun y τ ↦ B.eligible τ b y) t A := by
  classical
  intro T hT ht
  have factor (y : ℤ) :
      μ.prob (fun τ ↦ (∀ z ∈ T, B.eligible τ b z) ∧ B.eligible τ b y) =
        μ.prob (fun τ ↦ (∀ z ∈ T, B.eligible τ b z) ∧ B.compatible b T τ y) *
          B.density (B.fresh b T y) := prob_expose hμ T y (Subset.refl _)
  rw [mul_comm A]
  simp_rw [factor, Law.prob, ← μ.avg_mul]
  rw [← μ.avg_sum]
  refine μ.avg_mono fun τ ↦ ?_
  by_cases hτ : ∀ z ∈ T, B.eligible τ b z
  · simp only [and_iff_right hτ, if_pos hτ, ite_mul, one_mul, zero_mul]
    refine le_trans (le_of_eq ?_) (hOK T hT ht τ)
    rw [sum_filter]
    exact sum_congr (by ext; simp) fun _ _ ↦ rfl
  · simp [hτ]

theorem tree_tail_of_falling (h : Falling) : TreeTail := by
  intro B μ b s t A H hμ hA hH ht hOK
  exact h hA hH ht (step_bound hμ hOK)

end
end Erdos66.Book
