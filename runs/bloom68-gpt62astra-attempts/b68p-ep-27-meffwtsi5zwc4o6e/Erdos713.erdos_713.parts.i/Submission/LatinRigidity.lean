import FormalConjecturesUtil
import Submission.E713LatinBase

/-!
# Binary-order rigidity for a near-maximal partial Latin square

Rows of a partial Latin square are independently completed to permutations. We
assume separation only on cells originally filled in *both* rows. From almost
`d³` successful tests on ordered triples we deduce a power of two between
`0.95 d` and `1.05 d`. No lower bound on the side length is needed other than
positivity. Only the first-column cells of each successful test must be filled.
-/

namespace E713
open Equiv

/-- Successful test on two ordered rows and a column. -/
def latinSuccess {X : Type*} (rows : X → Perm X) (Good : X → X → Prop) (i j y : X) : Prop :=
  Good i y ∧ Good j y ∧ (((rows i).symm * rows j) ^ 2) y = y

/-- Number of ordered triples passing `latinSuccess`. -/
noncomputable def latinSuccessCount {X : Type*} (rows : X → Perm X) (Good : X → X → Prop) : ℕ :=
  Nat.card {t : X × X × X // latinSuccess rows Good t.1 t.2.1 t.2.2}

namespace Latin
noncomputable section
variable {X : Type*} [Fintype X]

private theorem avg_prod {Y : Type*} [Fintype Y] (f : X → Y → ℝ) :
    avg (fun t : X × Y ↦ f t.1 t.2) = avg (fun i ↦ avg (f i)) := by
  unfold avg; rw [← Finset.univ_product_univ]; exact Finset.expect_product' _ _ _

private theorem avg_perm₂ (e : Perm X) (w : X → X → ℝ) :
    avg (fun i ↦ avg (fun j ↦ w (e i) (e j))) = avg (fun i ↦ avg (w i)) := calc
  _ = avg (fun i ↦ avg (w (e i))) := avg_congr fun _ ↦ avg_perm e _
  _ = _ := avg_perm e (fun i ↦ avg (w i))

private theorem swap_bound (a b : Perm X) :
    hd (a*b) (b*a) ≤ hd a a⁻¹ + hd ((a⁻¹*b)^2) 1 + hd b b⁻¹ := by
  simpa only [hd_right, hd_sq, mul_inv_rev, inv_inv, hd_symm b⁻¹ b] using
    hd_four (a*b) (a⁻¹*b) (b⁻¹*a) (b*a)

variable [Nonempty X]

private theorem failure_rate (rows : X → Perm X) (Good : X → X → Prop) {δ : ℝ}
    (ht : (1-δ) * (Fintype.card X : ℝ)^3 ≤ latinSuccessCount rows Good) :
    avg (fun i ↦ avg (fun j ↦ avg (fun y ↦ bit (¬latinSuccess rows Good i j y)))) ≤ δ := by
  let P := fun t : X × X × X ↦ latinSuccess rows Good t.1 t.2.1 t.2.2
  have he : (Fintype.card X : ℝ)^3 * avg (fun t ↦ bit (P t)) = latinSuccessCount rows Good := by
    change _ = (Nat.card {i // P i} : ℝ)
    have h := card_mul_avg_bit P
    simpa only [Fintype.card_prod, Nat.cast_mul, ← mul_assoc, pow_succ, pow_zero, one_mul] using h
  have hp : 0 < (Fintype.card X : ℝ)^3 := by positivity
  have hP : 1-δ ≤ avg (fun t ↦ bit (P t)) := by
    rw [← he, mul_comm (1-δ)] at ht
    exact (mul_le_mul_iff_right₀ hp).mp ht
  have hbad : avg (fun t ↦ bit (¬P t)) ≤ δ := by rw [avg_bit_not]; linarith
  calc _ = avg (fun i ↦ avg (fun t : X × X ↦ bit (¬latinSuccess rows Good i t.1 t.2))) :=
          avg_congr fun i ↦ (avg_prod (fun j y ↦ bit (¬latinSuccess rows Good i j y))).symm
       _ = avg (fun t ↦ bit (¬P t)) := (avg_prod _).symm
       _ ≤ _ := hbad

/-- Quantitative core. `20 δ ≤ 10⁻⁸` is a convenient sufficient condition for
our fixed tolerances; the constants in the intermediate estimates are linear. -/
theorem rigidity_of_triples (rows : X → Perm X) (Good : X → X → Prop)
    (hLatin : ∀ i j y, i ≠ j → Good i y → Good j y → rows i y ≠ rows j y)
    {δ : ℝ} (hδ : 20 * δ ≤ 0.00000001)
    (ht : (1-δ) * (Fintype.card X : ℝ)^3 ≤ latinSuccessCount rows Good) :
    ∃ a : ℕ, 0.95 * (Fintype.card X : ℝ) ≤ 2 ^ a ∧ (2 ^ a : ℝ) ≤ 1.05 * Fintype.card X := by
  classical
  have hb := failure_rate rows Good ht
  let hole := fun i y ↦ bit (¬Good i y)
  let pw := fun i j ↦ hd (((rows i)⁻¹ * rows j)^2) 1
  have hholes : avg (fun i ↦ avg (hole i)) ≤ δ := calc
    _ = avg (fun i ↦ avg (fun _ : X ↦ avg (hole i))) := by simp
    _ ≤ _ := (avg_mono fun i ↦ avg_mono fun j ↦ avg_mono fun y ↦
      bit_mono (fun (h : ¬Good i y) (s : latinSuccess rows Good i j y) ↦ h s.1)).trans hb
  have hpw : avg (fun i ↦ avg (pw i)) ≤ δ := by
    apply le_trans _ hb
    exact avg_mono fun i ↦ avg_mono fun j ↦ avg_mono fun y ↦
      bit_mono (fun (h : (((rows i)⁻¹ * rows j)^2) y ≠ y) (s : latinSuccess rows Good i j y) ↦ h s.2.2)
  -- Reference row: on average the normalized rows are nearly self-inverse.
  obtain ⟨k, hk⟩ := exists_le_avg fun i ↦ avg (pw i)
  let A := fun i ↦ (rows k)⁻¹ * rows i
  have hself : avg (fun i ↦ hd (A i) (A i)⁻¹) ≤ δ := by
    simp_rw [← hd_sq]; exact hk.trans hpw
  have hrel (i j : X) : (A i)⁻¹ * A j = (rows i)⁻¹ * rows j := by dsimp [A]; group
  have hswap : swapRate A ≤ 3 * δ := by
    have h := avg_mono fun i ↦ avg_mono fun j ↦ swap_bound (A i) (A j)
    simp only [avg_add, avg_const, hrel] at h
    change swapRate A ≤ avg (fun i ↦ hd (A i) (A i)⁻¹) + avg (fun i ↦ avg (pw i)) +
      avg (fun i ↦ hd (A i) (A i)⁻¹) at h
    linarith
  -- Choose the column *jointly* for its holes and failed commutations.
  let hc := fun y ↦ avg (fun i ↦ hole i y)
  have hhc : avg hc ≤ δ := (avg_swap hole).symm.trans_le hholes
  obtain ⟨o, ho⟩ := exists_le_avg fun y ↦ hc y + swapCol A y
  rw [avg_add, mean_swapCol] at ho
  have hcost : hc o + swapCol A o ≤ 4 * δ := by linarith
  have hsep (i j y : X) (hij : i ≠ j) (hi : Good i y) (hj : Good j y) : A i y ≠ A j y := by
    exact fun e ↦ hLatin i j y hij hi hj (((rows k)⁻¹).injective e)
  have inj : Function.Injective (fun i : {i // Good i o} ↦ A i o) := by
    intro i j e; apply Subtype.ext; by_contra hij; exact hsep i j o hij i.2 j.2 e
  obtain ⟨f, hf⟩ := Perm.exists_extending_pair (Subtype.val : {i // Good i o} → X) _ Subtype.val_injective inj
  -- Relabel the rows by the completed column; now `R i o = i` on its good entries.
  let R := fun i ↦ A (f.symm i)
  have cover (i : X) (hi : Good (f.symm i) o) : R i o = i :=
    (hf ⟨f.symm i, hi⟩).symm.trans (f.apply_symm_apply i)
  have hbase : avg (fun i ↦ bit (R i o ≠ i)) ≤ hc o := calc
    _ ≤ avg (fun i ↦ hole (f.symm i) o) := avg_mono fun i ↦ bit_mono (fun he hi ↦ he (cover i hi))
    _ = _ := avg_perm f.symm (fun i ↦ hole i o)
  have sc : swapCol R o = swapCol A o := avg_perm₂ f.symm (fun i j ↦ swapErr A i j o)
  have sr : swapRate R = swapRate A := avg_perm₂ f.symm (fun i j ↦ hd (A i * A j) (A j * A i))
  have hdR : avg (fun i ↦ defect R (R i)) ≤ 15 * δ := by
    have h := defect_of_base R o
    rw [sc, sr] at h
    have nn : 0 ≤ swapCol A o := avg_nonneg fun i ↦ avg_nonneg fun j ↦ bit_nonneg _
    linarith
  let holes := fun i ↦ avg (hole (f.symm i))
  have hholesR : avg holes ≤ δ := (avg_perm f.symm (fun i ↦ avg (hole i))).trans_le hholes
  have hinvR : avg (fun i ↦ hd (R i) (R i)⁻¹) ≤ δ :=
    (avg_perm f.symm (fun i ↦ hd (A i) (A i)⁻¹)).trans_le hself
  apply binary_of_means R holes (fun i ↦ avg_nonneg fun _ ↦ bit_nonneg _) (fun i j hij ↦ ?_)
  · rw [avg_add, avg_add]
    have hpos : 0 ≤ δ := (avg_nonneg fun i ↦ avg_nonneg fun _ ↦ bit_nonneg _).trans hholes
    linarith
  · exact separated_of_holes _ _ (Good (f.symm i)) (Good (f.symm j)) fun y ↦ hsep _ _ y (f.symm.injective.ne hij)

end
end Latin

/-- Near-maximal partial Latin squares with almost all ordered intercalate
tests successful have order within the stated multiplicative window of a power of two. -/
theorem latin_binary_order_rigidity :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ), 0 < d → ∀ (rows : Fin d → Perm (Fin d)) (Good : Fin d → Fin d → Prop),
      (∀ i j y, i ≠ j → Good i y → Good j y → rows i y ≠ rows j y) →
      (1 - δ) * (d : ℝ)^3 ≤ latinSuccessCount rows Good →
      ∃ a : ℕ, 0.95 * (d : ℝ) ≤ 2 ^ a ∧ (2 ^ a : ℝ) ≤ 1.05 * d := by
  refine ⟨0.0000000005, by norm_num, ?_⟩
  intro d hd rows Good hl ht
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simpa using Latin.rigidity_of_triples rows Good hl (δ := 0.0000000005) (by norm_num) (by simpa using ht)

end E713
