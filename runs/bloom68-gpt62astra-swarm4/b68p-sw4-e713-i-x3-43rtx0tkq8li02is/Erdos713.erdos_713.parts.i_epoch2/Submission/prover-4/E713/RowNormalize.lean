import Submission.E713.RowDecode

/-! Normalizing by one row turns intercalate failures into defects of involution
and of commutation. This normalization does not change coverage or separation. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RowRounding
noncomputable section
variable {R X : Type*}

def normalizeRows (σ : R → Equiv.Perm X) (q r : R) : Equiv.Perm X := (σ q)⁻¹ * σ r

@[simp] theorem normalize_self (σ : R → Equiv.Perm X) (q : R) : normalizeRows σ q q = 1 :=
  inv_mul_cancel _

@[simp] theorem normalize_rel (σ : R → Equiv.Perm X) (q r s : R) :
    (normalizeRows σ q s)⁻¹ * normalizeRows σ q r = (σ s)⁻¹ * σ r := by
  simp [normalizeRows, mul_assoc]

variable [Fintype X]

@[simp] theorem normalize_dh (σ : R → Equiv.Perm X) (q r s : R) :
    dh (normalizeRows σ q r) (normalizeRows σ q s) = dh (σ r) (σ s) := dh_mul_left ..

theorem square_inv (a : Equiv.Perm X) : dh a a⁻¹ = dh (a^2) 1 := by
  simpa only [pow_two, inv_mul_cancel] using (dh_mul_right a a⁻¹ a).symm

theorem comm_cost (a b : Equiv.Perm X) : dh (a*b) (b*a) ≤
    dh (a^2) 1 + dh ((b⁻¹*a)^2) 1 + dh (b^2) 1 := by
  have hmid : dh (a⁻¹*b) (b⁻¹*a) = dh ((b⁻¹*a)^2) 1 := by
    simpa only [mul_inv_rev, inv_inv, dh_comm (a⁻¹*b) (b⁻¹*a)] using square_inv (b⁻¹*a)
  calc
    _ ≤ dh (a*b) (a⁻¹*b) + dh (a⁻¹*b) (b⁻¹*a) + dh (b⁻¹*a) (b*a) := by
      linarith only [dh_triangle (a*b) (a⁻¹*b) (b*a), dh_triangle (a⁻¹*b) (b⁻¹*a) (b*a)]
    _ = _ := by rw [dh_mul_right, hmid, dh_mul_right, dh_comm b⁻¹ b, square_inv, square_inv]

variable [Fintype R]

@[simp] theorem normalize_image (σ : R → Equiv.Perm X) (q : R) (x : X) :
    imageCard (normalizeRows σ q) x = imageCard σ x := by
  unfold imageCard
  rw [← card_image_of_injective (univ.image (fun r => σ r x)) (σ q)⁻¹.injective, image_image]
  rfl

@[simp] theorem normalize_inter (σ : R → Equiv.Perm X) (q : R) :
    interDef (normalizeRows σ q) = interDef σ := by simp only [interDef, normalize_rel]

theorem mean_inter (p : R → Equiv.Perm X) :
    av (fun r => av (fun s => dh (((p s)⁻¹ * p r)^2) 1)) = interDef p := by
  simp only [av, interDef, ← sum_div, div_div, pow_two, sz]

variable [Nonempty R]

theorem mean_comm_bound (p : R → Equiv.Perm X) :
    commMean p ≤ 2 * av (fun r => dh ((p r)^2) 1) + interDef p := by
  have hpoint (a b : R) : av (swapErr p a b) ≤
      dh ((p a)^2) 1 + dh (((p b)⁻¹ * p a)^2) 1 + dh ((p b)^2) 1 := by
    exact (dh_av (p a * p b) (p b * p a)).symm.le.trans (comm_cost _ _)
  have h := av_mono (fun a => av_mono (hpoint a))
  simp only [av_add, av_const, mean_inter] at h
  unfold commMean
  linarith only [h]

/-- Choose an anchor of no worse than average intercalate defect. -/
theorem normalized (σ : R → Equiv.Perm X) {δ : ℝ} (hint : interDef σ ≤ δ) :
    ∃ q : R, av (fun r => dh ((normalizeRows σ q r)^2) 1) ≤ δ ∧
      commMean (normalizeRows σ q) ≤ 3*δ := by
  have hm : av (fun s => av (fun r => dh ((normalizeRows σ s r)^2) 1)) = interDef σ := by
    rw [av_swap]; exact mean_inter σ
  obtain ⟨q, hq⟩ := exists_le_av (fun s => av (fun r => dh ((normalizeRows σ s r)^2) 1))
  have hsq := hq.trans (hm.le.trans hint)
  refine ⟨q, hsq, ?_⟩
  have hc := mean_comm_bound (normalizeRows σ q)
  rw [normalize_inter] at hc
  linarith only [hc, hsq, hint]

end
end E713.Latin.RowRounding
