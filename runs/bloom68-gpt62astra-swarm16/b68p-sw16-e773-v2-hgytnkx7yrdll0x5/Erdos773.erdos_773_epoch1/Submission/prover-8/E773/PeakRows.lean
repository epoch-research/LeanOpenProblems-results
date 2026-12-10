import Submission.E773.SliceRows
import Submission.E773.RowBudget2
import Submission.E773.MeanDerivEnergyGrid
import Submission.E773.RayInput

/-! # From the selected integer labels to actual affine Wigner rays

The frequency used below comes from the original label. The row budget can be
increased before the arithmetic inverse; the row-specific `Q` need not agree
across rows. -/
noncomputable section
namespace E773.PeakRows
open Finset
open SliceRows (Label)

/-- The heavy leg's original frequency, at its actual prime-prime-gap label. -/
def carrier (u : Label → ℝ) (r : ℤ × ℤ) (m : ℤ) : ℝ :=
  (m:ℝ) * r.1 * u (m.toNat, r.1.toNat, r.2)

/-- The very same row sets and readings meet the physical and energy-grid interfaces. -/
structure Input (Y B : ℕ) (a : Wave) (u : Label → ℝ) where
  R : Finset (ℤ × ℤ)
  M : ℤ × ℤ → Finset ℤ
  Q : ℤ × ℤ → ℕ
  θ : ℤ × ℤ → ℝ
  β : ℤ × ℤ → ℝ
  pal : MeanDerivEnergy.PaletteRows Y R
  gap : ∀ r ∈ R, r.2 ≠ 0 ∧ r.2.natAbs ≤ 8*Y^98
  rich : longU Y ≤ B*R.card
  den : ∀ r ∈ R, 0 < Q r ∧ Q r ≤ B
  box : ∀ r ∈ R, M r ⊆ Icc 0 (Y:ℤ)
  count : ∀ r ∈ R, Y ≤ B*(M r).card
  peak : ∀ r ∈ R, ∀ m ∈ M r, 1/(B:ℝ) ≤
    ‖ReciprocalRows.wigner (rootBox Y) (rootN Y) a (m*PhysicalRows.physical r) (carrier u r m)‖
  readout : ∀ r ∈ R, ∀ m ∈ M r, Reciprocal.AlmostInt ((B:ℝ)*Y/rootN Y)
    ((Q r:ℝ)*m*(carrier u r m-(m:ℝ)*θ r)-β r)

/-- Convert the genuine output of slice selection, not a fresh hypothesis on a grid. -/
theorem of_slice {Y K B : ℕ} {F : Finset Label} {a : Wave} {u : Label → ℝ}
    (hK : 0 < K) (hKB : K ≤ B) (hB : SliceRows.cost K ≤ B)
    (hout : SliceRows.RowOutput Y K F a u) : Nonempty (Input Y B a u) := by
  obtain ⟨R,hR,M,Q,θ,β,h⟩ := hout
  refine ⟨⟨R,M,Q,θ,β,?_,?_,hR.trans (Nat.mul_le_mul_right _ hB),?_,?_,?_,?_,?_⟩⟩
  · intro r hr
    obtain ⟨hn,hpal,-⟩ := h r hr
    exact ⟨r.1.natAbs,hpal,(Int.natAbs_of_nonneg hn).symm⟩
  · intro r hr
    obtain ⟨-,-,hne,hbox,-⟩ := h r hr
    have ht := mem_Icc.mp hbox
    have hd : (r.2.natAbs:ℤ) ≤ ((8*Y^98:ℕ):ℤ) := by
      rw [Int.natCast_natAbs]; exact abs_le.mpr ht
    exact ⟨hne,by exact_mod_cast hd⟩
  · intro r hr
    obtain ⟨-,-,-,-,-,-,hp,hq,-⟩ := h r hr
    exact ⟨hp,hq.trans hB⟩
  · intro r hr; exact (h r hr).2.2.2.2.1
  · intro r hr
    obtain ⟨-,-,-,-,-,hM,-⟩ := h r hr
    exact hM.trans (Nat.mul_le_mul_right _ hB)
  · intro r hr m hm
    obtain ⟨-,-,-,-,-,-,-,-,hh⟩ := h r hr
    exact (one_div_le_one_div_of_le (by exact_mod_cast hK) (by exact_mod_cast hKB)).trans
      (hh m hm).2.1
  · intro r hr m hm
    obtain ⟨-,-,-,-,-,-,-,-,hh⟩ := h r hr
    exact ((hh m hm).2.2).mono (by gcongr)

/-- The literal sum-of-exclusions bound for `physical_lines`, with `d` still signed. -/
theorem Input.grid_budget {Y B P T A G : ℕ} {a : Wave} {u : Label → ℝ} (D : Input Y B a u)
    (ha : Supported Y a) (hm : massSq Y a ≤ (A:ℝ))
    (hτ : ∀ j ≤ 2*rootN Y, j.divisors.card ≤ T) (hY : 0 < Y) (hP : 8*P ≤ Y)
    (hG : 0 < G) (hbudget : 3216*P*B*T*A^2 ≤ G) :
    2*P*(∑ r ∈ D.R, (ReciprocalRowsFinish.excluded (rootBox Y) (rootN Y) a (D.M r)
      (PhysicalRows.physical r) G).card) ≤ Y^2 * D.R.card :=
  MeanDerivEnergy.grid_budget ha hm D.R D.M D.pal (fun r hr => (D.gap r hr).1) D.box
    D.rich hτ hY hP hG hbudget

/-- No exclusion, multiplicity, line fitting, or height-test callback. -/
theorem Input.exact_rays {Y B : ℕ} {a : Wave} {u : Label → ℝ} (D : Input Y B a u)
    (hB : 2 ≤ B) (hY : RowBudget2.cost B ≤ Y) (ha : Supported Y a) (hm : massSq Y a ≤ 1)
    (hτ : ∀ j ≤ 2*rootN Y, j.divisors.card ≤ B) :
    ∃ X : Finset ℤ, X ⊆ intBox (16*longU Y) ∧ 16*longU Y ≤ RowBudget2.cost B*X.card ∧
      RayInput.LocalRays Y (RowBudget2.cost B) a X := by
  obtain ⟨X,L,t,b,hX,hXd,hL,hLd,hh⟩ := RowBudget2.affine_rays D.R D.M (carrier u) D.θ D.β D.Q
    (fun _ => B) hB hY ha hm D.pal D.gap D.rich hτ D.den (fun _ _ => le_rfl) D.box D.count D.peak D.readout
  exact ⟨X,hX,hXd,fun x hx => ⟨t x,b x,L x,hL x hx,hLd x hx,hh x hx⟩⟩

end E773.PeakRows
