import Submission.Proof.Sheet4
import Submission.Proof.FarCRT4
import Submission.Proof.FloorArgs31

/-! From the actual non-direct parameter tests to a bound on a signed dyadic cell.
The arithmetic sheet is shared by the two low parameter routes. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.Cell4
open HostScale31 BoxCRT4
noncomputable section

/-- The real price that covers the large-period case, both moderate and far modes
at low periods, the latter with the half-size parameter. -/
def cost (τ D : ℕ) : ℝ := 6/(τ:ℝ)+88*(τ:ℝ)^4/D

private lemma ends {Y : ℕ} {Z : ℤ} (hz : Z∈({0,(Y:ℤ)}:Finset ℤ)) : (Z:ℝ)=0 ∨ (Z:ℝ)=Y := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl|rfl <;> simp

private lemma fee_mono {τ D X : ℕ} (hD : 0<D) (hX : D≤X) :
    6/(τ:ℝ)+12*(τ:ℝ)^4/X ≤ cost τ D := by
  unfold cost
  apply add_le_add (le_refl _)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (by exact_mod_cast hD) (by exact_mod_cast hX)

variable {B : NatBox} {τ D Y : ℕ} {c : ℤ} {val U V : ℝ}

lemma high_bound (h : Sheet true B.p B.n B.off B.hiBase B.v Y B.A c val U V)
    (hv : 0<B.v) (tp : 0<τ) (dp : 0<D) (sel : B.BigInput Y τ D) :
    |val| ≤ U*V*B.p*B.n*cost τ D := by
  obtain ⟨X,hDX,hX,hM,hN,hq1,hq2,hZ⟩ := sel
  rw [h.count]
  apply (BoxCRT4.large_floor h.I h.K h.a h.b B.A c 0 Y (by exact_mod_cast (Nat.zero_le Y))
    hv h.pos.1 h.pos.2 tp hX hM hN hq1 hq2 h.unitS h.dyadI h.dyadK
    (fun m hm ↦ ⟨(h.primeI rfl m hm).1, (h.primeI rfl m hm).2, h.unitI m hm⟩) h.unitK h.red h.bad
    h.cpos.1 h.cpos.2 (fun Z hz ↦ ?_) h.ha h.hb).trans
  · exact mul_le_mul_of_nonneg_left (fee_mono dp hDX) (by positivity [h.cpos.1,h.cpos.2])
  · simpa only [mul_assoc,NatBox.box] using hZ (Z:ℝ) (ends hz)

lemma mod_bound (h : Sheet false B.n B.t B.off B.loBase B.v Y B.A c val U V)
    (hv : 0<B.v) (tp : 0<τ) (dp : 0<D) (sel : B.ModInput Y τ D) :
    |val| ≤ U*V*B.n*B.t*cost τ D := by
  obtain ⟨F,J,hF,hM,hN,hg,hq0,hqM,hqN,hZ⟩ := sel
  have d1 : (1:ℝ)≤D := by exact_mod_cast dp
  have jp : 0<J := by
    exact_mod_cast ((show (0:ℝ)<2*(F+4)*D by positivity).trans_le hg)
  rw [h.count]
  apply (BoxCRT4.moderate_floor h.I h.K h.a h.b B.A c 0 Y (by exact_mod_cast (Nat.zero_le Y))
    hv h.pos.1 h.pos.2 tp dp jp hM hq0 hqM hqN hN h.unitS h.dyadI h.dyadK h.unitI h.unitK h.red h.bad
    h.cpos.1 h.cpos.2 hF hg (fun Z hz ↦ ?_) h.ha h.hb).trans
  · exact mul_le_mul_of_nonneg_left (fee_mono dp (le_refl _)) (by positivity [h.cpos.1,h.cpos.2])
  · simpa only [mul_assoc,NatBox.box] using hZ (Z:ℝ) (ends hz)

lemma far_bound (h : Sheet false B.n B.t B.off B.loBase B.v Y B.A c val U V)
    (hv : 0<B.v) (tp : 0<τ) (dp : 1 ≤ (D:ℝ)/2) (hN : 0<B.n) (hT : 0<B.t)
    (far : ∀ Z ∈ ({0,(Y:ℤ)} : Finset ℤ), ∀ α : ℝ, 1 ≤ α → α ≤ 2*Real.pi*(τ:ℝ)^4 →
      let F := α*(|(Z:ℝ)-B.A/B.v|/((B.off:ℝ)*B.loBase*B.n*B.t))
      ((D:ℝ)/2)^4 ≤ F ∧ F ≤ (B.n:ℝ) ∧ (B.v:ℝ)*B.off*F^2 ≤ (B.t:ℝ)) :
    |val| ≤ U*V*B.n*B.t*cost τ D := by
  rw [h.count]
  exact (BoxCRT4.far_floor h.I h.K h.a h.b B.A c 0 Y (by exact_mod_cast (Nat.zero_le Y))
    hv h.pos.1 h.pos.2 tp hN hT h.unitS h.dyadI h.dyadK h.unitI h.unitK h.red h.bad h.cpos.1 h.cpos.2 dp far h.ha h.hb).trans_eq (by unfold cost; ring)

lemma height_route (hv : 0<B.v) (sel : B.FarInput Y τ D) :
    (B.v:ℤ)*Y < max |B.A| |(B.v:ℤ)*Y-B.A| := by
  obtain ⟨_,_,_,_,hb⟩ := sel
  have h := (hb 0 (Or.inl rfl)).2.2
  change (Y:ℝ) < |0-(B.A:ℝ)/B.v| at h
  rw [zero_sub,abs_neg,abs_div,abs_of_pos (show (0:ℝ)<B.v by exact_mod_cast hv), lt_div_iff₀ (show (0:ℝ)<B.v by exact_mod_cast hv), mul_comm] at h
  apply lt_of_lt_of_le _ (le_max_left ..)
  exact_mod_cast h

end
end Erdos970.Cell4
