import Submission.DilLin
import Submission.CubeRig
import Submission.RectDil
import Submission.LinkLift
import Submission.FlatLift
import Submission.AmbPacket

/-! # An inverse theorem for matched ambiguity coefficients

Additive combinatorics and the relations at a large set of dilations give ordinary
(rather than local or bracket) quadratic phases with slowly varying envelopes.
-/
noncomputable section
namespace E773
open Filter Finset
open scoped Pointwise
variable [Scale]

/-- Remove a small factor from the input by using the few possible remainders. -/
private theorem lin_undilate {F : TF} {E : H} {r : ℕ → ℤ}
    (h : Lin E bN (fun i t => F i (r i * t))) (hf : Flat F) (hr : Mild (vz r))
    (hp : ∀ᶠ i in U, 0 < r i) : Lin E bN F := by
  obtain ⟨α,hα⟩ := h
  obtain ⟨γ,hγ⟩ := ev_ex.mp (show ∀ᶠ i in U, ∃ z : Tor, r i • z = α i from
    hp.mono fun i hi => (Tor.exists_small_root hi.ne' (α i)).imp fun _ hz => hz.1)
  let G : TF := fun i t => F i t - t • γ i
  have hg : Flat G := hf.sub (Flat.linear γ)
  refine ⟨γ, ?_⟩
  have hl : Listed E (fun i => (bN i).image (fun t => r i * t)) G := by
    apply Listed.image (x := fun i t => r i * t)
    apply hα.congr
    filter_upwards [hγ] with i hi t _
    simp [G, ← hi, mul_comm (r i), mul_smul]
  have hm : Mild (sz fun i => bs (r i).natAbs) := by
    have he : sz (fun i => bs (r i).natAbs) = 2 * |vz r| + 1 := by
      to_ev; simp [card_bs]
    rw [he]; exact ((mild_num 2).mul hr.abs).add mild_one
  apply (hl.add_set (Listed.of_mild hm) hg).subset
  filter_upwards [hp] with i hi x hx
  refine mem_add.mpr ⟨_,mem_image_of_mem _ (show x / r i ∈ bN i from
    mem_bs.mpr ((Int.natAbs_ediv_le_natAbs x _).trans (mem_bs.mp hx))), x % r i, ?_, ?_⟩
  · have := Int.emod_nonneg x hi.ne'
    have := Int.emod_lt_of_pos x hi
    rw [mem_bs]; omega
  · exact Int.mul_ediv_add_emod x _

private theorem lin_half {F : TF} {E : H} {γ : ℕ → Tor}
    (h : Listed E bN fun i t => (2:ℤ) • F i t - t • γ i) : Lin E bN F := by
  choose δ hδ using fun i => Tor.exists_small_root (show (2:ℤ) ≠ 0 by decide) (γ i)
  refine ⟨δ, Listed.of_smul (k:=fun _ => 2) ?_ (.of_forall fun _ => by decide) (mild_int 2)⟩
  apply h.congr
  apply Eventually.of_forall
  intro i t _
  change _ = (2:ℤ) • (F i t - t • δ i)
  rw [smul_sub, smul_comm (2:ℤ) t (δ i), (hδ i).1]

private theorem err_le {n : ℕ} (h : n ≤ 12) : rH^n / nH ≪ₛ rH^12 / nH :=
  (SLe.of_le (pow_nonneg rH_pos.le n) (pow_le_pow_right₀ rH_gt_one.le h)).div_right _

theorem TRel.both_linear {F G : TF} (h : TRel F G) (hf : Flat F) (hg : Flat G) :
    Lin (rH^12/nH) bN F ∧ Lin (rH^12/nH) bN G := by
  obtain ⟨r,hr,hp,hd⟩ := h.get_dilates hf hg
  have hj := hf.add hg
  obtain ⟨γ,hγ⟩ := lin_undilate (hd.linear (hj.comp r)) hj hr hp
  have hs := hγ.mono (err_le (by decide))
  have hd' := (h.list_sub hf hg).mono (err_le (by decide))
  constructor
  · apply lin_half (γ:=γ)
    apply (hs.add hd').congr
    exact .of_forall fun i t _ => by simp only [Pi.add_apply,Pi.sub_apply]; module
  · apply lin_half (γ:=γ)
    apply (hs.sub hd').congr
    exact .of_forall fun i t _ => by simp only [Pi.add_apply,Pi.sub_apply]; module

theorem rigidity : Rigidity := by
  intro f g hf hg h
  obtain ⟨F,G,hF,hG,hfF,hgG,hfg⟩ := lift_linked amb_flat hf hg h
  obtain ⟨h1,h2⟩ := hfg.both_linear hF hG
  exact ⟨detect_from_line hf hfF h1, detect_from_line hg hgG h2⟩

end E773
