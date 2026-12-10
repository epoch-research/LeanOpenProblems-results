import Submission.Core
import Submission.SupportAux

/-! Finite parameter/normal-slope design for the three-layer perturbation. -/
noncomputable section
open Finset
open scoped BigOperators

namespace E97
namespace AnchorAux

/-- A small common scale gives a positive unique root and preserves strict separation. -/
theorem bounded_params (ι : Type) [Finite ι] (hb : ∀ d : ℝ, 0 < d → Nonempty (Base d)) :
    ∃ P : Params ι, Bounds P := by
  classical
  obtain ⟨x,hx,hi,hs⟩ := separated_weights ι
  obtain ⟨M,hM,hMx⟩ := bounded x (fun i ↦ (hx i).le)
  let d := (1 / 16 : ℝ) * smallS^2 / M^2
  have hpS : 0 < smallS := by norm_num [smallS]
  have hds : d*M^2 = 1/16*smallS^2 := by dsimp [d]; field_simp [show M ≠ 0 by linarith]
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨B⟩ := hb _ hd
  let kg := kap B.u B.g
  let kh := kap B.u ((B.g⁻¹)^2)
  have hg : 0 < kg := B.kGpos
  have hh : 1/4 ≤ kh := B.kHpos
  have hxx : ∀ i, kg * x i ^ 2 ≤ 1/16 * smallS^2 := by
    intro i
    rw [← hds]
    apply mul_le_mul B.kGle _ (sq_nonneg _) hd.le
    exact pow_le_pow_left₀ (hx i).le (hMx i).le _
  have hz : ∀ i, ∃ z : ℝ, 0 < z ∧ z < smallS ∧
      kg*(x i^2 + (x i+z)^2) + kh*z^2 = kh * smallS^2 := by
    intro i
    let f (z : ℝ) := kg*(x i^2+(x i+z)^2) + kh*z^2
    have hc : Continuous f := by dsimp [f]; fun_prop
    have h0 : f 0 < kh*smallS^2 := by
      have h := hxx i
      have h' := mul_le_mul_of_nonneg_right hh (sq_nonneg smallS)
      dsimp [f]
      nlinarith [sq_pos_of_pos hpS]
    have hs' : kh*smallS^2 < f smallS := by
      dsimp [f]; apply lt_add_of_pos_left; have := hx i; positivity
    obtain ⟨z, hzmem, he⟩ := intermediate_value_Icc (f := f) hpS.le hc.continuousOn ⟨h0.le,hs'.le⟩
    refine ⟨z, lt_of_le_of_ne hzmem.1 ?_, lt_of_le_of_ne hzmem.2 ?_, he⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  choose z zpos zlt hze using hz
  let P : Params ι := ⟨B.g, B.u, B.gnz, B.gone, B.hne, B.unit, B.alignG, B.alignH, B.kGpos,
    (show 0 < kh by linarith), x, z, hx, zpos, hze, B.outer⟩
  refine ⟨P, ⟨hs, fun i ↦ (zlt i).le, ?_, ?_, B.kHle,B.gap,B.cosine⟩⟩
  · intro i j hz
    change z i = z j at hz
    have hei := hze i
    have hej := hze j
    rw [← hz] at hej
    have H : (x i - x j) * (2*kg*(x i+x j+z i)) = 0 := by nlinarith [hei,hej]
    apply hi
    have HP : 0 < 2*kg*(x i+x j+z i) := by have := hx i; have := hx j; have := zpos i; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right HP.ne')
  · intro i; exact (hxx i).trans (by norm_num [smallS])

theorem good_slope {ι σ : Type} [DecidableEq ι] (D : Pattern ι σ) (P : Params ι) (h : Bounds P) :
    ∃ m, GoodSlope D P m := by
  let c := P.u.re
  let kg := kap P.u P.g
  let kh := kap P.u ((P.g⁻¹)^2)
  have hkg : 0 < kg := P.kGpos
  have hkh : 0 < kh := P.kHpos
  have hc : (9/10:ℝ) ≤ c := h.cosine
  have hkh' : kh ≤ 1 := h.kHle
  have hpz := P.zpos
  have hphase (s : σ) : phase D P s = T P.x P.z (D.U s) (D.F s) := rfl
  have hheight (s : σ) : height D P s = L c kg kh P.x P.z (D.U s) (D.F s) := rfl
  have hcardF (s : σ) : (D.F s).card ≤ 4 := by rw [D.sizeF]; cases D.layer s <;> decide
  have hcardU (s : σ) : (D.U s).card ≤ 8 := by rw [D.sizeU]; cases D.layer s <;> decide
  have Hzsum (s : σ) : (∑ i ∈ D.F s, P.z i) ≤ 4*smallS := calc
    _ ≤ ∑ _i ∈ D.F s, smallS := sum_le_sum (fun i _ ↦ h.zle i)
    _ = ((D.F s).card : ℝ)*smallS := by simp
    _ ≤ _ := by gcongr <;> norm_cast <;> first | exact hcardF s | norm_num [smallS]
  have Hzsum0 (s : σ) : 0 ≤ ∑ i ∈ D.F s, P.z i := sum_nonneg (fun i _ ↦ (hpz i).le)
  have hksum (s : σ) : kg * (∑ i ∈ D.U s, (P.x i)^2) ≤ 1/10 := calc
    _ = ∑ i ∈ D.U s, kg*(P.x i)^2 := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ D.U s, smallS := sum_le_sum (fun i _ ↦ h.kx i)
    _ = ((D.U s).card:ℝ)*smallS := by simp
    _ ≤ 8*smallS := by gcongr <;> norm_cast <;> first | exact hcardU s | norm_num [smallS]
    _ ≤ _ := by norm_num [smallS]
  have hsum2 (s : σ) : kh*(∑ i ∈ D.F s, (P.z i)^2) ≤ 1/100 := calc
    _ ≤ 1*(∑ i ∈ D.F s, (P.z i)^2) := mul_le_mul_of_nonneg_right hkh' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ 1*(∑ _i ∈ D.F s, smallS^2) := by gcongr with i _; exact (hpz i).le; exact h.zle i
    _ = ((D.F s).card:ℝ)*smallS^2 := by simp
    _ ≤ 4*smallS^2 := by gcongr; exact_mod_cast hcardF s
    _ ≤ _ := by norm_num [smallS]
  let margin (s : σ) := 2*kh*P.z (D.skipLabel s)
  refine ⟨fun s ↦ c*phase D P s + margin s, ?_⟩
  intro s t hst ht
  dsimp only
  by_cases he : D.U s = D.U t
  · obtain ⟨hs0,ht0,hsneq,heF⟩ := D.peers s t hst.symm he ht
    let W := insert (D.skipLabel s) (D.F s)
    have hws : D.skipLabel s ∈ W := mem_insert_self ..
    have hwt : D.skipLabel t ∈ W := by dsimp [W]; rw [heF]; exact mem_insert_self ..
    have hFs : W.erase (D.skipLabel s) = D.F s := Finset.erase_insert hs0
    have hFt : W.erase (D.skipLabel t) = D.F t := by dsimp [W]; rw [heF, Finset.erase_insert ht0]
    have ID := same_support_gap c kg kh P.x P.z (D.U s) W hws hwt
    rw [hFs,hFt] at ID
    have hgap : 0 < c/2-kh := h.gap
    have hz : P.z (D.skipLabel s) - P.z (D.skipLabel t) ≠ 0 := sub_ne_zero.mpr (fun hh ↦ hsneq (h.zinj hh))
    have hp := mul_pos hgap (sq_pos_of_ne_zero hz)
    rw [← ID] at hp
    dsimp [margin]; simp only [hphase,hheight,← he]; linarith
  · have sep := h.sep _ _ he
    have hz0 := Hzsum0 s; have hz1 := Hzsum0 t
    have hz2 := Hzsum s; have hz3 := Hzsum t
    have hp : (9/10:ℝ) ≤ |phase D P t-phase D P s| := by
      rcases le_abs.mp sep with hpos | hneg
      · apply (le_abs.mpr (.inr ?_)); dsimp [phase,smallS] at *; linarith
      · apply (le_abs.mpr (.inl ?_)); dsimp [phase,smallS] at *; linarith
    have hmar : |margin s| ≤ 1/50 := by
      have h2 := h.zle (D.skipLabel s); have h0 := hpz (D.skipLabel s)
      rw [abs_of_pos (show 0 < margin s by dsimp [margin]; positivity)]
      have h' := mul_le_mul_of_nonneg_right hkh' h0.le
      dsimp [margin, smallS] at *; linarith
    have H := separated_slope (by linarith : (1/2:ℝ) ≤ c) hp hmar
        (show 0 ≤ kg * (∑ i ∈ D.U t, (P.x i)^2) by positivity)
        (show 0 ≤ kh * (∑ i ∈ D.F t, (P.z i)^2) by positivity) (hksum s) (hsum2 s)
    change _ < c / 2 * phase D P t ^ 2 + _ + _ - (c/2*phase D P s ^ 2 + _ + _)
    linarith

end AnchorAux
end E97
