import Submission.E773.WigDechirp
import Submission.E773.RayInput
import Submission.E773.RayParity

/-! Finite, single-budget true affine Wigner ray inversion on the signed root box. -/

set_option exponentiation.threshold 1028000
noncomputable section
namespace E773.RayChirp
open Finset Wig WigRay RayInput

/-- Starting with the *true Wigner heights* on each row, output a single
de-chirped wave and a single frequency strong at many original signed gaps. -/
theorem fixed_frequency {Y K : ℕ} {S : Finset ℤ} {v : Wave}
    (hK : 0 < K) (hY : threshold K ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hbox : S ⊆ intBox (width Y)) (hrows : width Y ≤ K*S.card) (hlocal : LocalRays Y K v S) :
    ∃ (H : Finset ℤ) (a b : ℝ), H ⊆ intBox (2*rootN Y) ∧ rootN Y ≤ countLoss K*H.card ∧
      ∀ h ∈ H, 1/(2*(peakLoss K:ℝ)) ≤ ‖W Y (twist v a) h b‖ := by
  have hY0 : 0 < Y := (show 0 < threshold K by unfold threshold; positivity).trans_le hY
  have hN : 0 < rootN Y := Nat.pow_pos hY0
  have hL : 0 < (peakLoss K:ℝ) := by unfold peakLoss; positivity
  obtain ⟨M,t,b,hM,hMd,he⟩ := select_local hlocal
  obtain ⟨H,a,b',ξ,hB,hc,hp⟩ := aligned S M t b hK hY hv hm hbox hrows hM hMd he
  exact ⟨H,a/2,b',hB,hc,fun h hh ↦ affine_height Y v _ a b' (ξ h) h hv hL hN hm
    (hp h hh).1 (hp h hh).2⟩


/-- Only local ray witnesses are required, but the mass and chirp witness refer to
one common wave. This calls the proved finite Wigner inverse, not an input oracle. -/
theorem of_local_strong {Y K : ℕ} {S : Finset ℤ} {v : Wave}
    (hK : 0 < K) (hY : threshold K ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hbox : S ⊆ intBox (width Y)) (hrows : width Y ≤ K*S.card) (hlocal : LocalRays Y K v S) :
    ∃ a b : ℝ, 1/(WigDechirp.cost K:ℝ) ≤ ‖corr Y v a b‖ := by
  obtain ⟨M,t,b,hM,hMd,he⟩ := select_local hlocal
  exact WigDechirp.of_rays S M t b hK hY hv hm hbox hrows hM hMd he

/-- Same polynomial controls both the required size of Y and the loss in the conclusion. -/
theorem of_local {Y K : ℕ} {S : Finset ℤ} {v : Wave}
    (hK : 0 < K) (hY : threshold K ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hbox : S ⊆ intBox (width Y)) (hrows : width Y ≤ K*S.card) (hlocal : LocalRays Y K v S) :
    ∃ a b : ℝ, 1/(threshold K:ℝ) ≤ ‖corr Y v a b‖ := by
  obtain ⟨a,b,h⟩ := of_local_strong hK hY hv hm hbox hrows hlocal
  have hc : WigDechirp.cost K ≤ threshold K := Nat.pow_le_pow_right (by omega : 0 < 1024*K)
    (by decide : 771082 ≤ 1028000)
  exact ⟨a,b,(one_div_le_one_div_of_le (show 0 < (WigDechirp.cost K:ℝ) by
    unfold WigDechirp.cost; positivity) (by exact_mod_cast hc)).trans h⟩

/-- Direct consumer of the normalized `X,L,t,b` output of the physical-row inverse.
The optional sign operations and the finite parity mask occur only in the input. -/
theorem of_parity_rays {Y K : ℕ} {v : Wave} (p : Fin 2) (r c : Bool)
    (S : Finset ℤ) (M : ℤ → Finset ℤ) (t b : ℤ → ℝ) (hK : 0 < K) (hY : threshold K ≤ Y)
    (hv : Supported Y v) (hm : massSq Y v ≤ 1) (hS : S ⊆ intBox (width Y)) (hSd : width Y ≤ K*S.card)
    (hM : ∀ x ∈ S, M x ⊆ Icc 0 (Y:ℤ)) (hMd : ∀ x ∈ S, Y ≤ K*(M x).card)
    (hh : ∀ x ∈ S, ∀ m ∈ M x, 1/(K:ℝ) ≤
      ‖W Y (RayParity.part p (RayParity.orient r c v)) (m*x) ((m:ℝ)*t x+b x)‖) :
    ∃ a b : ℝ, 1/(WigDechirp.cost K:ℝ) ≤ ‖corr Y v a b‖ := by
  obtain ⟨_,_,h⟩ := WigDechirp.of_rays S M t b hK hY (RayParity.supported_part_orient p r c hv)
    ((RayParity.mass_part_orient_le ..).trans hm) hS hSd hM hMd hh
  exact RayParity.original_witness p r c h

/-- Physical rows of an original unmasked wave. `hh` contains precisely the true heights
that `Lines.rays` supplies; no conditional inverse or analytic majorization is assumed. -/
theorem of_row_output {Y J H K n : ℕ} {v : Wave} {η : ℝ} {X : Finset ℤ}
    (hK : 0 < K) (hY : threshold (rowCost J H K) ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hη : 1 ≤ η*(K:ℝ)) (hrows : longU Y ≤ J*n) (hd : n ≤ 400*X.card)
    (hbox : X ⊆ (intBox (16*longU Y)).erase 0) (t b : ℤ → ℝ) (M : ℤ → Finset ℤ)
    (hh : ∀ x ∈ X, M x ⊆ Icc 0 (Y:ℤ) ∧ Y < H*(M x).card ∧
      ∀ m ∈ M x, η/2 ≤ ‖W Y v (m*x) ((m:ℝ)*t x+b x)‖) :
    ∃ a b : ℝ, 1/(WigDechirp.cost (rowCost J H K):ℝ) ≤ ‖corr Y v a b‖ := by
  obtain ⟨hB,hC,hR⟩ := physical_output hK hη hrows hd hbox t b M hh
  exact of_local_strong (rowCost_pos hK) hY hv hm hB hC hR

/-- `p`, reflection, and conjugation belong to the tested wave only. The output
is a chirp on the original v, with exactly the same height. -/
theorem of_parity_row_output {Y J H K n : ℕ} {v : Wave} {η : ℝ} {X : Finset ℤ}
    (p : Fin 2) (r c : Bool) (hK : 0 < K) (hY : threshold (rowCost J H K) ≤ Y)
    (hv : Supported Y v) (hm : massSq Y v ≤ 1) (hη : 1 ≤ η*(K:ℝ))
    (hrows : longU Y ≤ J*n) (hd : n ≤ 400*X.card) (hbox : X ⊆ (intBox (16*longU Y)).erase 0)
    (t b : ℤ → ℝ) (M : ℤ → Finset ℤ)
    (hh : ∀ x ∈ X, M x ⊆ Icc 0 (Y:ℤ) ∧ Y < H*(M x).card ∧
      ∀ m ∈ M x, η/2 ≤ ‖W Y (RayParity.part p (RayParity.orient r c v)) (m*x) ((m:ℝ)*t x+b x)‖) :
    ∃ a b : ℝ, 1/(WigDechirp.cost (rowCost J H K):ℝ) ≤ ‖corr Y v a b‖ := by
  obtain ⟨_,_,h⟩ := of_row_output hK hY (RayParity.supported_part_orient p r c hv)
    ((RayParity.mass_part_orient_le ..).trans hm) hη hrows hd hbox t b M hh
  exact RayParity.original_witness p r c h


/-- A real upper bound for the integer scale can be used before actually choosing
its (usually much smaller) integer value. -/
private lemma power_of_cost {Y A : ℕ} (r : ℕ) {u : ℝ} (hA : (A:ℝ) ≤ (Y:ℝ)^u) :
    ((A^r:ℕ):ℝ) ≤ (Y:ℝ)^(u*(r:ℝ)) := by
  rw [Nat.cast_pow, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA _

lemma threshold_of_real_budget {Y K : ℕ} {u : ℝ} (hY : 1 ≤ Y)
    (hcost : 1024*(K:ℝ) ≤ (Y:ℝ)^u) (hsmall : u*1028000 ≤ 1) : WigRay.threshold K ≤ Y := by
  have hA : ((1024*K:ℕ):ℝ) ≤ (Y:ℝ)^u := by exact_mod_cast hcost
  have hr := power_of_cost 1028000 hA
  have h : ((WigRay.threshold K:ℕ):ℝ) ≤ (Y:ℝ) := calc
    _ ≤ (Y:ℝ)^(u*(1028000:ℕ)) := hr
    _ ≤ (Y:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (by exact_mod_cast hsmall)
    _ = _ := Real.rpow_one _
  exact_mod_cast h

lemma peak_of_real_budget {Y K : ℕ} {u d : ℝ} (hY : 1 ≤ Y) (hK : 0 < K)
    (hcost : 1024*(K:ℝ) ≤ (Y:ℝ)^u) (hsmall : u*1028000 ≤ d) :
    (Y:ℝ)^(-d) ≤ 1/(WigRay.threshold K:ℝ) := by
  have hA : ((1024*K:ℕ):ℝ) ≤ (Y:ℝ)^u := by exact_mod_cast hcost
  have hr := power_of_cost 1028000 hA
  have hle : (WigRay.threshold K:ℝ) ≤ (Y:ℝ)^d := hr.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (by exact_mod_cast hsmall))
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
  exact one_div_le_one_div_of_le (show 0 < (WigRay.threshold K:ℝ) by unfold WigRay.threshold; positivity) hle

/-- Real power-budget form, with no eventuality or rate-selection callback. -/
theorem of_real_budget {Y K : ℕ} {S : Finset ℤ} {v : Wave} {u d : ℝ}
    (hK : 0 < K) (hY : 1 ≤ Y) (hcost : 1024*(K:ℝ) ≤ (Y:ℝ)^u)
    (hs : u*1028000 ≤ 1) (hd : u*1028000 ≤ d) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hbox : S ⊆ intBox (width Y)) (hrows : width Y ≤ K*S.card) (hr : LocalRays Y K v S) :
    ∃ a b : ℝ, (Y:ℝ)^(-d) ≤ ‖corr Y v a b‖ := by
  obtain ⟨a,b,h⟩ := of_local hK (threshold_of_real_budget hY hcost hs) hv hm hbox hrows hr
  exact ⟨a,b,(peak_of_real_budget hY hK hcost hd).trans h⟩

end E773.RayChirp
