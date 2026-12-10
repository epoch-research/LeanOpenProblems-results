import Submission.P773HeavyImage
import Submission.P773KernelBounds
import Submission.P773NativeRigidity

/-! # Large normalized prime-pair form gives native quartet rigidity

Count distinct Gaussian labels *before* any angular sector or chart change.
First use only the shell's multiplicity-two and uniform raw-entry bounds.
At the last step invoke the significant-quartet inverse with the enlarged
parameter `K^20`. No conclusions about the common quadratic carrier. -/
namespace P773NativeHeavy
open Finset P773Kernel P773KernelBounds
noncomputable section

/-- Works for both flags, any bounded plane functions, and even before fixing
`N=P^32`. Each retained point comes from the actual off-diagonal support. -/
theorem law_heavy {P N : ℕ} {K : ℝ} {S : Finset G} (hK : 0<K) (hP : 0<P) (hPN : P≤N)
    (shell : Shell P S) (hrich : (P:ℝ)≤K*S.card) (flag : Bool) (F H : PFn)
    (unit : ∀ z w, ‖F z‖*‖H w‖ ≤ 1) (hsig : 1/K ≤ ‖law P N S flag F H‖) :
    ∃ B ⊆ S.offDiag.image (fun p => beta p.1 p.2), B ⊆ P773PivotGrid.box (4*(P:ℝ)) ∧
      (P:ℝ)^2/(1600*K^3) ≤ B.card ∧ ∀ b ∈ B, 1/(2*K) ≤ ‖raw P N flag b F H‖ := by
  classical
  let π (p : G×G) := beta p.1 p.2
  let v (b : G) := raw P N flag b F H
  have avg : 1/K ≤ ‖(∑ p ∈ S.offDiag, v (π p))/(S.card:ℂ)^2‖ := by
    rw [P773HeavyImage.sum_offDiag]; exact hsig
  have hc : S.offDiag.card ≤ S.card^2 := by rw [offDiag_card, sq]; omega
  have hu (x : G×G) (hx : x ∈ S.offDiag) : ‖v (π x)‖ ≤ 400 := by
    obtain ⟨hp,ht,_⟩ := mem_offDiag.mp hx
    simpa only [mul_one] using raw_shell_le shell hP hPN hp ht flag F H unit
  obtain ⟨B,hB,den,hits⟩ := P773HeavyImage.many_distinct S.offDiag π v hK (by norm_num : (0:ℝ) ≤ 400)
    hc hrich (card_beta_fiber_le_two shell) hu avg
  refine ⟨B,hB,?_,(div_le_iff₀ (by positivity)).mpr (by rw [mul_comm (B.card:ℝ)]; norm_num at den; exact den),hits⟩
  intro b hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (hB hb)
  obtain ⟨hπ,hτ,_⟩ := mem_offDiag.mp hp
  apply P773PivotGrid.mem_box_of_norm_le
  rw [P773PivotGrid.length_eq_sqrt]
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  change (num (beta p.1 p.2):ℝ) ≤ (4*(P:ℝ))^2
  calc _ ≤ 16*(P:ℝ)^2 := by exact_mod_cast shell.num_beta_le hπ hτ
       _ = _ := by ring

/-- Both bounds use the same loss. Boundedness is needed only on the root
interval; `form` itself performs the crops. -/
theorem form_heavy {P N : ℕ} {K : ℝ} {S : Finset G} (hK : 2≤K) (hP : 0<P) (hPN : P≤N)
    (shell : Shell P S) (hrich : (P:ℝ)≤K*S.card) (flag : Bool) {f g u w : SFn}
    (hf : BoundedOnRoots N f 1) (hg : BoundedOnRoots N g 1)
    (hu : BoundedOnRoots N u 1) (hw : BoundedOnRoots N w 1)
    (hsig : 1/K ≤ ‖form P N S flag f g u w‖) :
    ∃ B ⊆ P773PivotGrid.box (4*(P:ℝ)), (P:ℝ)^2/K^20 ≤ B.card ∧
      ∀ b ∈ B, 1/K^20 ≤ ‖raw P N flag b (tensor N f g) (tensor N u w)‖ := by
  have hk : 0<K := by linarith
  obtain ⟨B,_,hb,hc,hh⟩ := law_heavy hk hP hPN shell hrich flag _ _ (fun z v => by
    simpa only [one_mul] using mul_le_mul (norm_tensor_le hf hg z) (norm_tensor_le hu hw v)
      (norm_nonneg _) (show (0:ℝ) ≤ 1*1 by norm_num)) hsig
  have h1 : 1≤K := by linarith
  have hC : 1600*K^3 ≤ K^20 := calc
    _ ≤ K^17*K^3 := mul_le_mul_of_nonneg_right ((by norm_num : (1600:ℝ) ≤ 2^17).trans
      (pow_le_pow_left₀ (by norm_num) hK 17)) (by positivity)
    _ = _ := (pow_add K 17 3).symm
  have h2 : 2*K≤K^20 := (mul_le_mul_of_nonneg_right hK hk.le).trans
    ((sq K).ge.trans (pow_le_pow_right₀ h1 (by decide : 2≤20)))
  exact ⟨B,hb,(div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hC).trans hc,
    fun b hx => (one_div_le_one_div_of_le (by positivity) h2).trans (hh b hx)⟩

open P773NativeRigidity

/-- A *single significant averaged entry* of the actual chirp form forces
all seven lifts in `Rigid`; no density or size assumption on a set of β is
left over. The lower bound on the number of distinct β is `law_heavy`. -/
theorem form_rigid {P N : ℕ} {K : ℝ} {S : Finset G} (hK : 2≤K) (hp : K^120000000≤(P:ℝ))
    (hN : N=P^32) (shell : Shell P S) (hrich : (P:ℝ)≤K*S.card)
    (t₁ t₂ t₃ t₄ h₁ h₂ h₃ h₄ : ℝ)
    (hsig : 1/K ≤ ‖form P N S false (chirp t₁ h₁) (chirp t₂ h₂) (chirp t₃ h₃) (chirp t₄ h₄)‖) :
    Rigid (K^120000000) (N:ℝ) ⟨t₁,t₂,t₃,t₄⟩ ⟨h₁,h₂,h₃,h₄⟩ := by
  have hk : 0<K := by linarith
  have hP : 0<P := by exact_mod_cast (pow_pos hk 120000000).trans_le hp
  have hPN : P≤N := hN ▸ Nat.le_self_pow (by decide : 32≠0) P
  have hu (s h : ℝ) : BoundedOnRoots N (chirp s h) 1 := fun x _ => by simp [chirp]
  obtain ⟨B,hB,hc,hh⟩ := form_heavy hK hP hPN shell hrich false (hu t₁ h₁) (hu t₂ h₂) (hu t₃ h₃) (hu t₄ h₄) hsig
  have hk' := hK.trans (le_self_pow₀ (show 1≤K by linarith) (by decide : 20≠0))
  have hp' : (K^20)^6000000≤(P:ℝ) := by simpa only [←pow_mul, Nat.reduceMul] using hp
  simpa only [←pow_mul, Nat.reduceMul] using
    native_raw_quartet_inverse hk' hp' hN t₁ t₂ t₃ t₄ h₁ h₂ h₃ h₄ B hB hc hh

end
end P773NativeHeavy
