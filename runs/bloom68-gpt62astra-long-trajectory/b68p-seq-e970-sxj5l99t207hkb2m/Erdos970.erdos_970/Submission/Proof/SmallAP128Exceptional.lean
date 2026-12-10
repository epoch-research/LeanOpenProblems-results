import Submission.Proof.SmallAP128Complex
import Submission.Proof.SmallAP128Four

/-! At most one exceptional character for the *whole harmonic prime profile* at
one (possibly varying and non-squarefree) modulus. Smallness is measured only
at 1; no statement about the existence or distribution of a complex zero. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter
open scoped Classical Topology
noncomputable section

def exceptional {q : ℕ} [NeZero q] : Finset (DirichletCharacter ℂ q) :=
  univ.filter fun χ => χ ≠ 1 ∧ ‖χ.LFunction 1‖ < 1/(2*(1000+log q)^22)

theorem exceptional_spec {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ∈exceptional) :
    χ≠1 ∧ χ^2=1 ∧ ‖χ.LFunction 1‖<1/(2*(1000+log q)^22) := by
  obtain ⟨_,nt,sm⟩ := mem_filter.mp h
  exact ⟨nt,not_not.mp (fun nr => sm.not_ge (nonreal_L_lower χ nr)),sm⟩

/-- Two distinct nonprincipal quadratic characters cannot both be small at 1.
The threshold is uniform at a single modulus, not a fixed-q compactness argument. -/
theorem exceptional_unique {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}
    (hc : χ∈exceptional) (hd : ψ∈exceptional) : χ=ψ := by
  obtain ⟨cnt,cq,cs⟩ := exceptional_spec hc; obtain ⟨dnt,dq,ds⟩ := exceptional_spec hd
  by_contra diff
  have cdp : χ*ψ≠1 := by
    intro eqn; apply diff
    calc χ = χ*(ψ*ψ) := by rw [←sq,dq,mul_one]
         _ = ψ := by rw [←mul_assoc,eqn,one_mul]
  let A := 1000+log (q:ℝ); have Al : 1000≤A := by dsimp [A]; linarith only [log_natCast_nonneg q]
  have Ap : 0<A := by linarith
  have A1 : 1≤A := by linarith
  let h : ℝ := 1/A^28
  have hp : 0<h := by dsimp [h]; positivity
  have small (c : DirichletCharacter ℂ q) (nt : c≠1) (sm : ‖c.LFunction 1‖ < 1/(2*A^22)) : ‖c.LFunction (1+(h:ℂ))‖ ≤ 1/A^22 := by
    have s := tiny_shift c nt; change ‖c.LFunction (1+ (h:ℂ))-c.LFunction 1‖ ≤ 1/(2*A^22) at s
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add s sm.le).trans_eq (by field_simp; ring))
  have c := small χ cnt cs; have d := small ψ dnt ds
  have z := right_absolute_cap (1:DirichletCharacter ℂ q) (by linarith : 1<1+h)
  have t := right_nonprincipal_cap (χ*ψ) cdp (by linarith : 1<1+h)
  have p := quadratic_product χ ψ cq dq (by linarith : 1<1+h)
  push_cast at p z t; simp only [norm_mul] at p
  rw [show 1+h-1=h by ring,show 1/h=A^28 by simp [h]] at z
  have b₀ : ‖(1:DirichletCharacter ℂ q).LFunction (1+(h:ℂ))‖ ≤ 2*A^28 := z.trans (by linarith only [one_le_pow₀ (n:=28) A1])
  have b₂ : ‖(χ*ψ).LFunction (1+(h:ℂ))‖ ≤ A := t.trans (by dsimp [A]; linarith)
  have no : 1 ≤ (2*A^28)*(1/A^22)*(1/A^22)*A := p.trans (by gcongr)
  field_simp at no
  linarith only [no,Al,le_self_pow₀ A1 (by decide : 15≠0)]

theorem exceptional_card (q : ℕ) [NeZero q] : (exceptional (q:=q)).card ≤ 1 :=
  card_le_one.mpr fun _ h₁ _ h₂ => exceptional_unique h₁ h₂

/-- All other nonprincipal twists have a polylog-of-modulus bound **for all cutoffs**. -/
theorem ordinary_twist_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nt : χ≠1) (ne : χ∉exceptional) (X : ℕ) :
    ‖primeTwist χ X‖ ≤ powerCost+16*(1000+log q)^24 := by
  let A := 1000+log (q:ℝ); have Ap : 0<A := by dsimp [A]; positivity
  have lb : 1/(2*A^22) ≤ ‖χ.LFunction 1‖ := le_of_not_gt (fun bad => ne (mem_filter.mpr ⟨mem_univ _,nt,bad⟩))
  have hn : conductorLog q≤A := by dsimp [A,conductorLog]; linarith
  apply (primeTwist_bound χ nt X).trans; gcongr 1
  calc _ ≤ (8*A^2)/(1/(2*A^22)) := div_le_div₀ (by positivity) (by gcongr; linarith only [conductorLog_ge q]) (by positivity) lb
       _ = _ := by dsimp only [A]; field_simp; ring

end
end Erdos970.Research.SmallAP128
