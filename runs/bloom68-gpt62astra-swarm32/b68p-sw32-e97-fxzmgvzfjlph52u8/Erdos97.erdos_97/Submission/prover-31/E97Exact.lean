import Submission.E97Factor
import Submission.IFT12

/-! An exact lift of the parabolic model by the implicit function theorem. -/

open Filter Topology

namespace E97D

set_option maxHeartbeats 800000 in
theorem lift_edge {n} (m : Model n) (i : Fin n) (s : Fin 4) :
    ∃ (x H : ℝ → ℝ), ContinuousAt x 0 ∧ ContinuousAt H 0 ∧
    x 0 = m.x (fil i s) ∧ H 0 = m.H (fil i s) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), Complex.normSq (liftPoint t (x t) (H t) + (m.c:ℂ)*liftPoint t (m.x (anc i)) (m.H (anc i))) = (1+m.c)^2 + 2*(1+m.c)*t^2*(m.V i + m.c*m.H (anc i)) ∧
    Complex.normSq (liftPoint t (x t) (H t) + (m.c:ℂ)*liftPoint t (m.x (anc (m.dst i s))) (m.H (anc (m.dst i s)))) = (1+m.c)^2*Complex.normSq (liftPoint t (x t) (H t)) := by
  let c := m.c
  let k := 1+c
  let A := m.x (anc i)
  let B := m.x (anc (m.dst i s))
  let U := m.H (anc i)
  let W := m.H (anc (m.dst i s))
  let V := m.V i
  let x₀ := m.x (fil i s)
  let h₀ := m.H (fil i s)
  let γ := 2*k
  have hc : c ≠ 0 := m.hc.ne'
  have hk : 0 < k := by dsimp [k,c]; linarith [m.hc]
  have hg : γ ≠ 0 := by dsimp [γ]; positivity
  let u : ℝ → ℝ → ℝ := fun x y => y-x^2/2
  let F : ℝ × ℝ × ℝ → ℝ × ℝ := fun (t,x,y) =>
    (γ*(y-V)-c*(x-A)^2+t^2*(u x y+c*u A U)^2,
     -(γ*c)*(y-W)-c*(x-B)^2+t^2*((u x y+c*u B W)^2-k^2*(u x y)^2))
  have Fs : ∀ z : ℝ × ℝ, F (0,z) =
      (γ*(z.2 - V - (c/γ)*(z.1-A)^2), -(γ*c)*(z.2-W+(1/γ)*(z.1-B)^2)) := by
    rintro ⟨v,w⟩
    dsimp [F]; ext <;> field_simp [hg] <;> ring
  have Fz : F (0,x₀,h₀) = 0 := by
    rw [Fs (x₀,h₀)]; change (_,_) = ((0:ℝ), (0:ℝ))
    have h1 : h₀ = V + (c/γ)*(x₀-A)^2 := m.direct i s
    have h2 : h₀ = W - (1/γ)*(x₀-B)^2 := m.inverse i s
    ext
    · rw [h1]; ring
    · rw [h2]; ring
  obtain ⟨Z,hZ,hZ0,hZF⟩ := implicit_parabolas γ (-(γ*c)) V W A B (c/γ) (1/γ) x₀ h₀ hg
    (neg_ne_zero.mpr (mul_ne_zero hg hc)) (F:=F) (by dsimp [F,u]; fun_prop) Fz Fs
    (by intro h; apply m.transv i s; change c*(x₀-A)+(x₀-B)=0; field_simp [hg] at h; linarith)
  refine ⟨fun t => (Z t).1,fun t => (Z t).2,hZ.fst,hZ.snd,congrArg Prod.fst hZ0,congrArg Prod.snd hZ0,?_⟩
  filter_upwards [hZF] with t ht
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.snd ht
  dsimp [F,u,γ,k] at h1 h2
  change Complex.normSq (liftPoint t (Z t).1 (Z t).2 + (c:ℂ)*liftPoint t A U) =
    (1+c)^2+2*(1+c)*t^2*(V+c*U) ∧
      Complex.normSq (liftPoint t (Z t).1 (Z t).2 + (c:ℂ)*liftPoint t B W) =
    (1+c)^2*Complex.normSq (liftPoint t (Z t).1 (Z t).2)
  simp only [Complex.normSq_apply, Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,liftPoint]
  constructor
  · linear_combination t^2*h1
  · linear_combination t^2*h2

/-- Exact circle-incidence factors, at arbitrarily small positive scales. -/
theorem factor_exists {n : ℕ} (m : Model n) {eps : ℝ} (he : 0 < eps) :
    Nonempty (Factor n m.c m.dst eps) :=
  factor_exists_of_lift m he (lift_edge m)

end E97D
