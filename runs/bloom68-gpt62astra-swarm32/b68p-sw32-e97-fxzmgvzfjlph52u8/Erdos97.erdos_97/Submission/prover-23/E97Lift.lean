import Submission.E97Interface
/-! # Exact realization of transverse two-circle intersections

Use the radical axis to eliminate the vertical variable; the local solution then follows from
the ordinary quadratic formula. No implicit function theorem is needed. -/

open Filter Topology
namespace E97D

noncomputable def geomZ (t x H : ℝ) : ℂ := ⟨1+t^2*(H-x^2/2), t*x⟩

/-- Choose a simple root of a continuously varying quadratic near a given root. -/
private theorem sqrt_root {a b c : ℝ → ℝ} (ha : ContinuousAt a 0)
    (hb : ContinuousAt b 0) (hc : ContinuousAt c 0) {x₀ : ℝ}
    (ha0 : a 0 ≠ 0) (h0 : a 0 * x₀^2 + b 0*x₀ + c 0 = 0)
    (htr : 2*a 0*x₀+b 0 ≠ 0) :
    ∃ x : ℝ → ℝ, ContinuousAt x 0 ∧ x 0=x₀ ∧ ∀ᶠ t in 𝓝 (0:ℝ), a t*(x t)^2 + b t*(x t)+c t=0 := by
  let d : ℝ → ℝ := fun t ↦ (b t)^2-4*(a t)*(c t)
  have hd : ContinuousAt d 0 := by dsimp [d]; fun_prop
  have hsq : d 0 = (2*a 0*x₀+b 0)^2 := by dsimp [d]; linear_combination -4*a 0 * h0
  have hpos : 0 < d 0 := hsq.symm ▸ sq_pos_of_ne_zero htr
  let s : ℝ := if 0 ≤ 2*a 0*x₀+b 0 then 1 else -1
  have hs : s^2=1 := by simp only [s];split <;> norm_num
  have hstart : s * Real.sqrt (d 0) = 2*a 0*x₀+b 0 := by
    rw [hsq, Real.sqrt_sq_eq_abs]; unfold s; split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  let x : ℝ → ℝ := fun t ↦ (-b t + s * Real.sqrt (d t))/(2*a t)
  refine ⟨x, ?_, ?_, ?_⟩
  · dsimp [x]; fun_prop (disch := exact mul_ne_zero two_ne_zero ha0)
  · dsimp [x]; rw [hstart]; field_simp; ring
  · filter_upwards [hd (lt_mem_nhds hpos), ha.eventually_ne ha0] with t ht hta
    have hbnd := Real.sq_sqrt (show 0 ≤ d t from ht.le)
    have hroot : (s*Real.sqrt (d t))^2 = (b t)^2-4*(a t)*(c t) := by rw [mul_pow,hs,one_mul,hbnd]
    dsimp [x]
    field_simp [hta]
    nlinarith only [hroot]

/-- Two circle quadrics with common radial part `x²+t²y²` reduce to one quadratic by
subtracting an appropriate multiple of their equations. -/
private theorem pair_quad {μ a a' : ℝ} {b b' g g' : ℝ → ℝ}
    (hb : ContinuousAt b 0) (hb' : ContinuousAt b' 0) (hg : ContinuousAt g 0)
    (hg' : ContinuousAt g' 0) {x₀ y₀ : ℝ}
    (h₁ : x₀^2+a*x₀+b 0*y₀+g 0=0) (h₂ : μ*x₀^2+a'*x₀+b' 0*y₀+g' 0=0)
    (hN : b' 0 - μ * b 0 ≠ 0)
    (hD : (2*x₀+a)*(b' 0 - μ*b 0) - b 0*(a'-μ*a) ≠ 0) :
    ∃ x y : ℝ → ℝ, ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ x 0=x₀ ∧ y 0=y₀ ∧
      ∀ᶠ t in 𝓝 (0:ℝ),
        ((x t)^2+t^2*(y t)^2)+a*(x t)+b t*(y t)+g t=0 ∧
        μ*((x t)^2+t^2*(y t)^2)+a'*(x t)+b' t*(y t)+g' t=0 := by
  let N : ℝ→ℝ := fun t ↦ b' t - μ * b t
  have hN' : ContinuousAt N 0 := by dsimp [N]; fun_prop
  let u : ℝ→ℝ := fun t ↦ -(a'-μ*a)/N t
  let v : ℝ→ℝ := fun t ↦ -(g' t - μ*g t)/N t
  have hu : ContinuousAt u 0 := by dsimp [u]; fun_prop (disch := exact hN)
  have hv : ContinuousAt v 0 := by dsimp [v]; fun_prop (disch := exact hN)
  have hxy : u 0*x₀ + v 0 = y₀ := by
    dsimp [u,v,N];field_simp [hN];linear_combination -h₂ + μ*h₁
  let A : ℝ → ℝ := fun t ↦ 1+t^2*(u t)^2
  let B : ℝ → ℝ := fun t ↦ a + b t * u t + 2*t^2*u t*v t
  let C : ℝ → ℝ := fun t ↦ g t + b t * v t + t^2*(v t)^2
  have hbase : A 0*x₀^2+B 0*x₀+C 0=0 := by
    dsimp [A,B,C];ring_nf at hxy h₁ ⊢; linear_combination h₁ + b 0*hxy
  have htrans : 2*(A 0)*x₀ + B 0 ≠ 0 := by
    intro h; apply hD
    have hu0 : (b' 0-μ*b 0)*u 0 + (a'-μ*a)=0 := by
      dsimp [u,N];field_simp [hN];ring
    simp [A,B] at h
    linear_combination (b' 0-μ*b 0)*h-b 0*hu0
  obtain ⟨x,hx,hx₀,hfx⟩ := sqrt_root (a:=A) (b:=B) (c:=C) (by dsimp [A];fun_prop) (by dsimp [B];fun_prop)
    (by dsimp [C];fun_prop) (by simp [A]) hbase htrans
  let y : ℝ → ℝ := fun t ↦ u t*x t+v t
  refine ⟨x,y,hx,by dsimp[y];fun_prop,hx₀,by dsimp[y];rwa [hx₀],?_⟩
  filter_upwards [hfx,hN'.eventually_ne hN] with t ht htn
  have hyc : (a'-μ*a)*x t + N t * y t + (g' t-μ*g t)=0 := by
    dsimp [y,u,v]; field_simp [htn]; ring
  have hfst : ((x t)^2+t^2*(y t)^2)+a*(x t)+b t*(y t)+g t=0 := by
    dsimp [y]; dsimp [A,B,C] at ht; linear_combination ht
  refine ⟨hfst,?_⟩
  dsimp [N] at hyc; linear_combination μ*hfst+hyc

/-- Convert one transverse parabolic incidence into exact favorite distances. -/
theorem lift_edge {n : ℕ} (m:Model n) (i:Fin n) (s:Fin 4) :
    ∃ (x H:ℝ→ℝ), ContinuousAt x 0 ∧ ContinuousAt H 0 ∧
      x 0 = m.x (fil i s) ∧ H 0 = m.H (fil i s) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Complex.normSq (geomZ t (x t) (H t) + (m.c:ℂ)*geomZ t (m.x (anc i)) (m.H (anc i)))
        = (1+m.c)^2 + 2*(1+m.c)*t^2*(m.V i + m.c*m.H (anc i)) ∧
        Complex.normSq (geomZ t (x t) (H t) + (m.c:ℂ)*geomZ t (m.x (anc (m.dst i s))) (m.H (anc (m.dst i s))))
        = (1+m.c)^2*Complex.normSq (geomZ t (x t) (H t)) := by
  let c := m.c
  let X := m.x (anc i)
  let Y := m.x (anc (m.dst i s))
  let U := m.H (anc i)
  let U' := m.H (anc (m.dst i s))
  let V := m.V i
  let x₀ := m.x (fil i s)
  let H₀ := m.H (fil i s)
  let y₀ := H₀-x₀^2/2
  let k := 1+c
  have hc : 0<c := m.hc
  have hk : 0<k := by dsimp[k];linarith
  let b : ℝ→ℝ := fun t ↦ 2*k+2*t^2*c*(U-X^2/2)
  let b' : ℝ→ℝ := fun t ↦ 2*k-2*k^2+2*t^2*c*(U'-Y^2/2)
  let g : ℝ→ℝ := fun t ↦ (c*X)^2 + 2*k*c*(U-X^2/2)+t^2*(c*(U-X^2/2))^2-2*k*(V+c*U)
  let g' : ℝ→ℝ := fun t ↦ (c*Y)^2 + 2*k*c*(U'-Y^2/2)+t^2*(c*(U'-Y^2/2))^2
  let a := 2*c*X
  let a' := 2*c*Y
  let μ := 1-k^2
  have hD : H₀ = V+c/(2*k)*(x₀-X)^2 := m.direct i s
  have hI : H₀=U' - 1/(2*k)*(x₀-Y)^2 := m.inverse i s
  field_simp [hk.ne'] at hD hI
  have h1 : x₀^2+a*x₀+b 0*y₀+g 0=0 := by
    dsimp [y₀,a,b,g]; dsimp [k] at hD ⊢; linear_combination hD
  have h2 : μ*x₀^2+a'*x₀+b' 0*y₀+g' 0=0 := by
    dsimp [y₀,μ,a',b',g']; dsimp [k] at hI ⊢;linear_combination -c*hI
  have hN : b' 0-μ*b 0≠0 := by
    have he : b' 0-μ*b 0=2*c*k^2 := by dsimp [b',b,μ,k];ring
    rw [he];positivity
  have ht : c*(x₀-X)+(x₀-Y)≠0 := m.transv i s
  have hdet : (2*x₀+a)*(b' 0-μ*b 0)-b 0*(a'-μ*a)≠0 := by
    have he : (2*x₀+a)*(b' 0-μ*b 0)-b 0*(a'-μ*a) = 4*c*k*(c*(x₀-X)+(x₀-Y)) := by
      dsimp [a,b,a',b',μ,k];ring
    rw [he]; exact mul_ne_zero (by positivity) ht
  obtain ⟨x,y,hx,hy,hx₀,hy₀,ht⟩ := pair_quad (b:=b) (b':=b') (g:=g) (g':=g')
    (by dsimp [b];fun_prop) (by dsimp [b'];fun_prop) (by dsimp [g];fun_prop) (by dsimp [g'];fun_prop) h1 h2 hN hdet
  let H : ℝ→ℝ := fun t ↦ y t+(x t)^2/2
  refine ⟨x,H,hx,by dsimp[H];fun_prop,hx₀,?_,?_⟩
  · dsimp [H];rw [hx₀,hy₀];dsimp[y₀,H₀,x₀];ring
  · filter_upwards [ht] with t h
    obtain ⟨hh1,hh2⟩ := h
    change Complex.normSq (geomZ t (x t) (H t)+(c:ℂ)*geomZ t X U) = k^2+2*k*t^2*(V+c*U) ∧
      Complex.normSq (geomZ t (x t) (H t)+(c:ℂ)*geomZ t Y U')=k^2*Complex.normSq (geomZ t (x t) (H t))
    dsimp only [a,b,g,μ,a',b',g',k] at hh1 hh2
    simp only [Complex.normSq_apply,geomZ, Complex.add_re, Complex.add_im,Complex.mul_re,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,add_zero,H,k]
    constructor
    · linear_combination t^2*hh1
    · linear_combination t^2*hh2

end E97D
