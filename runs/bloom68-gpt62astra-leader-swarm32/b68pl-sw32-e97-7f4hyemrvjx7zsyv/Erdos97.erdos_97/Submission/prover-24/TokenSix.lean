import Submission.Macro30
import Submission.TokenJet
import Submission.TokenRational
import Submission.TokenHighRat

/-! Exact rational circle closure for the six stages of one token. -/
noncomputable section

namespace TokenSix
open Complex Filter Topology

/-- Characteristic parameter of each circle. -/
def ηf (k : ℝ) (i : Fin 6) : ℝ := (1 - TokenMacro.curv k i)⁻¹

/-- Second-order correction of the two low-stage radii. -/
def lamf (k D : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 ∨ i = 3 then k * D / (4 * ηf k i) else 0

theorem curv_if (k : ℝ) (i : Fin 6) :
    TokenMacro.curv k i = if i=0 ∨ i=3 then k else (1-k)/2 := by
  fin_cases i <;> rfl

theorem eta_pos {k : ℝ} (hk : 0 < k) (h1 : k < 1) (i : Fin 6) : 0 < ηf k i :=
  inv_pos.mpr (sub_pos.mpr (TokenMacro.curv_lt_one hk h1 i))

theorem one_sub_inv_eta (k : ℝ) (i : Fin 6) : 1-1/ηf k i = TokenMacro.curv k i := by
  simp [ηf]

theorem two_lam_eta {k D : ℝ} (hk : 0 < k) (h1 : k < 1) (i : Fin 6) :
    2 * lamf k D i * ηf k i = if i=0 ∨ i=3 then k*D/2 else 0 := by
  by_cases h : i=0 ∨ i=3
  · simp only [lamf, if_pos h]
    field_simp [(eta_pos hk h1 i).ne']; ring
  · simp [lamf,h]

theorem profile {k : ℝ} (hk : 0 < k) (h1 : k < 1) (i : Fin 6) :
    1-(TokenMacro.ratio k i)⁻¹ = (ηf k i : ℂ) * TokenMacro.normal k := by
  simpa only [ηf,one_div] using TokenMacro.profile hk h1 i

private theorem high_eq (η : ℝ) (n : ℂ) (d e : ℝ) :
    TokenHighRat.factor η n d e = TokenJet.factor n η 0 e d := by
  simp [TokenHighRat.factor, TokenJet.factor, mul_assoc]

private theorem low_eq (η lam e x : ℝ) (n : ℂ) :
    Tok9.lowFac n η lam e x = TokenJet.factor n η lam e x := by
  rfl

/-- Given the leading displacements with zero sum and prescribed curvature energy,
resolve the two low stages continuously so that all six normalized factors multiply to one. -/
theorem sixStages {k D : ℝ} (hk : 0 < k) (h1 : k < 1) (d : Fin 6 → ℝ)
    (hs : ∑ i, d i = 0) (hE : ∑ i, TokenMacro.curv k i * (d i)^2 = k * D)
    (h3 : d 3 < d 0) :
    ∃ x : ℝ → Fin 6 → ℝ,
      (∀ i, Tendsto (fun e => x e i) (𝓝[>] 0) (𝓝 (d i))) ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0,
        (∏ i, TokenJet.factor (TokenMacro.normal k) (ηf k i) (lamf k D i) e (x e i)) = 1 := by
  let n := TokenMacro.normal k
  let s := TokenMacro.slope k
  let η : ℝ := (1-k)⁻¹
  let K : ℝ := (1-k)/2
  let θ : ℝ := (1-K)⁻¹
  let lam : ℝ := k*D/(4*η)
  let b : Fin 4 → ℝ := ![d 1, d 2, d 4, d 5]
  let S : ℝ := ∑ i, b i
  let Q : ℝ := ∑ i, (b i)^2
  have heta : 0 < η := inv_pos.mpr (sub_pos.mpr h1)
  have hK : K < 1 := by dsimp [K]; linarith
  have htheta : 0 < θ := inv_pos.mpr (sub_pos.mpr hK)
  have hkη : 1 - 1 / η = k := by simp [η]
  have hKθ : 1 - K = 1 / θ := by simp [θ]
  have hS : S = -(d 0) - d 3 := by
    rw [Fin.sum_univ_six] at hs
    change (∑ i, b i) = _
    rw [Fin.sum_univ_four]
    change d 1 + d 2 + d 4 + d 5 = _
    linarith
  have hDQ : k * (d 0 ^ 2 + d 3 ^ 2) + K*Q = k*D := by
    rw [Fin.sum_univ_six] at hE
    change k*d 0^2+K*d 1^2+K*d 2^2+k*d 3^2+K*d 4^2+K*d 5^2 = _ at hE
    dsimp only [Q]
    rw [Fin.sum_univ_four]
    change k * (d 0 ^ 2 + d 3 ^ 2) + K * (d 1 ^ 2 + d 2 ^ 2 + d 4 ^ 2 + d 5 ^ 2) = _
    linear_combination hE
  have hΔ : 2*D-2*K*Q/(1-1/η)-S^2 = (d 0-d 3)^2 := by
    rw [hkη,hS]; field_simp [hk.ne']; linear_combination -2*hDQ
  have hpos : 0 < 2*D-2*K*Q/(1-1/η)-S^2 := hΔ ▸ sq_pos_of_pos (sub_pos.mpr h3)
  obtain ⟨B₂,hc,hrepr,hzero⟩ := TokenHighRat.expand Finset.univ θ n b htheta.ne'
  have hcoef : B₂ 0 = -n * ↑((1-K)*Q/2:ℝ) - n^2 * ↑((S^2-Q)/2:ℝ) := by
    change B₂ 0 = -n/(2*(θ:ℂ))*(Q:ℂ) - n^2/2*↑(S^2-Q:ℝ) at hzero
    have hθ : (θ:ℂ) ≠ 0 := by exact_mod_cast htheta.ne'
    rw [hzero,hKθ]; push_cast; field_simp [hθ]
  obtain ⟨x,y,hx,hy,hx0,hy0,hxy⟩ :=
    Tok9.lowClosure (s:=s) heta (hkη ▸ hk) hpos hc.continuousAt hcoef
  have hx0' : x 0 = d 0 := by rw [hx0,hΔ,Real.sqrt_sq (sub_nonneg.mpr h3.le),hS]; ring
  have hy0' : y 0 = d 3 := by rw [hy0,hΔ,Real.sqrt_sq (sub_nonneg.mpr h3.le),hS]; ring
  let z (e : ℝ) : Fin 6 → ℝ := ![x e, d 1, d 2, y e, d 4, d 5]
  have hz0 : z 0 = d := by
    funext i; fin_cases i <;> first | rfl | exact hx0' | exact hy0'
  have hz (i : Fin 6) : ContinuousAt (fun e => z e i) 0 := by
    fin_cases i <;> first | exact hx | exact hy | exact continuousAt_const
  refine ⟨z, ?_, ?_⟩
  · intro i
    have hl := (hz i).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] 0 ≤ 𝓝 (0:ℝ))
    exact (congrFun hz0 i) ▸ hl
  · filter_upwards [hxy.filter_mono (nhdsWithin_le_nhds : 𝓝[>] 0 ≤ 𝓝 (0:ℝ))] with e he
    rw [hkη] at he
    calc
      _ = (∏ i, TokenHighRat.factor θ n (b i) e) * Tok9.lowFac n η lam e (x e) *
              Tok9.lowFac n η lam e (y e) := by
            rw [Fin.prod_univ_six,Fin.prod_univ_four]
            simp only [high_eq,low_eq]
            change TokenJet.factor n η lam e (x e) * TokenJet.factor n θ 0 e (d 1) *
                TokenJet.factor n θ 0 e (d 2) * TokenJet.factor n η lam e (y e) *
                TokenJet.factor n θ 0 e (d 4) * TokenJet.factor n θ 0 e (d 5) = _
            ac_rfl
      _ = 1 := by
            rw [hrepr]
            change (1 + (e:ℂ)*(I*n)*S + (e:ℂ)^2*B₂ e) * _ * _ = 1
            rw [← mul_assoc (e:ℂ) I n]
            exact he

end TokenSix
