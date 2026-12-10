import Submission.TokenCircle
import Submission.Macro30

open Filter Topology Complex
noncomputable section
namespace TokenLogStages

abbrev eta (k : ℝ) (l : Fin 6) : ℝ := 1/(1-TokenMacro.curv k l)
abbrev corr (k D : ℝ) (l : Fin 6) : ℝ := if l=0 ∨ l=3 then k*D/2 else 0

def v (l : Fin 6) : ℝ := if l=0 then 1 else if l=3 then -1 else 0

lemma curv_eta {k : ℝ} (_hk : 0 < k) (_hk' : k < 1) (l : Fin 6) :
    TokenCircle.curv (eta k l) = TokenMacro.curv k l := by
  unfold TokenCircle.curv eta; simp

abbrev radius (k D e : ℝ) (l : Fin 6) :=
  TokenCircle.radius (TokenMacro.ratio k l) (eta k l) (TokenMacro.slope k) (corr k D l) e

theorem stages (k D : ℝ) (d : Fin 6 → ℝ) (hk : 0<k) (hk' : k<1)
    (hd : ∑ i, d i = 0) (he : ∑ i, TokenMacro.curv k i*d i^2 = k*D) (hs : d 3 < d 0) :
    ∃ d' h' : ℝ → Fin 6 → ℝ,
      (∀ i, Tendsto (fun e => d' e i) (𝓝[>]0) (𝓝 (d i))) ∧
      (∀ i, Tendsto (fun e => h' e i) (𝓝[>]0) (𝓝 (TokenMacro.curv k i*d i^2 - corr k D i))) ∧
      ∀ᶠ e in 𝓝[>]0, (∏ i, (TokenMacro.ratio k i * Complex.exp (TokenCircle.expo (TokenMacro.slope k) e (d' e i) (h' e i)))) = 1 ∧
        ∀ i, ‖TokenMacro.ratio k i * Complex.exp (TokenCircle.expo (TokenMacro.slope k) e (d' e i) (h' e i)) - 1‖ = radius k D e i := by
  let g := TokenMacro.ratio k
  have hphase (i:Fin 6) : (g i)⁻¹ = ((1-eta k i:ℝ):ℂ)+((eta k i * TokenMacro.slope k : ℝ):ℂ)*I := by
    rw [show g i=TokenMacro.ratio k i from rfl,TokenMacro.profile_inv hk hk' i]; push_cast; ring
  have hv : ∑ i, v i=0 := by simp (config:={decide:=true}) [Fin.sum_univ_six,v]
  have hC : ∑ i, corr k D i = k*D := by simp (config:={decide:=true}) [Fin.sum_univ_six,corr]
  have hE : (∑ i,(TokenCircle.curv (eta k i)*d i^2-corr k D i)) = 0 := by simp only [curv_eta hk hk',Finset.sum_sub_distrib,he,hC,sub_self]
  have hsimple : 0< ∑ i, TokenCircle.curv (eta k i)*d i*v i := by
    simp only [curv_eta hk hk',Fin.sum_univ_six]
    simp (config:={decide:=true}) [v,TokenMacro.curv]
    nlinarith [mul_lt_mul_of_pos_left hs hk]
  obtain ⟨d',h',hd',hh',hw⟩ := TokenCircle.realize g _ (eta k) (corr k D) d v (TokenMacro.one_lt_eta hk hk') (TokenMacro.ratio_ne k) hphase (TokenMacro.prod_ratio k) hd hv hE hsimple
  refine ⟨d',h',hd',by simpa only [curv_eta hk hk'] using hh',?_⟩
  exact hw.mono fun e h => ⟨h.1, fun i => (h.2 i).2⟩

end TokenLogStages
