import Submission.TokenJetAxes
import Submission.TokenWindow
import Submission.TokenRadiusRat

/-! The six-stage rational family produces a plane witness once the jet moments
and the base supports have the stated strict separation. -/

namespace TokenRationalFinish
open Filter TokenLabels
open scoped Topology BigOperators
noncomputable section

abbrev base (g : Color → ℂ) (i : Label) : ℂ :=
  TokenProduct.eval (assign i) (fun _ ↦ g)

abbrev mom (d : Token → Color → ℝ) (i : Label) : ℝ :=
  TokenProduct.jet (assign i) d

abbrev height (η lam : Color → ℝ) (d : Token → Color → ℝ) (j : Token) (l : Color) : ℝ :=
  (1 - 1 / η l) * (d j l)^2 - 2 * lam l * η l

/-- The common token radius comes from the exact Cayley-circle identity, while
strict exposure comes from the common first- and second-order charts. -/
theorem witness (n : ℂ) (g : Color → ℂ) (η lam : Color → ℝ)
    (x : ℝ → Token → Color → ℝ) (d : Token → Color → ℝ)
    (hn : n.re = 1) (hg : ∀ c, g c ≠ 0) (hη : ∀ c, η c ≠ 0)
    (hprofile : ∀ c, 1-(g c)⁻¹ = (η c:ℂ)*n) (hprod : ∏ c, g c = 1)
    (hx : ∀ j c, Tendsto (fun e ↦ x e j c) (𝓝[>] 0) (𝓝 (d j c)))
    (hcl : ∀ j, ∀ᶠ e in 𝓝[>] 0, ∏ c, TokenJet.factor n (η c) (lam c) e (x e j c) = 1)
    (hcross : ∀ i j, base g j ≠ base g i → ((base g j / base g i - 1)/n).re < 0)
    (hsep : ∀ i j, i ≠ j → mom (height η lam d) j - mom (height η lam d) i <
      (mom d j - mom d i)^2) : TokenFinish.HasWitness := by
  let G (e : ℝ) (j : Token) (l : Color) := g l * TokenJet.factor n (η l) (lam l) e (x e j l)
  apply TokenWindow.eventually_certificate (𝓝[>] (0:ℝ)) G (fun e l ↦ ‖g l-1‖ * |1-lam l*e^2|)
  · intro j
    filter_upwards [hcl j] with e he
    simp only [G, Finset.prod_mul_distrib, hprod, he, one_mul]
  · intro j l
    apply Eventually.of_forall
    intro e
    simpa only [G,TokenJet.factor,Erdos97.TokenRadiusRat.A,Complex.ofReal_mul] using
      Erdos97.TokenRadiusRat.norm_formula (g l) n (η l) (lam l) e (x e j l) (hg l) (hprofile l)
  · exact TokenJetAxes.exposed assign n g η lam x d hn hη hx
      (fun i ↦ TokenProduct.eval_ne_zero (assign i) (fun _ ↦ g) (fun _ l ↦ hg l))
      hcross (fun i j hij _ ↦ hsep i j hij)

end
end TokenRationalFinish
