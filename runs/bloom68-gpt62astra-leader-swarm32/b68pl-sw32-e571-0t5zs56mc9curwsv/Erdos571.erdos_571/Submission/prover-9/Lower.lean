import Submission.LowerPowerFree
import Submission.UltraPolynomial
import Submission.LowerEnd

/-! # Lower bound for powers of an arbitrary finite rooted template.

Fix a simple graph with independent root set `R`, `a` unrooted vertices and
`b ≥ a > 0` edges. Every sufficiently large rooted power has extremal number
`Ω(n^(2-a/b))`. Algebraic dependence in an ultraproduct of binary extension
fields and exact counts in the graphs of polynomial functions suffice. -/

open SimpleGraph Filter Asymptotics Fintype Erdos571.Ultra
namespace Erdos571.Lower
variable {R I : Type} [Fintype R] [Fintype I]
theorem power_lower {a b : ℕ} (T : SimpleGraph (R ⊕ I)) [Fintype T.edgeSet]
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) (ha : card I = a) (hb : card T.edgeSet = b)
    (ha0 : 0 < a) (hab : a ≤ b) :
    ∀ᶠ t : ℕ in atTop, (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n ↦ (extremalNumber n (Rooted.power T (Fin t)) : ℝ)) := by
  classical
  let B := Fin b
  let Z := Fin (b-a)
  let W := Fin a
  let E := Fin (card B * card R + 1) × T.edgeSet
  have eqv : (Z ⊕ W) ≃ B := Fintype.equivOfCardEq (by simp [Z,W,B]; omega)
  have ex : ∃ t : ℕ, ∀ᶠ k : ℕ in atTop, ∃ f : Op (GaloisField 2 (k+1)) B Z W,
      (Rooted.power T (Fin t)).Free (funcGraph f) := by
    apply eventual_free_of_generic (E := E) (Rooted.power T) (fun {J J'} g {u v} h ↦ (Rooted.powerMapHom T g).map_adj h)
    intro K hK hP hU
    let : Algebra (ZMod 2) K := ZMod.algebra K 2
    obtain ⟨c,hc⟩ := exists_independent_of_uncountable (ZMod 2) K (W × Mon E (B ⊕ Z))
    exact ⟨c,power_free_polyFunc_of_uncountable T hR (Fintype.card_pos_iff.mp (ha ▸ ha0))
      (by simpa [W] using ha) (by simpa [B] using hb) eqv c hc⟩
  obtain ⟨s,hs⟩ := ex
  filter_upwards [eventually_ge_atTop s] with t ht
  apply (extremal_lower_of_polyHosts _ a b hab (lt_of_lt_of_le ha0 hab) hs).trans
  apply isBigO_of_le
  intro n
  simp only [Real.norm_natCast]
  exact_mod_cast IsContained.extremalNumber_le
    (n := n) (show Rooted.power T (Fin s) ⊑ Rooted.power T (Fin t) from ⟨Rooted.powerMapCopy T (Fin.castLEEmb ht)⟩)
end Erdos571.Lower
