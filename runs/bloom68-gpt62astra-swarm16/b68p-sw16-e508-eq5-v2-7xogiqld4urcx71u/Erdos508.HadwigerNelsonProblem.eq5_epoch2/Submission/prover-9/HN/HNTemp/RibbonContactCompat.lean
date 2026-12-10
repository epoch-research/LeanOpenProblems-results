import Submission.HN.HNTemp.Contacts7
import Submission.HN.HNTemp.RibbonBase

/-! # Exact identifications of the contact curves with f88's ribbon charts
The first argument of `O` and `I` is the narrow angle, just as in `HNRibbon.arc β`.
The rotations, strict metric tests, and cutoff lemmas are already in `HNTemp.Contacts7`. -/
namespace Erdos508.Contact

theorem E_eq_cis (t : ℝ) : E t = HNRibbon.cis t := by
  apply Complex.ext <;> simp [E]

theorem R_eq_cis : R = HNRibbon.cis (Real.pi / 3) := by
  apply Complex.ext <;> simp [R, Real.cos_pi_div_three, Real.sin_pi_div_three]

theorem S_eq_cis : S = HNRibbon.cis (-(Real.pi / 3)) := by
  apply Complex.ext <;> simp [S, R, Real.cos_pi_div_three, Real.sin_pi_div_three]

theorem O_eq_arc (s t : ℝ) : O s t = HNRibbon.arc (Real.pi / 3) s t := by
  simp only [O, R_eq_cis, S_eq_cis, E_eq_cis, HNRibbon.arc, HNRibbon.cis_add]

theorem I_eq_arc (s t : ℝ) : I s t = HNRibbon.arc (-(Real.pi / 3)) s t := by
  simp only [I, R_eq_cis, S_eq_cis, E_eq_cis, HNRibbon.arc, HNRibbon.cis_add, neg_neg]

/-- Function equalities for rewriting the curve argument of `HNRibbon.ArcsNear`. -/
theorem O_eq_arc_fun : O = HNRibbon.arc (Real.pi / 3) := funext fun s => funext (O_eq_arc s)
theorem I_eq_arc_fun : I = HNRibbon.arc (-(Real.pi / 3)) := funext fun s => funext (I_eq_arc s)

end Erdos508.Contact
