import Submission.TuranLower.Indicator
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Schwartz–Zippel for an extension-field specialization and a general
finite coefficient-index type, stated as a uniform finite average. -/

namespace TuranLower
open MvPolynomial Finset Fintype
open scoped BigOperators Classical

theorem zero_mean_le {k E σ : Type} [Field k] [Field E] [Algebra k E] [Fintype E] [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ k} (hP : P ≠ 0) :
    (𝔼 c : σ → E, bit (aeval c P = 0)) ≤ P.totalDegree / (card E : ℝ) := by
  classical
  let e := Fintype.equivFin σ
  let Q := MvPolynomial.map (algebraMap k E) (rename e P)
  have hn' : rename e P ≠ 0 := by simpa using (rename_injective e e.injective).ne hP
  have hn : Q ≠ 0 := by simpa [Q] using (MvPolynomial.map_injective (algebraMap k E) (algebraMap k E).injective).ne hn'
  have hdeg : Q.totalDegree ≤ P.totalDegree :=
    (show Q.totalDegree ≤ (rename e P).totalDegree from Finset.sup_mono (support_map_subset ..)).trans
      (totalDegree_rename_le e P)
  let dom := e.arrowCongr (Equiv.refl E)
  have hav : (𝔼 c : σ → E, bit (aeval c P = 0)) = (𝔼 y, bit (eval y Q = 0)) := by
    apply Fintype.expect_equiv dom
    intro c
    have hc : (dom c) ∘ e = c := by funext i; simp [dom]
    simp only [Q, eval_map, eval₂_rename, hc, aeval_def]
  rw [hav, Fintype.expect_eq_sum_div_card]
  have hs := schwartz_zippel_totalDegree hn (univ : Finset E)
  simp only [Fintype.piFinset_univ, card_univ] at hs
  have hcnt := (div_le_div_iff₀ (by positivity) (by positivity)).mp hs
  simp only [bit, sum_boole, card_fun, Fintype.card_fin, Nat.cast_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : #({z : Fin (card σ) → E | eval z Q = 0} : Finset _) * card E ≤ Q.totalDegree * card E ^ card σ := by
    exact_mod_cast hcnt
  exact_mod_cast hh.trans (Nat.mul_le_mul_right _ hdeg)

end TuranLower
