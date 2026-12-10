import Submission.Proof66.Work66.Demands
import Submission.Proof66.Work66.Exponents

/-! Ready-to-use centered and sparse tail estimates for representation requests. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open MeasureTheory Set Real
open scoped E66
namespace E66.Demands
variable {κ : Type*} {S : κ → Type*} {E : Type*}
variable (A : Demands κ S E) [Fintype E] [DecidableEq κ]
variable [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] (p : κ → Set.Icc (0:ℝ) 1)

/-- Two-sided goodness when the contribution from a single early cell is bounded. -/
theorem centered (hsep : Disjoint A.rows A.cols) {d b T ε : ℝ}
    (hb : 0 < b) (hbd : b ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hmean : A.mean (pointMass (S := S) p) ≤ 2*T)
    (hr : ∀ k ∈ A.rows, ∀ z ω, A.rowCount k z ω ≤ d)
    (hc : ∀ k ∈ A.cols, ∀ v, A.colWeight (pointMass (S := S) p) k v ≤ b) :
    (stateLaw S p).real {ω | ε*T ≤ |A.count ω - A.mean (pointMass (S := S) p)|} ≤
      4 * exp (-(ε^2 * T)/(64*d)) := by
  have hd : 0 < d := hb.trans_le hbd
  have hμ : 0 ≤ A.mean (pointMass (S := S) p) := by
    apply Finset.sum_nonneg
    exact fun e _ ↦ mul_nonneg (div_nonneg (p _).2.1 (Nat.cast_nonneg _))
      (div_nonneg (p _).2.1 (Nat.cast_nonneg _))
  have hUp := (A.upper p hsep (M := A.mean (pointMass (S := S) p) + ε*T/2) (K := A.mean (pointMass (S := S) p) + ε*T)
    hd hb hr hc (show 0 ≤ ε/16 by positivity) (show 0 ≤ ε/16 by positivity)).trans
    (Erdos66.ProbTail.twoStageUpper hμ hmean he he' hb hbd)
  have hLo := (A.lower p hsep (M := A.mean (pointMass (S := S) p) - ε*T/2) (K := A.mean (pointMass (S := S) p) - ε*T)
    hd hb hr hc (show -(ε/16) ≤ 0 by linarith) (show -(ε/16) ≤ 0 by linarith)).trans
    (Erdos66.ProbTail.twoStageLower hμ hmean he he' hb hbd)
  let μ := A.mean (pointMass (S := S) p)
  have hset : {ω | ε*T ≤ |A.count ω - μ|} ⊆
      {ω | μ + ε*T ≤ A.count ω} ∪ {ω | A.count ω ≤ μ - ε*T} := by
    intro ω h
    have h' : ε*T ≤ |A.count ω - μ| := h
    rcases le_abs.1 h' with h | h
    · exact Or.inl (by dsimp; linarith)
    · exact Or.inr (by dsimp; linarith)
  exact ((measureReal_mono (μ := stateLaw S p) hset).trans (measureReal_union_le _ _)).trans
    ((add_le_add hUp hLo).trans (by linarith))

/-- A very sparse family is exponentially unlikely to contain `ε*T` selected pairs. -/
theorem sparse (hsep : Disjoint A.rows A.cols) {d b T ε β : ℝ}
    (hT : 0 < T) (hmean : A.mean (pointMass (S := S) p) ≤ β^2*T) (hβ : 0 < β) (he : 0 < ε) (he' : ε ≤ 1)
    (hsmall : β ≤ ε^2) (hl : 4 ≤ log (1/β)) (hb : 0 < b) (hd : 0 < d) (hscale : ε*b ≤ β*d)
    (hr : ∀ k ∈ A.rows, ∀ z ω, A.rowCount k z ω ≤ d)
    (hc : ∀ k ∈ A.cols, ∀ v, A.colWeight (pointMass (S := S) p) k v ≤ b) :
    (stateLaw S p).real {ω | ε*T ≤ A.count ω} ≤
      2 * exp (-(ε*T*log (ε/β^2))/(8*d)) := by
  have hlt : 0 ≤ log (ε/β) := log_nonneg <|
    (le_div_iff₀ hβ).mpr (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')])
  exact (A.upper p hsep (M := β*T) (K := ε*T) hd hb hr hc hlt (by linarith : 0 ≤ log (1/β))).trans <|
    Erdos66.ProbTail.twoStageSparse hT hmean hβ he he' hsmall hl hb hd hscale

theorem sparse_exp_four (hsep : Disjoint A.rows A.cols) {d b T ε β : ℝ}
    (hT : 1 ≤ T) (hmean : A.mean (pointMass (S := S) p) ≤ β^2*T) (hβ : 0 < β) (he : 0 < ε) (he' : ε ≤ 1)
    (hsmall : β ≤ ε^2) (hl : 4 ≤ log (1/β)) (hb : 0 < b) (hd : 0 < d) (hscale : ε*b ≤ β*d)
    (hgain : 40*d ≤ ε*log (ε/β^2)) (hr : ∀ k ∈ A.rows, ∀ z ω, A.rowCount k z ω ≤ d)
    (hc : ∀ k ∈ A.cols, ∀ v, A.colWeight (pointMass (S := S) p) k v ≤ b) :
    (stateLaw S p).real {ω | ε*T ≤ A.count ω} ≤ exp (-(4*T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  refine (A.sparse p hsep hT0 hmean hβ he he' hsmall hl hb hd hscale hr hc).trans ?_
  have h1 : -(ε*T*log (ε/β^2))/(8*d) ≤ -(5*T) := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hgain hT0.le])
  have h2 : 2 ≤ exp T := by linarith [Real.add_one_le_exp T]
  calc 2 * exp (-(ε*T*log (ε/β^2))/(8*d)) ≤ exp T * exp (-(5*T)) := by gcongr
       _ = _ := by rw [← exp_add]; congr 1; ring

/-- When conditional first moments are already small without any further exceptional set,
only the per-row cap `d` enters, and no per-column cap is needed. -/
theorem tiny (hsep : Disjoint A.rows A.cols) {d K M : ℝ} (hd : 0 < d) (hm : 0 < M) (hk : M < K)
    (hr : ∀ k ∈ A.rows, ∀ z ω, A.rowCount k z ω ≤ d)
    (hc : ∀ ω : ∀ k, Option (S k), ∑ k ∈ A.cols, A.colWeight (pointMass (S := S) p) k (ω k) ≤ M) :
    (stateLaw S p).real {ω | K ≤ A.count ω} ≤ exp ((-K*(log (K/M)-1))/d) := by
  refine (A.upper_det p hsep hd hr hc (Real.log_nonneg ((le_div_iff₀ hm).mpr (by simpa using hk.le)))).trans ?_
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (Erdos66.ProbTail.sparseExponent hm le_rfl hk) hd.le)

end E66.Demands
