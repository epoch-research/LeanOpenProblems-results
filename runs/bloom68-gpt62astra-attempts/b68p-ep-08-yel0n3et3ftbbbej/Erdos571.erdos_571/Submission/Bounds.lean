import Submission.DegreeExponent
import Submission.Obstruction
import Submission.ModelDensity

/-!
# A fixed forbidden graph and both asymptotic bounds

The polynomial obstruction fixes the power `t` once and for all. The finite-field
lower bound and the universal-in-`t` upper bound thus concern the same graph.
-/

open Filter SimpleGraph Asymptotics
namespace Erdos571

private theorem Template.isBipartite (P : Template) (t : ℕ) : (P.graph t).IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (P.col (P.forget v))) ?_⟩
  rintro _ _ ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    apply finTwoEquiv.symm.injective.ne <;> simp only [Template.forget_lift]
  · exact P.proper e
  · exact (P.proper e).symm

private def GoodCopy.toCopy {P : Template} {t : ℕ} {V : Type} {G : SimpleGraph V}
    (s : GoodCopy P t G) : (P.graph t).Copy G where
  toHom := ⟨s.f, by
    rintro x y ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact s.mapEdge i e
    · exact (s.mapEdge i e).symm⟩
  injective' := s.f.injective

private theorem bound_upper {P : Template} {t : ℕ} {β C : ℝ}
    (hC : 0 < C) (h : AtScale P t β C) (n : ℕ) :
    (extremalNumber n (P.graph t) : ℝ) ≤ C * (n:ℝ)^(1+β) := by
  have hc : 0 ≤ C * (n:ℝ)^(1+β) := by positivity
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by simpa using hc)).2
  intro G _ hfree
  by_contra! hd
  exact hfree ⟨(h G hd).some.toCopy⟩

/-- Convert a realizable degree exponent into the single graph statement,
transporting its vertex labels to `Fin`. -/
theorem extremal_of_degree {β : ℝ} (hβ : RealizesDegree β) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ)^(1+β)) := by
  classical
  obtain ⟨P,ha,hb,hab,hβ,hup⟩ := hβ
  obtain ⟨d,t,hd,ht,h,hh,cert⟩ := obstruction P ha hb
  obtain ⟨c,hc,lower⟩ := model_lower ha hb hd hab (P.graph t) h hh cert
  obtain ⟨C,hC,upper⟩ := hup t ht
  have hpow : 2 - (Fintype.card P.U : ℝ)/Fintype.card P.E = 1+β := by linarith only [hβ]
  rw [hpow] at lower
  let H := P.graph t
  let G := H.overFin rfl
  let e : H ≃g G := H.overFinIso rfl
  refine ⟨_, G, Colorable.of_hom e.symm.toHom (P.isBipartite t), ?_, ?_⟩
  · apply IsBigO.of_bound C
    apply Eventually.of_forall
    intro n
    have hn : 0 ≤ (n:ℝ)^(1+β) := by positivity
    simpa only [← extremalNumber_congr_right (n := n) e, Real.norm_eq_abs,
      abs_of_nonneg hn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n H))] using! bound_upper hC upper n
  · apply IsBigO.of_bound c⁻¹
    filter_upwards [lower] with n hl
    have hn : 0 ≤ (n:ℝ)^(1+β) := by positivity
    simp only [← extremalNumber_congr_right (n := n) e, Real.norm_eq_abs,
      abs_of_nonneg hn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n H))]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm c] using hl

end Erdos571
