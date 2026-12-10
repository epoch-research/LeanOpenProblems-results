import Submission.RawMass10
import Submission.PreContact19

/-! DeepBound19. -/


namespace Erdos101.DeepBound19

open TauCeti TauCeti.AlgebraicGeometry Finset Matrix
open CurvePlace9 LevelSample FFEnd9

variable {k F A E : Type*} [Field k] [Field F] [Algebra k F]

lemma eq_content {I : Type*} [Fintype I] [Nonempty I] (hF : IsFunctionField k F)
    (q : A → I → F) (m : A → Divisor k F)
    (hm : ∀ (p : Place k F) a, (m a).coeff p = -(DeepBall.box p.valuation (q a)).log) :
    m = fun a ↦ content hF (q a) := by
  funext a
  exact WeilDivisor.ext fun p ↦ (hm p a).trans (DeepStandard.content_coeff hF q p a).symm

lemma divCost_toNat_eq_err (hF : IsFunctionField k F) (m : A → Divisor k F) (u v : A) (g : Fˣ) :
    (ShortSwitch.divCost hF m u g v).toNat = HeightFork9.err hF m u v g := rfl

variable [Fintype A] [Nonempty A] [Fintype E]

open Classical in
noncomputable def chartMask {I : Type*} [Fintype I] [Nonempty I] (p : Place k F)
    (q : A → I → F) (M : Matrix I I F) (j : I) : Finset A :=
  univ.filter (fun a ↦ p.valuation ((M *ᵥ q a) j) = DeepBall.box p.valuation (M *ᵥ q a))

open Classical in
omit [Nonempty A] in
lemma mask_cap_iff {I : Type*} [Fintype I] [Nonempty I] [di : DecidableEq I]
    (q : A → I → F) (b u v : E → A) (C N : ℕ) :
    (∀ (p : Place k F) (G : (Matrix I I F)ˣ) j,
      C * (Levels.mixed b u v (chartMask p q G.val j)).card ≤ N) ↔
    (∀ (p : Place k F) G j, C * (Levels.mixed b u v (RawMass10.mask p q G j)).card ≤ N) := by
  have hd : di = (fun a b : I ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst di
  rfl

open Classical in
theorem upper {I : Type*} [Fintype I] [Nonempty I] [di : DecidableEq I] (hF : IsFunctionField k F)
    (L U H : ℕ) (q : A → I → F) (hq : ∀ a, q a ≠ 0)
    (hw : ∀ a a', a ≠ a' → HeightContact9.wedge (q a) (q a') ≠ 0)
    (m : A → Divisor k F)
    (hm : ∀ (p : Place k F) a, (m a).coeff p = -(DeepBall.box p.valuation (q a)).log)
    (hH : ∀ a, Divisor.degree (-(m a)) ≤ H)
    (T : Matrix (Fin 3) I F) (x y sc : A → F) (hsc : ∀ a, sc a ≠ 0)
    (mapX : ∀ a, T *ᵥ q a = sc a • ![x a, y a, 1])
    (b u v : E → A) (g : E → Fˣ) (h : E → F)
    (rel : ∀ e, q (u e) = (g e : F) • q (v e) + h e • q (b e))
    (hn : gate L U ≤ Fintype.card A) (sep₁ : ∀ e, b e ≠ u e) (sep₂ : ∀ e, b e ≠ v e)
    (re₁ : ∀ i j, (univ.filter (fun e ↦ b e = i ∧ u e = j)).card ≤ U)
    (re₂ : ∀ i j, (univ.filter (fun e ↦ b e = i ∧ v e = j)).card ≤ U)
    (rare : ∀ (p : Place k F) (G : (Matrix I I F)ˣ) j,
      gate L U * (Levels.mixed b u v (chartMask p q G.val j)).card ≤ (Fintype.card A)^2)
    (curve : ∀ f : MvPolynomial (Fin 2) F, f ≠ 0 → f.totalDegree ≤ 2 * deg L U →
      gate L U * (univ.filter (fun i ↦ MvPolynomial.eval ![x i, y i] f = 0)).card ≤ Fintype.card A) :
    L * (∑ e, (ShortSwitch.divCost hF m (u e) (g e) (v e)).toNat) ≤ H * (Fintype.card A)^2 := by
  have heq := eq_content hF q m hm
  have ht (a : A) : height hF (q a) ≤ H := by simpa only [height, heq, map_neg] using hH a
  rw [heq]
  exact RawMass10.uniform_raw hF L U H q hq hw ht T x y sc hsc (fun a j ↦ congrFun (mapX a) j)
    b u v g h rel hn sep₁ sep₂ re₁ re₂ ((mask_cap_iff q b u v _ _).mp rare) curve

section Arrows
variable {J : Type*} [DecidableEq A] {d : ℕ} [Nonempty (Fin d)]

open Classical in
theorem arrow_upper (hF : IsFunctionField k F) (S : Arrows F A E J d) (L U H : ℕ) (ld : Loads S U)
    (hH : ∀ a, height hF (S.x a) ≤ H)
    (T : Matrix (Fin 3) (Fin d) F) (x y sc : A → F) (hsc : ∀ a, sc a ≠ 0)
    (mapX : ∀ a, T *ᵥ S.x a = sc a • ![x a, y a, 1]) (hn : gate L U ≤ Fintype.card A)
    (rare : ∀ (p : Place k F) (G : (Matrix (Fin d) (Fin d) F)ˣ) j,
      gate L U * (Levels.mixed S.tag S.src S.tgt (chartMask p S.x G.val j)).card ≤ cap A)
    (curve : ∀ f : MvPolynomial (Fin 2) F, f ≠ 0 → f.totalDegree ≤ 2 * deg L U →
      gate L U * (univ.filter (fun i ↦ MvPolynomial.eval ![x i, y i] f = 0)).card ≤ Fintype.card A) :
    L * (∑ e, HeightFork9.err hF (fun a ↦ content hF (S.x a)) (S.src e) (S.tgt e) (S.g e)) ≤ H * cap A := by
  apply upper hF L U H S.x S.nonzero S.pairs _ (DeepStandard.content_coeff hF S.x)
    (fun a ↦ by simpa only [map_neg, height] using hH a) T x y sc hsc mapX
    S.tag S.src S.tgt S.g (fun e ↦ (S.c e : F)⁻¹) _ hn
    (fun e ↦ (S.sb e).symm) (fun e ↦ (S.tb e).symm) _ _ rare curve
  · intro e
    rw [S.rel e, inv_smul_smul₀ (S.c e).ne_zero]
    abel
  · intro i j
    simpa only [Prod.mk.injEq, and_comm] using ld.first (j, i)
  · intro i j
    simpa only [Prod.mk.injEq, and_comm] using ld.second (j, i)

open Classical in
theorem alternative_forbidden [DecidableEq E] [DecidableEq J]
    (hF : IsFunctionField k F) (p₀ : Place k F) (S : Arrows F A E J d)
    {W : Type*} [Fintype W] {I : W → Type*} [∀ w, Fintype (I w)] {B V U H R K D : ℕ}
    (loops : Loops (k := k) S W I B V) (ld : Loads S U) (redraw : Redraw hF S H R K D)
    (L : ℕ) (hL : preK B V U (genus k F + p₀.degree) R K D < L)
    (hH : ∀ a, height hF (S.x a) ≤ H)
    (T : Matrix (Fin 3) (Fin d) F) (x y sc : A → F) (hsc : ∀ a, sc a ≠ 0)
    (mapX : ∀ a, T *ᵥ S.x a = sc a • ![x a, y a, 1]) (hn : gate L U ≤ Fintype.card A)
    (rare : ∀ (p : Place k F) (G : (Matrix (Fin d) (Fin d) F)ˣ) j,
      gate L U * (Levels.mixed S.tag S.src S.tgt (chartMask p S.x G.val j)).card ≤ cap A)
    (curve : ∀ f : MvPolynomial (Fin 2) F, f ≠ 0 → f.totalDegree ≤ 2 * deg L U →
      gate L U * (univ.filter (fun i ↦ MvPolynomial.eval ![x i, y i] f = 0)).card ≤ Fintype.card A) : False :=
  precontact_forbidden hF p₀ S loops ld redraw (fun a ↦ content hF (S.x a))
    (arrow_upper hF S L U H ld hH T x y sc hsc mapX hn rare curve) hL

end Arrows
end Erdos101.DeepBound19
