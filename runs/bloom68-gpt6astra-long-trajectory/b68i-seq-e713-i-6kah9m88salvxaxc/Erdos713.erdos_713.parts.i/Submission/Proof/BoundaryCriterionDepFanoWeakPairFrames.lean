import Submission.Proof.BoundaryCriterionDepFanoWeakPairCounting
import Mathlib.Data.Fintype.CardEmbedding

/-! The actual R18 good-frame count: ordered incident triples minus the three
ordered multiple-pair charges. The falling-factorial lower bound is proved via
an explicit cubic tangent, not a continuous Jensen assertion for that polynomial. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure IncidentFrame (F : FrameData V) : Prop where
  uv : F.u ≠ F.v
  uw : F.u ≠ F.w
  vw : F.v ≠ F.w
  u_inc : G.Adj F.ell F.u
  v_inc : G.Adj F.ell F.v
  w_inc : G.Adj F.ell F.w

abbrev AllFrame := {F : FrameData V // IncidentFrame G F}

lemma frameData_ext {F H : FrameData V} (he : F.ell = H.ell)
    (hu : F.u = H.u) (hv : F.v = H.v) (hw : F.w = H.w) : F = H := by
  cases F; cases H
  simp_all

/-- The exact ordered falling-factorial count of all incident frames. -/
theorem allFrame_card : Fintype.card (AllFrame G) =
    ∑ v : V, G.degree v * (G.degree v - 1) * (G.degree v - 2) := by
  let B := Σ v : V, Fin 3 ↪ G.neighborSet v
  let f : AllFrame G → B := fun F => ⟨F.val.ell,
    { toFun := fun i => ⟨![F.val.u,F.val.v,F.val.w] i,by
        fin_cases i
        · exact F.property.u_inc
        · exact F.property.v_inc
        · exact F.property.w_inc⟩
      inj' := by
        intro i j h
        have h' := congrArg Subtype.val h
        have huv := F.property.uv
        have huw := F.property.uw
        have hvw := F.property.vw
        fin_cases i <;> fin_cases j <;> simp_all }⟩
  let g : B → AllFrame G := fun b =>
    ⟨⟨b.1,(b.2 0).val,(b.2 1).val,(b.2 2).val⟩,
      ⟨(fun h => (by decide : (0 : Fin 3) ≠ 1) (b.2.injective (Subtype.ext h))),
       (fun h => (by decide : (0 : Fin 3) ≠ 2) (b.2.injective (Subtype.ext h))),
       (fun h => (by decide : (1 : Fin 3) ≠ 2) (b.2.injective (Subtype.ext h))),
       (b.2 0).property,(b.2 1).property,(b.2 2).property⟩⟩
  have hgf : Function.LeftInverse g f := fun _ => rfl
  have hfg : Function.RightInverse g f := by
    rintro ⟨b,e⟩
    dsimp only [f,g]
    apply congrArg (fun e : Fin 3 ↪ G.neighborSet b => (⟨b,e⟩ : B))
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hgf.injective,hfg.surjective⟩)
  simpa only [B,Fintype.card_sigma,Fintype.card_embedding_eq,Fintype.card_fin,
    SimpleGraph.card_neighborSet_eq_degree,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.sub_zero,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using he

private lemma bad_uv_le {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card {F : FrameData V // IncidentFrame G F ∧ ¬ UniqueCommon G F.u F.v} ≤ Z G * D := by
  apply multiple_one_neighbor_bound G hd (fun F => F.val.u) (fun F => F.val.v)
    (fun F => F.val.ell) (fun F => F.val.w)
  · exact fun F => F.property.1.uv
  · intro F
    have h := F.property.2
    rw [uniqueCommon_iff] at h
    omega
  · exact fun F => F.property.1.u_inc.symm
  · exact fun F => F.property.1.v_inc.symm
  · exact fun F => F.property.1.w_inc
  · intro a b hu hv he hw
    exact Subtype.ext (frameData_ext he hu hv hw)

private lemma bad_uw_le {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card {F : FrameData V // IncidentFrame G F ∧ ¬ UniqueCommon G F.u F.w} ≤ Z G * D := by
  apply multiple_one_neighbor_bound G hd (fun F => F.val.u) (fun F => F.val.w)
    (fun F => F.val.ell) (fun F => F.val.v)
  · exact fun F => F.property.1.uw
  · intro F
    have h := F.property.2
    rw [uniqueCommon_iff] at h
    omega
  · exact fun F => F.property.1.u_inc.symm
  · exact fun F => F.property.1.w_inc.symm
  · exact fun F => F.property.1.v_inc
  · intro a b hu hw he hv
    exact Subtype.ext (frameData_ext he hu hv hw)

private lemma bad_vw_le {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card {F : FrameData V // IncidentFrame G F ∧ ¬ UniqueCommon G F.v F.w} ≤ Z G * D := by
  apply multiple_one_neighbor_bound G hd (fun F => F.val.v) (fun F => F.val.w)
    (fun F => F.val.ell) (fun F => F.val.u)
  · exact fun F => F.property.1.vw
  · intro F
    have h := F.property.2
    rw [uniqueCommon_iff] at h
    omega
  · exact fun F => F.property.1.v_inc.symm
  · exact fun F => F.property.1.w_inc.symm
  · exact fun F => F.property.1.u_inc
  · intro a b hv hw he hu
    exact Subtype.ext (frameData_ext he hu hv hw)

/-- Three position pairs, with their ordering already in Z. No extra factor two. -/
theorem good_frame_loss {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (AllFrame G) ≤ frameCount G + 3*D*Z G := by
  let P₁ := fun F : FrameData V => IncidentFrame G F ∧ ¬ UniqueCommon G F.u F.v
  let P₂ := fun F : FrameData V => IncidentFrame G F ∧ ¬ UniqueCommon G F.u F.w
  let P₃ := fun F : FrameData V => IncidentFrame G F ∧ ¬ UniqueCommon G F.v F.w
  have cover (F : FrameData V) (hF : IncidentFrame G F) :
      GoodFrame G F ∨ P₁ F ∨ P₂ F ∨ P₃ F := by
    by_cases huv : UniqueCommon G F.u F.v
    · by_cases huw : UniqueCommon G F.u F.w
      · by_cases hvw : UniqueCommon G F.v F.w
        · exact Or.inl ⟨hF.uv,hF.uw,hF.vw,hF.u_inc,hF.v_inc,hF.w_inc,huv,huw,hvw⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hF,hvw⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hF,huw⟩))
    · exact Or.inr (Or.inl ⟨hF,huv⟩)
  have hc := Fintype.card_subtype_mono _ _ cover
  have ho := Fintype.card_subtype_or (GoodFrame G) (fun F => P₁ F ∨ P₂ F ∨ P₃ F)
  have ho' := Fintype.card_subtype_or P₁ (fun F => P₂ F ∨ P₃ F)
  have ho'' := Fintype.card_subtype_or P₂ P₃
  have h₁ := bad_uv_le G hd
  have h₂ := bad_uw_le G hd
  have h₃ := bad_vw_le G hd
  dsimp only [P₁,P₂,P₃] at hc ho ho' ho''
  change Fintype.card {F : FrameData V // IncidentFrame G F} ≤
    Fintype.card {F : FrameData V // GoodFrame G F} + 3*D*Z G
  nlinarith

/-- A supporting-line inequality for the falling factorial, valid at every
natural degree, including 0 and 1. -/
lemma falling_three_tangent (d : ℕ) {a : ℝ} (ha : 2 ≤ a) :
    (a-2)^3+3*(a-2)^2*((d : ℝ)-a) ≤ ((d*(d-1)*(d-2) : ℕ) : ℝ) := by
  by_cases hd : 2 ≤ d
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h := mul_nonneg (sq_nonneg ((d : ℝ)-a))
      (show 0 ≤ (d : ℝ)-2+2*(a-2) by linarith)
    have he : ((d*(d-1)*(d-2) : ℕ) : ℝ) = (d : ℝ)*((d : ℝ)-1)*((d : ℝ)-2) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_sub hd]
      rfl
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show (0 : ℝ) ≤ 3*(d : ℝ)-4 by linarith)]
  · interval_cases d <;> norm_num at * <;> nlinarith [sq_nonneg (a-2)]

/-- All incident frames have the cubic lower bound at any lower average degree
at least two. This has no H2 or C4 assumption. -/
theorem allFrame_lower {a : ℝ} (ha : 2 ≤ a)
    (havg : (Fintype.card V : ℝ)*a ≤ ∑ v : V, (G.degree v : ℝ)) :
    (Fintype.card V : ℝ)*(a-2)^3 ≤ (Fintype.card (AllFrame G) : ℝ) := by
  have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => falling_three_tangent (G.degree v) ha)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum,← allFrame_card] at h
  push_cast at h
  have hpos := mul_nonneg (show 0 ≤ 3*(a-2)^2 by positivity) (sub_nonneg.mpr havg)
  nlinarith

/-- The actual R18 count has at least q^5/2 good frames after the specified
isolation, from W's density and Xi hypotheses alone. -/
theorem trimmed_frame_lower (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    p.q^5/2 ≤ (frameCount (trimmed G p) : ℝ) := by
  obtain ⟨ha,_,_,_,hz⟩ := trimmed_bounds G p he hXi
  have hscale : (4/5)*p.q ≤ (1-3*p.τ)*p.q-2 := by
    have ht := mul_le_mul_of_nonneg_right p.small p.q_pos.le
    linarith [p.two_le_tau_mul_q]
  have ha2 : 2 ≤ (1-3*p.τ)*p.q := by
    have hq := p.q_pos
    linarith
  have hl := allFrame_lower (trimmed G p) ha2 (show (Fintype.card V : ℝ)*((1-3*p.τ)*p.q) ≤ _ by
    rw [← p.q_sq]
    nlinarith [ha])
  have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4/5) p.q_pos.le) hscale 3
  have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg p.q)
  rw [← p.q_sq] at hl
  have hL : (64/125)*p.q^5 ≤ (Fintype.card (AllFrame (trimmed G p)) : ℝ) := by nlinarith
  have hZ : (Z (trimmed G p) : ℝ) ≤ (1/4000)*p.q^4 := by
    have h := mul_le_mul_of_nonneg_right p.cube_le (pow_nonneg p.q_pos.le 4)
    nlinarith
  have hD := p.order_le_eleven_tenths
  have hprod := mul_le_mul hD hZ (Nat.cast_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11/10) p.q_pos.le)
  have hbad : 3*(p.order : ℝ)*(Z (trimmed G p) : ℝ) ≤ (33/40000)*p.q^5 := by nlinarith
  have hcount : (Fintype.card (AllFrame (trimmed G p)) : ℝ) ≤
      (frameCount (trimmed G p) : ℝ) + 3*(p.order : ℝ)*(Z (trimmed G p) : ℝ) := by
    exact_mod_cast good_frame_loss (trimmed G p) (trimmed_degree_order G p)
  nlinarith [pow_pos p.q_pos 5]

lemma trimmed_frame_pos (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) : 0 < frameCount (trimmed G p) := by
  have h := trimmed_frame_lower G p he hXi
  have hp := pow_pos p.q_pos 5
  exact_mod_cast (show (0 : ℝ) < frameCount (trimmed G p) by linarith)

end BoundaryCriterionDepFanoWeakPair
