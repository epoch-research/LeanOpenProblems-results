import Submission.Proof.BoundaryCriterionDepFanoWeakPairHoleCharges

/-! Padding and filtered-pencil losses. In particular the rejected-pencil sum
is exactly the ordered weighted multiple-pair count Z. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256
set_option maxHeartbeats 0

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev BadPencil (ell u : V) := {r : V // G.Adj r u ∧ r ≠ ell ∧ ¬ UniqueCommon G r ell}
def pencilLoss (ell u : V) : ℕ := Fintype.card (BadPencil G ell u)
abbrev Incidence := Σ ell : V, G.neighborSet ell

/-- Partition an actual neighbor pencil into the filtered pencil, the rejected
multiple meets, and the infinity line itself. -/
theorem pencil_card_identity (F : Frame G) (x : V) (hx : G.Adj F.ell x) :
    Fintype.card {r // F.Pencil x r} + pencilLoss G F.ell x + 1 = G.degree x := by
  let A := ({r // F.Pencil x r} ⊕ BadPencil G F.ell x) ⊕ Unit
  let f : A → G.neighborSet x
    | .inl (.inl r) => ⟨r.val,r.property.inc.symm⟩
    | .inl (.inr r) => ⟨r.val,r.property.1.symm⟩
    | .inr _ => ⟨F.ell,hx.symm⟩
  let g : G.neighborSet x → A := fun r =>
    if he : r.val = F.ell then .inr () else
    if hu : UniqueCommon G r.val F.ell then
      .inl (.inl ⟨r.val,r.property.symm,he,hu⟩)
    else .inl (.inr ⟨r.val,r.property.symm,he,hu⟩)
  have hgf : Function.LeftInverse g f := by
    rintro ((r | r) | u)
    · simp only [g,f,dif_neg r.property.ne_ell,dif_pos r.property.unique]
    · simp only [g,f,dif_neg r.property.2.1,dif_neg r.property.2.2]
    · cases u; simp [g,f]
  have hfg : Function.RightInverse g f := by
    intro r
    by_cases he : r.val = F.ell
    · simp only [g,dif_pos he,f]
      exact Subtype.ext he.symm
    · by_cases hu : UniqueCommon G r.val F.ell
      · simp only [g,dif_neg he,dif_pos hu,f]
      · simp only [g,dif_neg he,dif_neg hu,f]
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨hgf.injective,hfg.surjective⟩)
  simpa only [A,Fintype.card_sum,Fintype.card_unit,SimpleGraph.card_neighborSet_eq_degree,
    pencilLoss] using h

/-- Exact incidence-weighted loss: choose the ordered multiple pair (r,ell)
and its common point u. This includes all multiple common neighbors. -/
theorem pencilLoss_sum : (∑ i : Incidence G, pencilLoss G i.1 i.2.val) = Z G := by
  let A := Σ i : Incidence G, BadPencil G i.1 i.2.val
  let f : A → MultipleWitness G := fun a =>
    ⟨⟨⟨(a.2.val,a.1.1),a.2.property.2.1⟩,multiple_of_not_unique G a.2.property.2.2⟩,
      a.1.2.val,a.2.property.1,a.1.2.property⟩
  let g : MultipleWitness G → A := fun z =>
    ⟨⟨z.1.val.val.2,⟨z.2.val,z.2.property.2⟩⟩,
      z.1.val.val.1,z.2.property.1,z.1.val.property,by
        intro h
        have hh := (uniqueCommon_iff G _ _).mp h
        change codegree G z.1.val.val.1 z.1.val.val.2 ≤ 1 at hh
        have hz := z.1.property
        omega⟩
  have h := Fintype.card_congr (show A ≃ MultipleWitness G from
    ⟨f,g,fun _ => rfl,fun _ => rfl⟩)
  rw [multipleWitness_card] at h
  simpa only [A,Fintype.card_sigma,pencilLoss] using h

lemma sum_precompose_le {A B : Type*} [Fintype A] [Fintype B]
    (e : A → B) (hi : Function.Injective e) (w : B → ℕ) :
    (∑ a : A, w (e a)) ≤ ∑ b : B, w b := by
  classical
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Swapping the first two ordered directions preserves the actual good-frame
predicate, and is used only to express the symmetric column charge. -/
def swapUV : Frame G ≃ Frame G where
  toFun := fun F => ⟨⟨F.ell,F.v,F.u,F.w⟩,
    ⟨F.property.uv.symm,F.property.vw,F.property.uw,F.property.v_inc,F.property.u_inc,
      F.property.w_inc,F.property.uv_one.symm,F.property.vw_one,F.property.uw_one⟩⟩
  invFun := fun F => ⟨⟨F.ell,F.v,F.u,F.w⟩,
    ⟨F.property.uv.symm,F.property.vw,F.property.uw,F.property.v_inc,F.property.u_inc,
      F.property.w_inc,F.property.uv_one.symm,F.property.vw_one,F.property.uw_one⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- For fixed u, expose ell through u and the two remaining directions on ell. -/
theorem frame_vertex_weight {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (w : V → ℕ) :
    (∑ F : Frame G, w F.u) ≤ D^3 * ∑ v : V, w v := by
  let enc : Frame G → V × (Fin D × Fin D × Fin D) := fun F =>
    (F.u,neighborLabels G hd F.u ⟨F.ell,F.property.u_inc.symm⟩,
      neighborLabels G hd F.ell ⟨F.v,F.property.v_inc⟩,
      neighborLabels G hd F.ell ⟨F.w,F.property.w_inc⟩)
  have hi : Function.Injective enc := by
    intro a b h
    have hu := congrArg Prod.fst h
    have he := neighborLabels_inj G hd hu a.property.u_inc.symm b.property.u_inc.symm
      (congrArg (fun z => z.2.1) h)
    have hv := neighborLabels_inj G hd he a.property.v_inc b.property.v_inc
      (congrArg (fun z => z.2.2.1) h)
    have hw := neighborLabels_inj G hd he a.property.w_inc b.property.w_inc
      (congrArg (fun z => z.2.2.2) h)
    exact Subtype.ext (frameData_ext he hu hv hw)
  have h := sum_precompose_le enc hi (fun z => w z.1)
  simpa only [enc,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using h

lemma frame_vertex_weight_v {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (w : V → ℕ) :
    (∑ F : Frame G, w F.v) ≤ D^3 * ∑ v : V, w v := by
  have he := Fintype.sum_equiv (swapUV G) (fun F : Frame G => w F.v) (fun F : Frame G => w F.u)
    (fun _ => rfl)
  rw [he]
  exact frame_vertex_weight G hd w

/-- For fixed (ell,u), only two genuine neighbor coordinates remain. -/
theorem frame_pencil_loss {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    (∑ F : Frame G, pencilLoss G F.ell F.u) ≤ D^2 * Z G := by
  let enc : Frame G → Incidence G × (Fin D × Fin D) := fun F =>
    (⟨F.ell,⟨F.u,F.property.u_inc⟩⟩,
      neighborLabels G hd F.ell ⟨F.v,F.property.v_inc⟩,
      neighborLabels G hd F.ell ⟨F.w,F.property.w_inc⟩)
  have hi : Function.Injective enc := by
    intro a b h
    have he := congrArg (fun z : Incidence G × (Fin D × Fin D) => z.1.1) h
    have hu := congrArg (fun z : Incidence G × (Fin D × Fin D) => z.1.2.val) h
    have hv := neighborLabels_inj G hd he a.property.v_inc b.property.v_inc (congrArg (fun z => z.2.1) h)
    have hw := neighborLabels_inj G hd he a.property.w_inc b.property.w_inc (congrArg (fun z => z.2.2) h)
    exact Subtype.ext (frameData_ext he hu hv hw)
  have h := sum_precompose_le enc hi (fun z => pencilLoss G z.1.1 z.1.2.val)
  simpa only [enc,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum,pencilLoss_sum,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using h

lemma frame_pencil_loss_v {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    (∑ F : Frame G, pencilLoss G F.ell F.v) ≤ D^2 * Z G := by
  have he := Fintype.sum_equiv (swapUV G) (fun F : Frame G => pencilLoss G F.ell F.v)
    (fun F : Frame G => pencilLoss G F.ell F.u) (fun _ => rfl)
  rw [he]
  exact frame_pencil_loss G hd

/-- Framewise missing padding, before any real-cell failure is counted. -/
lemma padding_frame {m : ℕ} (hd : ∀ v, G.degree v ≤ m) (F : Frame G) :
    m^2 - Fintype.card F.Row*Fintype.card F.Col ≤
      m*((m+1-G.degree F.u)+pencilLoss G F.ell F.u +
         (m+1-G.degree F.v)+pencilLoss G F.ell F.v) := by
  have hr := pencil_card_identity G F F.u F.property.u_inc
  have hc := pencil_card_identity G F F.v F.property.v_inc
  have hrd := F.pencil_card_le_degree F.u
  have hcd := F.pencil_card_le_degree F.v
  change Fintype.card F.Row + pencilLoss G F.ell F.u + 1 = G.degree F.u at hr
  change Fintype.card F.Col + pencilLoss G F.ell F.v + 1 = G.degree F.v at hc
  have hru := hd F.u
  have hcv := hd F.v
  have hr' : Fintype.card F.Row + (m+1-G.degree F.u) + pencilLoss G F.ell F.u = m := by omega
  have hc' : Fintype.card F.Col + (m+1-G.degree F.v) + pencilLoss G F.ell F.v = m := by omega
  have hrc : Fintype.card F.Row*Fintype.card F.Col ≤ m^2 := by
    simpa only [pow_two] using Nat.mul_le_mul (hrd.trans hru) (hcd.trans hcv)
  have hs := Nat.sub_add_cancel hrc
  have hprod : 0 ≤ ((m+1-G.degree F.u)+pencilLoss G F.ell F.u)*
      ((m+1-G.degree F.v)+pencilLoss G F.ell F.v) := Nat.zero_le _
  nlinarith

/-- First of the six hole charges: padding, degree deficits and both rejected
pencils. `degree ≤ D ≤ m` prevents any hidden natural-subtraction loss. -/
theorem padding_bound {D m : ℕ} (hd : ∀ v, G.degree v ≤ D) (hDm : D ≤ m) :
    (∑ F : Frame G, (m^2-Fintype.card F.Row*Fintype.card F.Col)) ≤
      2*m*D^3*(∑ v : V, (m+1-G.degree v)) + 2*m*D^2*Z G := by
  have h := Finset.sum_le_sum (fun F (_ : F ∈ (Finset.univ : Finset (Frame G))) =>
    padding_frame G (fun v => (hd v).trans hDm) F)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have h₁ := frame_vertex_weight G hd (fun v => m+1-G.degree v)
  have h₂ := frame_vertex_weight_v G hd (fun v => m+1-G.degree v)
  have h₃ := frame_pencil_loss G hd
  have h₄ := frame_pencil_loss_v G hd
  have hs : (∑ F : Frame G, (m+1-G.degree F.u)) + (∑ F : Frame G, pencilLoss G F.ell F.u) +
      (∑ F : Frame G, (m+1-G.degree F.v)) + (∑ F : Frame G, pencilLoss G F.ell F.v) ≤
      2*D^3*(∑ v : V, (m+1-G.degree v)) + 2*D^2*Z G := by nlinarith
  have hm := Nat.mul_le_mul_left m hs
  nlinarith

end BoundaryCriterionDepFanoWeakPair
