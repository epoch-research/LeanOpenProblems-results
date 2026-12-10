import Submission.Piece17.Open
import Submission.D25.CarrierNo25

/-!
# From a Piece17 window to the D25 unit-square obstruction

Pull the closed carriers and their finite cyclic locus back along the affine chart.
A piece meeting the top gets label 2, a remaining piece meeting the right gets 1,
and the other pieces get 0. Opposite sides are farther apart than the diameter
of any piece. For the arm condition, a nonconstant component in the pullback
maps to a nonconstant component witness *inside* the original closed window.
-/

noncomputable section
namespace GridJoin25

open Set Piece17

/-- Identify the product of the two coordinate intervals with the closed complex square. -/
private def boxHomeo (R : ℝ) : Icc (-R) R × Icc (-R) R ≃ₜ closedSquare R where
  toFun x := ⟨⟨x.1, x.2⟩, mem_closedSquare.mpr ⟨abs_le.mpr x.1.property, abs_le.mpr x.2.property⟩⟩
  invFun z := (⟨z.val.re, abs_le.mp (mem_closedSquare.mp z.property).1⟩,
    ⟨z.val.im, abs_le.mp (mem_closedSquare.mp z.property).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by fun_prop

/-- The affine parametrization of `[-R,R]²` by the D25 unit square. -/
def squareHomeomorph (R : ℝ) (hR : 0 < R) : MeshSquare25.X ≃ₜ closedSquare R :=
  let e := (iccHomeoI (-R) R (neg_lt_self hR)).symm
  (e.prodCongr e).trans (boxHomeo R)

private def point {R : ℝ} (hR : 0 < R) (x : MeshSquare25.X) : ℂ := squareHomeomorph R hR x

private def coord (R : ℝ) (t : unitInterval) : ℝ := (R - -R) * t + -R

@[simp] private lemma coord_zero (R : ℝ) : coord R 0 = -R := by simp [coord]
@[simp] private lemma coord_one (R : ℝ) : coord R 1 = R := by simp [coord]

@[simp] private lemma point_re {R : ℝ} (hR : 0 < R) (x : MeshSquare25.X) :
    (point hR x).re = coord R x.1 := rfl
@[simp] private lemma point_im {R : ℝ} (hR : 0 < R) (x : MeshSquare25.X) :
    (point hR x).im = coord R x.2 := rfl

private lemma boundary_not_open {R : ℝ} (hR : 0 < R) {x : MeshSquare25.X}
    (hx : x ∈ MeshSquare25.boundary) : point hR x ∉ openSquare R := by
  intro hin
  obtain ⟨hre, him⟩ := mem_openSquare.mp hin
  rcases hx with h | h | h | h
  · simp [h, abs_of_pos hR] at hre
  · simp [h, abs_of_pos hR] at hre
  · simp [h, abs_of_pos hR] at him
  · simp [h, abs_of_pos hR] at him

/-- For either coordinate, a piece intersecting its negative side misses its positive side. -/
private lemma misses_opposite {R : ℝ} (hR : 3 < R) (d : ℂ → ℝ)
    (hd : ∀ y x, d y - d x ≤ dist y x) {P : Set ℂ}
    (hsmall : ∀ y ∈ P, ∀ x ∈ P, dist y x < 2) {x : ℂ} (hx : x ∈ P) (hlo : d x = -R) :
    ¬∃ y ∈ P, d y = R := by
  rintro ⟨y, hy, hhi⟩
  have h := (hd y x).trans_lt (hsmall y hy x hx)
  rw [hhi, hlo] at h
  linarith

private lemma coarse_labels {J : Type*} {R : ℝ} (hR : 3 < R) (F : J → Set ℂ)
    (hsmall : ∀ a, ∀ y ∈ F a, ∀ x ∈ F a, dist y x < 2) : ∃ q : J → Fin 3,
    (∀ a {z : ℂ}, z ∈ F a → z.im = -R → q a ≠ 2) ∧
    (∀ a {z : ℂ}, z ∈ F a → z.re = -R → q a ≠ 1) ∧
    (∀ a {z : ℂ}, z ∈ F a → z.im = R → q a ≠ 0) ∧
    (∀ a {z : ℂ}, z ∈ F a → z.re = R → q a ≠ 0) := by
  classical
  let top (a : J) : Prop := ∃ y ∈ F a, y.im = R
  let right (a : J) : Prop := ∃ y ∈ F a, y.re = R
  refine ⟨fun a ↦ if top a then 2 else if right a then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro a z hz hb
    have ht : ¬top a := misses_opposite hR Complex.im (fun y x ↦ by
      simpa only [Complex.sub_im, dist_eq_norm] using Complex.im_le_norm (y - x)) (hsmall a) hz hb
    by_cases hr : right a <;> simp [ht, hr]
  · intro a z hz hl
    have hr : ¬right a := misses_opposite hR Complex.re (fun y x ↦ by
      simpa only [Complex.sub_re, dist_eq_norm] using Complex.re_le_norm (y - x)) (hsmall a) hz hl
    by_cases ht : top a <;> simp [ht, hr]
  · intro a z hz h
    have ht : top a := ⟨z, hz, h⟩
    simp [ht]
  · intro a z hz h
    have hr : right a := ⟨z, hz, h⟩
    by_cases ht : top a <;> simp [ht, hr]

/-- Only the forward direction of component transport is needed, including when the
base point is outside the edge set (in which case the component is empty). -/
private lemma maps_component {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) {Q E : Set ℂ} (hQ : ∀ x, f x ∈ Q) (p : X) :
    MapsTo f (connectedComponentIn (f ⁻¹' E) p) (connectedComponentIn (Q ∩ E) (f p)) := by
  intro y hy
  have hp : p ∈ f ⁻¹' E := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  apply connectedComponentIn_mono (f p) _ (hf.continuousOn.mapsTo_connectedComponentIn hp hy)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hQ x, hx⟩

/-- The unconditional Piece17 square refuter, using the D25 closed-carrier theorem. -/
theorem squareRefuter : Piece17.SquareRefuter := by
  classical
  intro R hR J inst F G h
  have hpos : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 3) hR
  let f : MeshSquare25.X → ℂ := point hpos
  have hf : Continuous f := continuous_subtype_val.comp (squareHomeomorph R hpos).continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp (squareHomeomorph R hpos).injective
  have hQ (x : MeshSquare25.X) : f x ∈ closedSquare R := (squareHomeomorph R hpos x).property
  obtain ⟨q, hb, hl, ht, hr⟩ := coarse_labels hR F h.small
  obtain ⟨S, hS⟩ : ∃ S : Finset MeshSquare25.X, ∀ x, x ∈ S ↔
      f x ∈ closedSquare R ∩ {z | ¬(G z).IsAcyclic} :=
    (h.fincyc.preimage hfi.injOn).exists_finset
  refine CarrierNo25.no_square (fun x ↦ G (f x)) (fun a ↦ f ⁻¹' F a) q
    (fun a ↦ (h.compact a).isClosed.preimage hf) (fun x ↦ h.covers _ (hQ x))
    (fun x _ _ ha hb' ↦ h.reaches _ (hQ x) ha hb') (fun x _ _ e ↦ h.endpoints _ e)
    (fun x a hx hs ↦ hb a hx (by simp [f, hs])) (fun x a hx hs ↦ hl a hx (by simp [f, hs]))
    (fun x a hx hs ↦ ht a hx (by simp [f, hs])) (fun x a hx hs ↦ hr a hx (by simp [f, hs]))
    S ?_ (fun a b ↦ (h.edgesClosed a b).preimage hf) ?_
    (fun p ↦ armGraph (closedSquare R) G (f p.val)) (fun p ↦ h.armcut _ (hQ _)) ?_
  · exact Set.disjoint_left.mpr fun x hx hs ↦ boundary_not_open hpos hx (h.safe ((hS x).mp hs))
  · intro x hx
    by_contra hn
    exact hx ((hS x).mpr ⟨hQ x, hn⟩)
  · intro p a b hnon y hy
    change y = p.val
    by_contra hne
    exact hnon ⟨f y, maps_component hf (E := {z | (G z).Adj a b}) hQ p.val hy, fun eq ↦ hne (hfi eq)⟩

end GridJoin25

#print axioms GridJoin25.squareRefuter
