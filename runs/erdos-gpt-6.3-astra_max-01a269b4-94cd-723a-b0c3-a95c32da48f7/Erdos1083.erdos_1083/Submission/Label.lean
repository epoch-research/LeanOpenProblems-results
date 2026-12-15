import Submission.Core
import Submission.Pressure

/-! # Sections of the split quadric -/

noncomputable section
namespace Erdos1083
open Module

variable {I K : Type} [Field K] [Fintype I]
  {B : LinearMap.BilinForm K (I → K)} {X Y : Plane I K} {s t : ℕ}

/-- The radical of the restriction. -/
def rad (B : LinearMap.BilinForm K (I → K)) (X : Plane I K) := X ⊓ ann B X

/-- A linear part of the quadric or a section of quadratic rank at least three,
spanned by its null vectors. `s` is the projective dimension of the section. -/
structure Label (B : LinearMap.BilinForm K (I → K)) (X : Plane I K) (s : ℕ) : Prop where
  cases : (IsoPlane B X ∧ finrank K X = s + 1) ∨
    (finrank K (rad B X) + 3 ≤ finrank K X ∧ finrank K X = s + 2)
  span : Submodule.span K {x | x ∈ X ∧ B x x = 0} = X

/-- F-defined common core of a varying subspace. -/
def Core (F : Subfield K) (X D : Plane I K) :=
  DefOver F D ∧ D ≤ X ∧ finrank K D + 1 = finrank K X

omit [Fintype I] in
lemma IsoPlane.rad_eq (h : IsoPlane B X) : rad B X = X := inf_eq_left.mpr (show X ≤ ann B X from h)

omit [Fintype I] in
lemma Label.size (h : Label B X s) : s+1 ≤ finrank K X ∧ finrank K X ≤ s+2 := by
  rcases h.cases with ⟨_,h⟩|⟨_,h⟩ <;> omega

omit [Fintype I] in
lemma Label.null (h : Label B X s) (hi : IsoPlane B X) : finrank K X = s+1 := by
  rcases h.cases with ⟨_,e⟩ | ⟨r,_⟩
  · exact e
  · rw [hi.rad_eq] at r; omega

omit [Fintype I] in
lemma Label.quad (h : Label B X s) (hi : ¬IsoPlane B X) :
    finrank K (rad B X) + 3 ≤ finrank K X ∧ finrank K X = s+2 :=
  h.cases.resolve_left (fun w => hi w.1)

omit [Fintype I] in
lemma Perp.swap (h : Perp B X Y) (hs : B.IsSymm) : Perp B Y X := by
  intro y hy x hx
  rw [hs.eq]; exact h x hx y hy

omit [Fintype I] in
lemma IsoPlane.sub (h : IsoPlane B Y) (hl : X ≤ Y) : IsoPlane B X :=
  fun _ hx _ hy => h _ (hl hx) _ (hl hy)

omit [Fintype I] in
lemma Perp.sub {U V : Plane I K} (h : Perp B X Y) (hl : U ≤ X) (hr : V ≤ Y) :
    Perp B U V := fun _ hx _ hy => h _ (hl hx) _ (hr hy)

lemma iso_dim (hn : B.Nondegenerate) (h : IsoPlane B X) : 2 * finrank K X ≤ Fintype.card I := by
  have H := Submodule.finrank_mono (show X ≤ ann B X from h)
  have := ann_finrank hn X
  omega

/-- Codimension one is enough to force a core to absorb every fixed subspace. -/
lemma Core.maximal {F : Subfield K} {D : Plane I K} (h : Core F X D) (hx : ¬ DefOver F X)
    (hy : DefOver F Y) (hl : Y ≤ X) : Y ≤ D := by
  by_contra hne
  have lt : D < D ⊔ Y := lt_of_le_not_ge le_sup_left (fun h => hne (le_sup_right.trans h))
  have hr := Submodule.finrank_lt_finrank_of_lt lt
  have eq := Submodule.eq_of_le_of_finrank_le (sup_le h.2.1 hl) (by have := h.2.2; omega)
  exact hx (eq ▸ h.1.sup hy)

end Erdos1083
