import Submission.SiteChord

/-!
# Site first-difference charts from proper reciprocal spokes

When the two incident sites have the same leading abscissa `ζ`, the residue
of their chord slope is `−(ζ−α)⁻²`, with `α` the abscissa of their center.
Thus the one repeated control value in *any* finer site split comes from at
most two original `α` values. No assumption on the number of labels sharing
an initial site record, or a splitting radius shared by all pairs, is needed.
-/

noncomputable section
open Finset
open Erdos104.PrefixGeometry
namespace Erdos104.SiteChord
variable {F G V E A : Type*} [Field F] [LinearOrderedCommGroupWithZero G]

/-- Residual chord direction at the common abscissa of the two site records. -/
def direction {k : Type*} [Field k] (ζ α : k) := -((ζ-α)⁻¹)^2

/-- A direction fixes the original abscissa up to its reflection about the pole.
Also valid at Lean's totalized inverse (that case is excluded on true marks). -/
theorem direction_eq {k : Type*} [Field k] (ζ x y : k) :
    direction ζ x=direction ζ y ↔ x=y ∨ x=2*ζ-y := by
  unfold direction
  rw [neg_inj,sq_eq_sq_iff_eq_or_eq_neg,← inv_neg,inv_inj,inv_inj]
  constructor
  · rintro (h|h)
    · left; linear_combination -h
    · right; linear_combination -h
  · rintro (h|h)
    · exact Or.inl (h ▸ rfl)
    · right; linear_combination -h

open Classical in
/-- Diffuse original abscissas give diffuse directions with explicit factor two. -/
theorem direction_cap {k : Type*} [Field k] (ζ : k) (L : Finset A) (α : A → k) {s : ℕ}
    (h : ∀ x : k, (L.filter (fun a ↦ α a=x)).card ≤ s) (t : k) :
    (L.filter (fun a ↦ direction ζ (α a)=t)).card ≤ 2*s := by
  classical
  rcases (L.filter (fun a ↦ direction ζ (α a)=t)).eq_empty_or_nonempty with ho | ⟨o,ho⟩
  · simp [ho]
  apply (card_le_card (t:=(L.filter (fun a ↦ α a=α o)) ∪ (L.filter (fun a ↦ α a=2*ζ-α o))) ?_).trans
  · exact (card_union_le ..).trans (by have h₁ := h (α o); have h₂ := h (2*ζ-α o); omega)
  intro a ha; obtain ⟨ha,eq⟩ := mem_filter.mp ha
  rcases (direction_eq ζ (α a) (α o)).mp (eq.trans (mem_filter.mp ho).2.symm) with hx|hx
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,hx⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ha,hx⟩)

/-- A fixed decoded direction on a positive family retains at least half its
actual marks on one original center-abscissa level. -/
theorem one_abscissa {k : Type*} [Field k] (ζ t : k) (M : Finset E) (x : E → k)
    (h : ∀ e ∈ M, direction ζ (x e)=t) :
    ∃ W ⊆ M, M.card ≤ 2*W.card ∧ ∃ u : k, ∀ e ∈ W, x e=u := by
  classical
  rcases M.eq_empty_or_nonempty with hM | ⟨o,ho⟩
  · subst M; exact ⟨∅,Subset.rfl,by simp,0,by simp⟩
  let W := M.filter (fun e ↦ x e=x o)
  let W' := M.filter (fun e ↦ x e=2*ζ-x o)
  have cover : M ⊆ W ∪ W' := by
    intro j hj; rw [mem_union]; rcases (direction_eq ζ _ _).mp ((h j hj).trans (h o ho).symm) with h₀|h₀
    · exact Or.inl (mem_filter.mpr ⟨hj,h₀⟩)
    · exact Or.inr (mem_filter.mpr ⟨hj,h₀⟩)
  have cs := (card_le_card cover).trans (card_union_le ..)
  by_cases hc : W.card ≤ W'.card
  · exact ⟨W',filter_subset ..,by omega,2*ζ-x o,fun _ he ↦ (mem_filter.mp he).2⟩
  · exact ⟨W,filter_subset ..,by omega,x o,fun _ he ↦ (mem_filter.mp he).2⟩

private lemma unit_inverse {v : Valuation F G} (d : O v) {u : F} (hd : red v d≠0) (hu : (d:F)*u=1) :
    ∃ r : O v, (r:F)=u ∧ red v r=(red v d)⁻¹ := by
  obtain ⟨r,hr⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit d).mp hd).exists_right_inv
  have h₁ : (d:F)*r=1 := congrArg (fun x : O v ↦ (x:F)) hr
  have h₂ : red v d*red v r=1 := by rw [← map_mul,hr,map_one]
  exact ⟨r,(eq_inv_of_mul_eq_one_right h₁).trans (eq_inv_of_mul_eq_one_right hu).symm,eq_inv_of_mul_eq_one_right h₂⟩

/-- The exact coefficient, not merely equality of abscissa/ordinate
valuations. Both hypotheses are the original split unit-circle equations
about the *same mark*. The two second site coordinates may lie outside the
valuation ring. -/
theorem chord_of_unit {v : Valuation F G} (z z' Z : O v) (w w' W : F)
    (h : ((z:F)-Z)*(w-W)=1) (h' : ((z':F)-Z)*(w'-W)=1)
    (ζ α : K v) (hz : red v z=ζ) (hz' : red v z'=ζ) (hZ : red v Z=α) (hne : ζ≠α) :
    ∃ s : O v, red v s=direction ζ α ∧ w-w'=(s:F)*((z:F)-z') := by
  have h₁ : red v (z-Z)=ζ-α := by rw [map_sub,hz,hZ]
  have h₂ : red v (z'-Z)=ζ-α := by rw [map_sub,hz',hZ]
  obtain ⟨u,hu,eru⟩ := unit_inverse (z-Z) ((h₁ ▸ sub_ne_zero.mpr hne) : red v (z-Z)≠0) h
  obtain ⟨u',hu',eru'⟩ := unit_inverse (z'-Z) ((h₂ ▸ sub_ne_zero.mpr hne) : red v (z'-Z)≠0) h'
  refine ⟨-u*u',?_,?_⟩
  · rw [map_mul,map_neg,eru,eru',h₁,h₂]; unfold direction; ring
  · change w-w'=(-(u:F)*(u':F))*((z:F)-z')
    rw [hu,hu']; linear_combination (w'-W)*h - (w-W)*h'

/-- Genuine normalized data with one common leading site abscissa yields
scored first-difference charts on **all** bichromatic site subrosters. The
same unary tag `direction ζ (α a)` is used for all cuts, regardless of the
first-diverging abscissa/ordinate scale. -/
theorem reciprocal_cuts {v : Valuation F G} (M : Finset E) (S : Finset V) (a : E → A) (b c : E → V)
    (z : V → O v) (w : V → F) (Z : E → O v) (W : E → F) (α : A → K v) (ζ : K v)
    (hi : Set.InjOn (fun j ↦ ((z j:F),w j)) (S:Set V)) (hz : ∀ j ∈ S, red v (z j)=ζ)
    (hroles : ∀ e ∈ M, b e ∈ S ∧ c e ∈ S) (hZ : ∀ e ∈ M, red v (Z e)=α (a e))
    (hne : ∀ e ∈ M, ζ≠α (a e)) (hb : ∀ e ∈ M, ((z (b e):F)-Z e)*(w (b e)-W e)=1)
    (hc : ∀ e ∈ M, ((z (c e):F)-Z e)*(w (c e)-W e)=1) :
    ∀ U ⊆ S, 1<U.card → Nonempty (Local v M b c (fun e ↦ direction ζ (α (a e))) (fun j ↦ (z j:F)) w U) := by
  intro U hU hu
  apply cut ?_ U hu (hi.mono hU)
  intro e he
  exact chord_of_unit _ _ _ _ _ _ (hb e he) (hc e he) _ _ (hz _ (hroles _ he).1) (hz _ (hroles _ he).2) (hZ _ he) (hne _ he)

end Erdos104.SiteChord
end
