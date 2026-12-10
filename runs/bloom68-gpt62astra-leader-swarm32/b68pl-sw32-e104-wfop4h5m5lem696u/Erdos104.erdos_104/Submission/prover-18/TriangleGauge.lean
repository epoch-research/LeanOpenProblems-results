import FormalConjecturesUtil
/-! # Valuative gauges for an algebraic scalar on marked triples

The scalar, not necessarily the third role label, is required to have bounded
algebraic descriptions over pairs. In particular both isotropic coordinates of
a marked circle's center satisfy a quadratic over each incident pair.
-/

open Finset

namespace Erdos104.TriangleGauge
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

variable {K Γ A B C ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Fintype A] [Fintype B] [Fintype C]

/-- Multiplicity cap in the projection to a pair of roles. -/
def cap (E : Finset ι) (p : ι → A × B) (k : ℕ) :=
  ∀ t, (E.filter fun e => p e = t).card ≤ k

lemma cap.mono {E F : Finset ι} {p : ι → A × B} {k : ℕ} (h : cap E p k) (hF : F ⊆ E) :
    cap F p k := fun t => (card_le_card (filter_subset_filter _ hF)).trans (h t)

/-- Finite-type pigeonholing in the form convenient for iterated inverse-density bounds. -/
lemma choose_color {T : Type*} [Fintype T] [Nonempty T] (E : Finset ι) (R : ι → T → Prop)
    (h : ∀ e ∈ E, ∃ t, R e t) :
    ∃ t, ∃ F ⊆ E, E.card ≤ Fintype.card T * F.card ∧ ∀ e ∈ F, R e t := by
  let key (e : ι) := if he : e ∈ E then (h e he).choose else Classical.arbitrary T
  have hk {e} (he : e ∈ E) : R e (key e) := by
    simpa only [key,dif_pos he] using (h e he).choose_spec
  let S (t : T) := E.filter fun e => key e = t
  obtain ⟨t,-,hmax⟩ := (univ : Finset T).exists_max_image (fun t => (S t).card) univ_nonempty
  have h' := sum_le_sum (s := univ) (fun a ha => hmax a ha)
  simp only [S,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_id] at h'
  refine ⟨t,S t,filter_subset _ _,h',?_⟩
  intro e he
  obtain ⟨hm,he'⟩ := mem_filter.mp he
  simpa only [he'] using hk hm
end
end Erdos104.TriangleGauge
