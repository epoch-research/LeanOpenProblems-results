import Submission.EGBase

/-!
# Correcting the incidence parities

Over the two-element field, a minimal subset having a prescribed vector sum is linearly
independent. Applied to incidence vectors, this deletes at most one edge per dimension,
and all vertex degrees in the complement are even.
-/

namespace EG.Bip

open Finset Function

private theorem thin_sum {K X : Type*} [Fintype X] (g : K → X → ZMod 2) (s : Finset K) :
    ∃ t ⊆ s, t.card ≤ Fintype.card X ∧ ∑ e ∈ t, g e = ∑ e ∈ s, g e := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : LinearIndepOn (ZMod 2) g s
    · refine ⟨s, Subset.rfl, ?_, rfl⟩
      simpa [Module.finrank_fintype_fun_eq_card] using h.linearIndependent.fintype_card_le_finrank
    obtain ⟨c, hc, e, he, hce⟩ := not_linearIndepOn_finset_iff.mp h
    let t := s.filter fun e ↦ c e ≠ 0
    have h0 : ∑ e ∈ t, g e = 0 := by
      rw [← hc, sum_filter]
      apply sum_congr rfl
      intro i _
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (c i) with hi | hi <;> simp [hi]
    have ht : t ⊆ s := filter_subset _ _
    have he' : e ∈ t := mem_filter.mpr ⟨he,hce⟩
    have hlt : s \ t ⊂ s := sdiff_ssubset ht ⟨e, he'⟩
    obtain ⟨r, hr, hrn, hrs⟩ := ih _ hlt
    refine ⟨r, hr.trans sdiff_subset, hrn, hrs.trans ?_⟩
    simpa [h0] using sum_sdiff ht (f := g)

/-- Edge index `e` has two darts `(e,false)` and `(e,true)`; `pt` gives their centers. -/
theorem even_complement {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (pt : K × Bool → X) :
    ∃ F : Finset K, F.card ≤ Fintype.card X ∧
      ∀ x, Even (Fintype.card {h : ↥Fᶜ × Bool // pt (h.1.val,h.2) = x}) := by
  classical
  let g (e : K) (x : X) : ZMod 2 := ∑ b : Bool, if pt (e,b) = x then 1 else 0
  obtain ⟨F, -, hF, hg⟩ := thin_sum g univ
  refine ⟨F, hF, fun x ↦ ?_⟩
  have hc : ∑ e ∈ Fᶜ, g e = 0 := by
    have h := sum_sdiff (subset_univ F) (f := g)
    change (∑ e ∈ Fᶜ, g e) + (∑ e ∈ F, g e) = ∑ e, g e at h
    exact add_right_cancel (b := ∑ e ∈ F, g e) (h.trans (by rw [zero_add, hg]))
  have hcx := congrFun hc x
  rw [Finset.sum_apply] at hcx
  rw [← ZMod.natCast_eq_zero_iff_even, Fintype.card_subtype, ← Finset.sum_boole,
    Fintype.sum_prod_type]
  change ∑ e : ↥Fᶜ, g e.val x = 0
  rw [Finset.univ_eq_attach, Finset.sum_attach Fᶜ (fun i ↦ g i x)]
  exact hcx

end EG.Bip
