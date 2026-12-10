import Submission.UpperBound.Geometry

/-! # The classical binomial cups--caps theorem in the real plane

The `Cup` and `Cap` predicates used below require the orientation of **every**
x-ordered triple, not merely consecutive triples. `DistinctX` and `OrderedGP`
are the existing geometric hypotheses from the lower-bound development.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower

namespace ErdosSzekeresUpper
noncomputable section

/-- The cups--caps bound, with parameters shifted to avoid natural subtraction. -/
theorem cups_caps_add_two (a b : ℕ) (S : Finset ℝ²)
    (hx : DistinctX S) (hg : OrderedGP S) (hcard : (a + b).choose a < S.card) :
    (∃ T : Finset ℝ², T ⊆ S ∧ T.card = a + 2 ∧ Cap T) ∨
    (∃ T : Finset ℝ², T ⊆ S ∧ T.card = b + 2 ∧ Cup T) := by
  classical
  let : LinearOrder ℝ² := planeOrder
  obtain hcap | hcup := Paths.binomial_paths (fun a b c : ℝ² => 0 < turn a b c) a b S hcard
  · obtain ⟨l, ⟨hl, hlen⟩, hi⟩ := hcap
    have hsub : l.toFinset ⊆ S := fun p hp => hi p (List.mem_toFinset.mp hp)
    have hs : l.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hl.1
    have hsx : l.Pairwise (fun p q => p 0 < q 0) :=
      hs.imp_of_mem (fun hp hq hpq => x_lt_of_plane_lt hx (hi _ hp) (hi _ hq) hpq)
    exact Or.inl ⟨l.toFinset, hsub,
      (List.toFinset_card_of_nodup hs.nodup).trans hlen,
      cap_of_consecutive hsx (orderedGP_mono hg hsub) hl.2⟩
  · obtain ⟨l, ⟨hl, hlen⟩, hi⟩ := hcup
    have hsub : l.toFinset ⊆ S := fun p hp => hi p (List.mem_toFinset.mp hp)
    have hs : l.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hl.1
    have hsx : l.Pairwise (fun p q => p 0 < q 0) :=
      hs.imp_of_mem (fun hp hq hpq => x_lt_of_plane_lt hx (hi _ hp) (hi _ hq) hpq)
    exact Or.inr ⟨l.toFinset, hsub,
      (List.toFinset_card_of_nodup hs.nodup).trans hlen, cup_of_consecutive hsx hl.2⟩

/-- Classical binomial cups--caps theorem: more than `choose (a+b-4) (a-2)`
points in distinct-x general position contain an `a`-cap or a `b`-cup. -/
theorem cups_caps (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset ℝ²)
    (hx : DistinctX S) (hg : OrderedGP S)
    (hcard : (a + b - 4).choose (a - 2) < S.card) :
    (∃ T : Finset ℝ², T ⊆ S ∧ T.card = a ∧ Cap T) ∨
    (∃ T : Finset ℝ², T ⊆ S ∧ T.card = b ∧ Cup T) := by
  have hsum : a - 2 + (b - 2) = a + b - 4 := by omega
  have h := cups_caps_add_two (a - 2) (b - 2) S hx hg (by simpa only [hsum] using hcard)
  simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using h

/-- The same theorem with actual non-collinearity as the general-position hypothesis. -/
theorem cups_caps_of_nonTrilinear (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset ℝ²)
    (hx : DistinctX S) (hg : NonTrilinear (S : Set ℝ²))
    (hcard : (a + b - 4).choose (a - 2) < S.card) :
    (∃ T : Finset ℝ², T ⊆ S ∧ T.card = a ∧ Cap T) ∨
    (∃ T : Finset ℝ², T ⊆ S ∧ T.card = b ∧ Cup T) :=
  cups_caps a b ha hb S hx (orderedGP_of_nonTrilinear hg) hcard

/-- The explicit diagonal bound in a distinct-x chart, with actual convex independence. -/
theorem convex_ngon_of_distinctX (n : ℕ) (hn : 2 ≤ n) (S : Finset ℝ²)
    (hx : DistinctX S) (hg : OrderedGP S)
    (hcard : (2 * n - 4).choose (n - 2) < S.card) : HasConvexNGon n S := by
  have hc : (n + n - 4).choose (n - 2) < S.card := by simpa only [two_mul] using hcard
  obtain ⟨T, hsub, hsize, hcap⟩ | ⟨T, hsub, hsize, hcup⟩ :=
    cups_caps n n hn hn S hx hg hc
  · exact ⟨T, hsize, Finset.coe_subset.mpr hsub,
      convexIndep_of_cap (distinctX_mono hx hsub) hcap⟩
  · exact ⟨T, hsize, Finset.coe_subset.mpr hsub,
      convexIndep_of_cup (distinctX_mono hx hsub) hcup⟩

end
end ErdosSzekeresUpper
