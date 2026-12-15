import Mathlib

/-!
# Arithmetic core of the adaptive odd-reservoir obstruction

This is a partial result, not a proof or disproof of Erdős 184.  The graph
facts that produce the endpoint-load and girth-charge hypotheses are proved
on paper in `AdaptiveReserve184Research.md`; they are *not* formalized here.
No assertion about the existence of a universal reservoir is made.
-/

open scoped BigOperators

namespace AdaptiveReserve184Research

/-- If two odd incident edge budgets sum to at most four, an odd endpoint
load dominated by both is exactly one. -/
theorem odd_endpoint_is_one
    (r h e : ℕ) (hr : r % 2 = 1) (hh : h % 2 = 1) (he : e % 2 = 1)
    (her : e ≤ r) (heh : e ≤ h) (hdeg : r + h ≤ 4) : e = 1 := by
  omega

/-- The abstract endpoint-parity and capacity conditions force exactly `n/2`
paths.  The assumptions use endpoint *occurrences*, not distinct vertices
per family. -/
theorem total_endpoints
    (n p : ℕ) (r h e : Fin n → ℕ)
    (hr : ∀ v, r v % 2 = 1) (hh : ∀ v, h v % 2 = 1)
    (he : ∀ v, e v % 2 = 1)
    (her : ∀ v, e v ≤ r v) (heh : ∀ v, e v ≤ h v)
    (hdeg : ∀ v, r v + h v ≤ 4)
    (hsum : ∑ v, e v = 2 * p) : n = 2 * p := by
  have hone : e = fun _ ↦ 1 := by
    funext v
    exact odd_endpoint_is_one (r v) (h v) (e v) (hr v) (hh v) (he v)
      (her v) (heh v) (hdeg v)
  rw [hone] at hsum
  simpa using hsum

/-- The numerical girth obstruction.  In the graph application, each
source/link pair occupies at least `g` distinct edges and these edge sets
are pairwise disjoint. -/
theorem no_odd_reserve_from_girth
    (n p m g : ℕ) (r h e : Fin n → ℕ)
    (hr : ∀ v, r v % 2 = 1) (hh : ∀ v, h v % 2 = 1)
    (he : ∀ v, e v % 2 = 1)
    (her : ∀ v, e v ≤ r v) (heh : ∀ v, e v ≤ h v)
    (hdeg : ∀ v, r v + h v ≤ 4)
    (hsum : ∑ v, e v = 2 * p)
    (hgirthCharge : g * p ≤ m) (hsmall : 2 * m < g * n) : False := by
  have hn := total_endpoints n p r h e hr hh he her heh hdeg hsum
  nlinarith

/-- The particularly useful triangle-free case. -/
theorem no_odd_reserve_triangle_free
    (n p m : ℕ) (r h e : Fin n → ℕ)
    (hr : ∀ v, r v % 2 = 1) (hh : ∀ v, h v % 2 = 1)
    (he : ∀ v, e v % 2 = 1)
    (her : ∀ v, e v ≤ r v) (heh : ∀ v, e v ≤ h v)
    (hdeg : ∀ v, r v + h v ≤ 4)
    (hsum : ∑ v, e v = 2 * p)
    (hfour : 4 * p ≤ m) (hsmall : m < 2 * n) : False := by
  apply no_odd_reserve_from_girth n p m 4 r h e hr hh he her heh hdeg hsum hfour
  omega

#print axioms odd_endpoint_is_one
#print axioms total_endpoints
#print axioms no_odd_reserve_from_girth
#print axioms no_odd_reserve_triangle_free

end AdaptiveReserve184Research
