import Submission.HNSix.Reduction
import Submission.HNSix.Bridge
import Submission.HNSix.Trace
import Submission.HNSix.FiveGeom
import Submission.HNSix.Strong
import Submission.HNSix.Degree
import Submission.HNSix.Fill
import Submission.HNSix.Match
import Submission.HNSix.StrataBase

/-! # The unit-distance graph of the plane is not five-colorable

A putative coloring yields five regular closed label supports. At a multiple
point, weak hue pairs (pairs that suffice locally at a unit neighbor) have
locally totally disconnected contact; strong triples force a complementary
closed two-palette around the point. The angular matching exclusion and
fivefold classification fill all local boundary cycles with strong faces.
The trace separation law now gives the hypotheses of the global degree and
area obstruction for the five supports.
-/
namespace HNSix
open Set

/-- The five regular closed supports obtained by regularization cannot exist. -/
theorem impossible_cover {F : Hue → Set ℂ} (hc : IsFiveCover F) : False := by
  apply Degree.impossible_of_local (W := Weak F) (MatchGeom.closed_phase hc) hc.2.1
  · intro x _ e he
    obtain ⟨U, hu, hx, ht⟩ := Strata.weak_local_td hc he
    exact ⟨U, hu, hx, by simpa only [Blocks.pairContact, inter_comm U] using ht⟩
  · rintro x a b ⟨hab,ha,hb,y,hy,h⟩
    exact ⟨hab.symm,hb,ha,y,hy,fun i hi => (h i hi).symm⟩
  · intro i x hx y hy
    exact Strata.component_bound hc (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hx) hy
  · intro x
    apply Degree.fills_strong_of_classification (fun i => x ∈ F i) (Weak F x) _ _ (not_hasMatch hc x) (fivefold_weak_graph hc)
    · rintro _ _ ⟨h,a,b,y,u,v⟩; exact ⟨h.symm,b,a,y,u,fun i hi => (v i hi).symm⟩
    · exact fun _ _ h => ⟨h.2.1,h.2.2.1,h.1⟩
  · intro x y hne t s ht hs hab
    obtain ⟨i,hit,his⟩ := hab
    have pal {z : ℂ} {v : Finset Hue} (hv : Degree.GoodFace F (Weak F) z v) (hi : i ∉ v) :
        ∃ j, i ≠ j ∧ ∀ w, dist w z = 1 → w ∈ F i ∨ w ∈ F j :=
      Strong.comp_pal hc hv.1 hv.2.1 (fun a ha b hb h => hv.2.2 a ha b hb h.1 h) hi
    obtain ⟨j,_,h⟩ := pal ht hit
    obtain ⟨k,_,h'⟩ := pal hs his
    exact Trace.separated hc hne h h'

/-- Without any hypothesis of measurability, the complex plane cannot be
properly colored with five labels for unit distance. -/
theorem no_five_coloring (c : ℂ → Hue) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) : False := by
  obtain ⟨_,h⟩ := cover_of_arbitrary_color c hc
  exact impossible_cover h

end HNSix
