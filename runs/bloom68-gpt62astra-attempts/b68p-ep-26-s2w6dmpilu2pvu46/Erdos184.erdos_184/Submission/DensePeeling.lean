import Submission.BipCover
import Submission.CloseRoutes
import Submission.ClusterFind
import Submission.GlobalBoundPocket
import Submission.PathFamily
import Submission.PeelingDefs
import Submission.Reserve
import Submission.RouteLinks
import Submission.RouteSkeleton

/-!
# Retiring vertices in a dense pocket

Inside the pocket, choose clusters with common neighbours in a disjoint reservoir.
The active set `A` is selected along with bridge capacities between the clusters.
Partition its internal edges into paths, follow their cluster traces, and use the
reserved bridges and common neighbours to close the paths. The remaining edges at
`A` form one bipartite graph. Thus the cost of retiring `A` is linear in the
pocket size, of which `A` occupies a fixed positive fraction.
-/

namespace EG
namespace DensePeelingAux

private lemma induced_on {E : ES} {S : VS} (h : On E S) (T : VS) : On (ind E T) T := by
  intro e he
  obtain ⟨heE, h₁,h₂⟩ := Finset.mem_filter.mp he
  exact ⟨(h _ heE).1,h₁,h₂⟩

private lemma local_nb {E : ES} {S T : VS} {x : ℕ} (hx : x ∈ T) (ht : T ⊆ S)
    (hall : nb E S x ⊆ T) : nb (ind E T) T x = nb E S x := by
  ext y
  constructor
  · intro h
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨ht hy,(Finset.mem_filter.mp he).1⟩
  · intro h
    have hy := hall h
    refine Finset.mem_filter.mpr ⟨hy, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2, ?_⟩⟩
    rcases le_total x y with hxy | hyx
    · simpa only [ed_fst, ed_snd, min_eq_left hxy, max_eq_right hxy] using And.intro hx hy
    · simpa only [ed_fst, ed_snd, min_eq_right hyx, max_eq_left hyx] using And.intro hy hx

/-- Close a path partition of a positive fraction of the pocket. -/
private lemma route_inside {E : ES} {T X : VS} {q : ℕ} (h : On E T) (hXT : X ⊆ T)
    (ht : T.card ≤ 3*X.card) (hq : 2^120 ≤ q) (hlo : q^100 ≤ X.card)
    (hhi : X.card ≤ q^101) (hhigh : X.card ≤ 2*(X.filter (fun x => q^98 ≤ (nb E T x).card)).card) :
    ∃ A ⊆ X, X.card ≤ 80*A.card ∧ ∃ H ⊆ E, ind E A ⊆ H ∧ Cov H (10*A.card) := by
  obtain ⟨U,M,c,hUX,_,hd,htU,hc,hagree⟩ := clusterFind hq hlo hhi ht hXT h hhigh
  obtain ⟨A,F,hAU,hsize,hF,hdeg,hcap⟩ := reserve hq (hUX.trans hXT) h (hlo.trans htU) c hc
  obtain ⟨P,hP,hpa,hct⟩ := pathFamily (induced_on h A)
  obtain ⟨sk⟩ := routeSkeleton h hAU hF hP hpa
    (hct.trans (Nat.mul_le_mul_left 10 (Finset.card_le_card hAU))) hcap
  obtain ⟨lk⟩ := routeLinks h hAU hd hF hpa hdeg hagree sk
  obtain ⟨H,hHE,hcontains,hcov⟩ := closeRoutes h hAU hd hF hP hpa sk lk
  exact ⟨A,hAU.trans hUX,by omega,H,hHE,hcontains,hcov.mono hct⟩

end DensePeelingAux

open DensePeelingAux in
/-- Dense pockets permit the required positive-fraction retirement. -/
theorem densePeeling : DensePeeling := by
  intro E S X T q h hXT hTS ht hn hq hlo hhi hhigh
  let G := ind E T
  have hGE : G ⊆ E := Finset.filter_subset _ _
  have hG : On G T := induced_on h T
  have same : X.filter (fun x => q^98 ≤ (nb G T x).card) =
      X.filter (fun x => q^98 ≤ (nb E S x).card) := by
    apply Finset.filter_congr
    intro x hx
    rw [show nb G T x = nb E S x from local_nb (hXT hx) hTS (hn x hx)]
  obtain ⟨A,hAX,hsize,H,hHG,hin,hcov⟩ := route_inside hG hXT ht hq hlo hhi (same.symm ▸ hhigh)
  let B := (G \ H).filter (fun e => e.1 ∈ A ∨ e.2 ∈ A)
  have hBG : B ⊆ G := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hb {e : Edge} (he : e ∈ B) : (e.1 ∈ A) ↔ (e.2 ∉ A) := by
    obtain ⟨he',hor⟩ := Finset.mem_filter.mp he
    obtain ⟨heG,heH⟩ := Finset.mem_sdiff.mp he'
    exact ⟨fun h₁ h₂ => heH (hin (Finset.mem_filter.mpr ⟨heG,h₁,h₂⟩)), fun h₂ => hor.resolve_right h₂⟩
  have hcB := bipCover (hG.mono hBG (Finset.Subset.refl T)) (fun _ => hb)
  have hdis : Disjoint H B := Finset.sdiff_disjoint.symm.mono_right (Finset.filter_subset _ _)
  refine ⟨A,hAX,hsize,H ∪ B,Finset.union_subset (hHG.trans hGE) (hBG.trans hGE),
    (hcov.union hcB hdis).mono (by have := Finset.card_le_card hAX; omega), ?_⟩
  have hout : On (E \ G) (S \ A) := GlobalBoundAux.retire_pocket h (hAX.trans hXT) (fun x hx => hn x (hAX hx))
  intro e he
  obtain ⟨heE,hnot⟩ := Finset.mem_sdiff.mp he
  by_cases heG : e ∈ G
  · have heH : e ∉ H := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnA : ¬ (e.1 ∈ A ∨ e.2 ∈ A) := fun hor => hnot (Finset.mem_union_right _
      (show e ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG,heH⟩,hor⟩))
    obtain ⟨helt,h₁,h₂⟩ := h e heE
    exact ⟨helt, Finset.mem_sdiff.mpr ⟨h₁,fun ha => hnA (Or.inl ha)⟩,
                 Finset.mem_sdiff.mpr ⟨h₂,fun ha => hnA (Or.inr ha)⟩⟩
  · exact hout e (Finset.mem_sdiff.mpr ⟨heE,heG⟩)

end EG
