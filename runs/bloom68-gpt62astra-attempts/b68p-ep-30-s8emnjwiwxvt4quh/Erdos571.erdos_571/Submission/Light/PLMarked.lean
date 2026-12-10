import Submission.Light.PLPortLaw
import Submission.Light.PLPositions
import Submission.Light.PLThree
import Submission.Light.PLAlign

/-! # Oriented pages in the graph of retained bad-port arcs -/
namespace PP.PL
open Finset SimpleGraph
noncomputable section
open Classical
variable {U : Page} {V : Type} [Fintype V]

theorem vertex_incident (hk : 0<U.k) {p : Pos} (hp : p∈U.vertices) : ∃ e∈U.edges, e.1=p ∨ e.2=p := by
  have hub i (hi : i∈U.hubs) : (Pos.hub i,Pos.direct i)∈U.edges := mem_union_left _ (mem_image_of_mem _ hi)
  have seg l (hl : l∈U.links) s (hs : s<U.k) : (l.atPos U.k s,l.atPos U.k (s+1))∈U.edges :=
    mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr hs)⟩)
  cases p with
  | hub i => exact ⟨_,hub i ((has_hub ..).mp hp),Or.inl rfl⟩
  | direct i => exact ⟨_,hub i ((has_direct ..).mp hp),Or.inr rfl⟩
  | tip i j => exact ⟨_,seg (.arm i j) ((has_arm ..).mpr ((has_tip ..).mp hp)) (U.k-1) (by omega),Or.inr (by simp [Nat.sub_add_cancel hk,at_last _ hk])⟩
  | mid l s => obtain ⟨hl,h₁,h₂⟩ := (has_mid ..).mp hp; exact ⟨_,seg l hl s h₂,Or.inl (by simp [Link.atPos,show s≠0 by omega,h₂.ne])⟩

/-- Symmetrize arcs only after selecting a single port side. -/
private def graphOfArcs (E : Finset (V×V)) (ne : ∀ p∈E, p.1≠p.2) : SimpleGraph V where
  Adj x y := (x,y)∈E ∨ (y,x)∈E
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => (ne (x,x) (h.elim id id)) rfl⟩

/-- The port witness found at its *own* root is violated, even though there
is no single forbidden set or neighbour list shared by all bad vertices. -/
theorem marked_subgraph (hk : 0<U.k) {s g : ℕ} (hs : 0<s) (hg : g∈U.hubs) (G : SimpleGraph V) (col : V→Bool)
    (hc : Proper G col) (side : Bool) (S F : V→Finset V) (Z : Finset V) (E : Finset (V×V))
    (arcSpec : ∀ p∈E, G.Adj p.1 p.2 ∧ col p.1=side ∧ p.1∈Z ∧ p.2∈Z ∧ p.2∈S p.1 ∧ Disjoint (F p.1) Z)
    (impossible : ∀ p∈E, ¬∃ f : Fin s→Pos→V, Fits U s G f ∧ (∀ i, f i (.direct g)=p.1 ∧ f i (.hub g)∈S p.1) ∧
      ∀ i x, x∈U.vertices → f i x∉F p.1) : ∃ H ≤ G, E.card≤H.edgeFinset.card ∧ ∃ b, ¬Oriented U s H col b := by
  let H := graphOfArcs E (fun p hp => (arcSpec p hp).1.ne)
  have sub : H≤G := by intro x y h; rcases h with h|h; exacts [(arcSpec _ h).1,(arcSpec _ h).1.symm]
  have hp : Proper H col := fun _ _ he => hc (sub he)
  refine ⟨H,sub,?_,flipN (depth U (.direct g)) side,?_⟩
  · rw [← arc_eq H col side hp]; apply card_le_card; intro p he
    exact mem_filter.mpr ⟨mem_univ _,(arcSpec _ he).2.1,Or.inl he⟩
  rintro ⟨f,fit,tint⟩
  let i₀ : Fin s := ⟨0,hs⟩
  let z := f i₀ (.direct g)
  have zcol : col z=side := by
    rw [show z=f i₀ (.direct g) from rfl,page_side hk hp (fit.1 i₀) ((has_direct ..).mpr hg),tint]
    simp [flip_mod_two]; split_ifs <;> simp
  have cut i : f i (.direct g)=z := (fit.2 i i₀ _ ((has_direct ..).mpr hg) _ ((has_direct ..).mpr hg)).mpr ⟨rfl,Or.inr trivial⟩
  have ez i : (z,f i (.hub g))∈E := by
    have h := fit.1 i _ (mem_union_left _ (mem_image_of_mem (fun j => (Pos.hub j,Pos.direct j)) hg))
    change (f i (.hub g),f i (.direct g))∈E ∨ (f i (.direct g),f i (.hub g))∈E at h
    rw [cut] at h; apply h.resolve_left; intro he
    exact hc (arcSpec _ he).1 ((arcSpec _ he).2.1.trans zcol.symm)
  have kept {x y} (hh : H.Adj x y) : x∈Z ∧ y∈Z := by
    rcases hh with hh|hh
    · exact ⟨(arcSpec _ hh).2.2.1,(arcSpec _ hh).2.2.2.1⟩
    · exact ⟨(arcSpec _ hh).2.2.2.1,(arcSpec _ hh).2.2.1⟩
  apply impossible (z,f i₀ (.hub g)) (ez i₀)
  refine ⟨f,⟨fun i e he => sub (fit.1 i e he),fit.2⟩,fun i => ⟨cut i,(arcSpec _ (ez i)).2.2.2.2.1⟩,?_⟩
  intro i x hx hF; obtain ⟨e,he,ex⟩ := vertex_incident hk hx; have h := kept (fit.1 i e he)
  apply disjoint_left.mp (arcSpec _ (ez i₀)).2.2.2.2.2 hF; rcases ex with rfl|rfl <;> tauto

end
end PP.PL
