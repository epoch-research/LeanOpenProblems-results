import Submission.E571.FlagGeometryFull
import Submission.E571.FlagGeometryDescent

/-! # The three geometric cases for cut flags

* `flagRare_cellSet_of_socket` handles a full actual flag sampled on its
  own decorated frame, and `prefix_flagRare_cellSet` supplies its socket input.
* `flagRare_of_hub_notMem` transports the rooted flag **and** the rooted frame
  from the child when the hub is absent.
* `exists_growth_cutSide` chooses a whole oriented side at an outside cell;
  `flagRare_id_on_growth_side` gives the ordinary lower-height tests in the
  **parent's** role space. `flagRare_or_cutSide` combines the three cases.

No side-fiber estimates, successor construction, or growth induction are
assumed here. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {I S : Finset K.A} {v u : K.A}

/-- A connected region reaching the outside endpoint, but not the inside
endpoint, is disjoint from the entire side. Otherwise a walk *in the
region* would have to cross the unique boundary edge. -/
theorem Boundary.disjoint_region (b : Boundary K.D S v u) (hI : K.Region I)
    (hu : u ∈ I) (hv : v ∉ I) : Disjoint I S := by
  apply Finset.disjoint_left.mpr; intro x hx hxS
  obtain ⟨p⟩ := hI.conn ⟨x,hx⟩ ⟨u,hu⟩
  obtain ⟨d,_,hd,he⟩ := p.exists_boundary_dart {a | a.val ∈ S} hxS b.outer
  have e : d.fst.val = v := (b.only_edge hd he d.adj).1
  exact hv (e ▸ d.fst.prop)

/-- Take the first edge leaving `I` on a path *in the cell graph*. Thus
`v` is an outside cell, not just an arbitrary neighbor (possibly a terminal).
The side selected by the witness is literally `cutSide v u`. -/
theorem exists_growth_cutSide (hI : K.Region I) (proper : I ≠ K.cellSet) :
    ∃ v u, K.Growth I (K.cutSide v u) v u := by
  have sub : I ⊆ K.cellSet := fun x hx => (K.mem_cellSet x).mpr (hI.cells x hx)
  obtain ⟨a,ha⟩ := hI.nonempty
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ K.cellSet, z ∉ I := by
    by_contra! h; exact proper (sub.antisymm (fun x hx => h x hx))
  obtain ⟨p⟩ := (K.cellSet_region ⟨a,sub ha⟩).conn ⟨a,sub ha⟩ ⟨z,hz⟩
  obtain ⟨d,_,hu,hv⟩ := p.exists_boundary_dart {x | x.val ∈ I} ha hz'
  have adj : K.D.Adj d.snd.val d.fst.val := d.adj.symm
  have b := K.cutSide_boundary adj
  exact ⟨d.snd.val,d.fst.val,b,b.disjoint_region K hI hu hv,hu,(K.mem_cellSet _).mp d.snd.prop⟩

section Join
variable {s k : ℕ} (hs : 2 ≤ s) {β : ℝ} (H : HostSeq β)
local notation "P" => K.join s hs

/-- Ready for the ordinary-side deletion test: every tested `J` is rare
with `id` in the **parent**, given only ordinary child rarity. Disjointness
keeps the hub out of `J`. Missing `v` is needed later to embed all incident
bonds inside the side, not for this rarity transport itself. -/
theorem flagRare_id_on_growth_side (hk : 0 < k) (child : ∀ T, K.Region T → K.FlagRare k H T id)
    {I S : Finset (P).A} {v u : (P).A} (hub : K.hub s ∈ I) (g : (P).Growth I S v u) :
    ∀ J, (P).Region J → J ⊆ S → v ∉ J → (P).FlagRare k H J id :=
  fun _ hJ sub _ => K.flagRare_id_of_hub_notMem hs H hk child hJ
    (fun h => Finset.disjoint_left.mp g.disj hub (sub h))

/-- After the full and away-from-hub transfers the only remaining case is
strict growth at a specified boundary. It comes with all ordinary child
rarities at the appropriate parent labels. -/
theorem flagRare_or_cutSide (hk : 2 ≤ k) {I : Finset (P).A} (hI : (P).Region I)
    {σ : (P).A → (P).A} (hσ : (P).Decoration I σ)
    (socket : ∀ {X : Type} [Finite X] {F : SimpleGraph X} {p : (P).A → X},
      SocketScaffold (P) F p → ∃ A, H.Rare F (fun i f => (P).FullAmple k (H.G i) A (f ∘ p)))
    (child : ∀ T, K.Region T → ∀ τ, K.Decoration T τ → K.FlagRare k H T τ) :
    (P).FlagRare k H I σ ∨
      (K.hub s ∈ I ∧ I ≠ (P).cellSet ∧ ∃ v u, (P).Growth I ((P).cutSide v u) v u ∧
        ∀ J, (P).Region J → J ⊆ (P).cutSide v u → v ∉ J → (P).FlagRare k H J id) := by
  by_cases full : I = (P).cellSet
  · subst I; exact .inl ((P).flagRare_cellSet_of_socket H hk hI hσ socket)
  by_cases hub : K.hub s ∈ I
  · obtain ⟨v,u,g⟩ := (P).exists_growth_cutSide hI full
    exact .inr ⟨hub,full,v,u,g,K.flagRare_id_on_growth_side hs H (by omega)
      (fun T hT => child T hT id (K.decoration_id T)) hub g⟩
  · exact .inl (K.flagRare_of_hub_notMem hs H (by omega) child hI hub hσ)

end Join
end Erdos571.Upper.Kernel
