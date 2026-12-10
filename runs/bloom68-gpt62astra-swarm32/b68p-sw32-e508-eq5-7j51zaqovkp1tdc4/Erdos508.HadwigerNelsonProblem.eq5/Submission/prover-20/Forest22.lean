import FormalConjecturesUtil
/-! # Finite graph and local-finiteness adapters for the five-hue interface argument. -/
namespace Forest22
open SimpleGraph Set Filter Topology

universe u v
variable {V : Type u}

/-- A triangle specified by three adjacencies (hence automatically distinct). -/
def Tri (G : SimpleGraph V) : Prop := ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

/-- A nondegenerate square; the remaining noncoincidences follow from adjacency. -/
def Sq (G : SimpleGraph V) : Prop := ∃ a b c d, a ≠ c ∧ b ≠ d ∧
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

protected theorem Tri.mono {G H : SimpleGraph V} (h : G ≤ H) : Tri G → Tri H := by
  rintro ⟨a,b,c,hab,hbc,hca⟩; exact ⟨a,b,c,h hab,h hbc,h hca⟩
protected theorem Sq.mono {G H : SimpleGraph V} (h : G ≤ H) : Sq G → Sq H := by
  rintro ⟨a,b,c,d,h1,h2,hab,hbc,hcd,hda⟩; exact ⟨a,b,c,d,h1,h2,h hab,h hbc,h hcd,h hda⟩

/-- An ambient type can have arbitrarily many vertices, but on a support of at most four
active vertices every non-forest already carries a triangle or a square. -/
theorem tri_or_sq (G : SimpleGraph V) (I : Finset V)
    (hend : ∀ {a b}, G.Adj a b → a ∈ I) (hI : I.card ≤ 4)
    (hc : ¬G.IsAcyclic) : Tri G ∨ Sq G := by
  classical
  rw [isAcyclic_iff_free_cycleGraph] at hc
  push Not at hc
  obtain ⟨n, hn, h⟩ := hc
  obtain ⟨f⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at f
  have hmem (i : Fin (k+3)) : f i ∈ I := by
    apply hend (b := f (i+1)); apply f.toHom.map_adj
    exact cycleGraph_adj.mpr <| Or.inr (by abel)
  let g : Fin (k+3) → I := fun i => ⟨f i, hmem i⟩
  have hginj : Function.Injective g := fun a b h => f.injective (congrArg Subtype.val h)
  have hk : k+3 ≤ I.card := by simpa using Fintype.card_le_of_injective g hginj
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl|rfl
  · exact Or.inl ⟨f 0, f 1, f 2, f.toHom.map_adj (by decide),
      f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩
  · exact Or.inr ⟨f 0, f 1, f 2, f 3, (fun h => (by decide : (0:Fin 4) ≠ 2) (f.injective h)),
      (fun h => (by decide : (1:Fin 4) ≠ 3) (f.injective h)), f.toHom.map_adj (by decide),
      f.toHom.map_adj (by decide), f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩

/-- In the five-hue situation, use the forest test at full rank and the square test below
full rank. A triangle-free graph of genuine arm pairs is therefore a forest. -/
theorem armForest (G H : SimpleGraph (Fin 5)) (hsub : H ≤ G) (I : Finset (Fin 5))
    (hend : ∀ {a b}, G.Adj a b → a ∈ I) (htop : I=Finset.univ → G.IsAcyclic)
    (hnosq : I ≠ Finset.univ → ¬Sq G) (hnotri : ¬Tri H) : H.IsAcyclic := by
  by_cases hI : I=Finset.univ
  · exact (htop hI).anti hsub
  have hc : I.card ≤ 4 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI)
    simp at hlt; omega
  by_contra h
  exact (tri_or_sq H I (fun he => hend (hsub he)) hc h).elim hnotri (fun hs => hnosq hI (hs.mono hsub))

section Topology
variable {X : Type v} [TopologicalSpace X]

/-- Finite, closed membership sets make the finite active palette upper semicontinuous. -/
theorem active_usc [Finite V] (I : X → Finset V)
    (hclosed : ∀ a, IsClosed {p | a ∈ I p}) (p : X) : ∀ᶠ q in 𝓝 p, I q ⊆ I p := by
  classical
  change ∀ᶠ q in 𝓝 p, ∀ a, a ∈ I q → a ∈ I p
  apply eventually_all.mpr; intro a
  by_cases ha : a ∈ I p
  · exact Eventually.of_forall fun _ _ => ha
  · filter_upwards [(hclosed a).isOpen_compl.mem_nhds ha] with q h h'; exact (h h').elim

/-- Finite, closed edge domains make the graph with isolated inactive colors upper
semicontinuous in the edge-inclusion order. -/
theorem graph_usc [Finite V] (G : X → SimpleGraph V)
    (hclosed : ∀ a b, IsClosed {p | (G p).Adj a b}) (p : X) : ∀ᶠ q in 𝓝 p, G q ≤ G p := by
  classical
  suffices h : ∀ᶠ q in 𝓝 p, ∀ a b, (G q).Adj a b → (G p).Adj a b by
    filter_upwards [h] with q hq; exact fun {a b} hab => hq a b hab
  apply eventually_all.mpr; intro a; apply eventually_all.mpr; intro b
  by_cases hab : (G p).Adj a b
  · exact Eventually.of_forall fun _ _ => hab
  · filter_upwards [(hclosed a b).isOpen_compl.mem_nhds hab] with q h h'; exact (h h').elim

/-- The cyclic locus; use the spanning graph on all five hues, with inactive hues isolated. -/
def cyclic (G : X → SimpleGraph V) : Set X := {p | ¬(G p).IsAcyclic}

theorem cyclic_closed (G : X → SimpleGraph V) (hG : ∀ p, ∀ᶠ q in 𝓝 p, G q ≤ G p) :
    IsClosed (cyclic G) := by
  apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr
  intro p hp; have hp' : (G p).IsAcyclic := Classical.not_not.mp hp
  filter_upwards [hG p] with q h; exact fun hq => hq (hp'.anti h)

/-- Isolated centers for each outsider hue isolate every cyclic point even before
assuming a uniform isolation radius or any local finiteness of the threefold locus. -/
theorem cyclic_discrete (G : X → SimpleGraph V) (I : X → Finset V) (sat : V → X → Prop)
    (hI : ∀ p, ∀ᶠ q in 𝓝 p, I q ⊆ I p)
    (hmiss : ∀ p ∈ cyclic G, ∃ i, i ∉ I p)
    (hsat : ∀ p ∈ cyclic G, ∀ i ∉ I p, sat i p)
    (hiso : ∀ p i, sat i p → ∀ᶠ q in 𝓝 p, sat i q → q=p) : IsDiscrete (cyclic G) := by
  classical
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp; obtain ⟨i,hi⟩ := hmiss p hp
  have ev : ∀ᶠ q in 𝓝 p, q ∈ cyclic G → q=p := by
    filter_upwards [hI p, hiso p i (hsat p hp i hi)] with q hq hq' hc
    exact hq' (hsat q hc i (fun h => hi (hq h)))
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp ev
  refine ⟨U,hUo,Set.ext fun q => ?_⟩
  constructor
  · exact fun h => Set.mem_singleton_iff.mpr (hU h.1 h.2)
  · rintro rfl; exact ⟨hpU,hp⟩

theorem finite_cyclic_on_compact (G : X → SimpleGraph V) (hc : IsClosed (cyclic G))
    (hd : IsDiscrete (cyclic G)) {Q : Set X} (hQ : IsCompact Q) : (Q ∩ cyclic G).Finite :=
  (hQ.inter_right hc).finite (hd.mono Set.inter_subset_right)

/-- Direct application of the five-hue shell facts. If the full-rank link is a forest,
all other links have no squares, and a triangle saturates each missing hue, then the
cyclic locus is closed and discrete. -/
theorem cyclic_regular (G : X → SimpleGraph (Fin 5)) (I : X → Finset (Fin 5)) (sat : Fin 5 → X → Prop)
    (hG : ∀ a b, IsClosed {p | (G p).Adj a b}) (hI : ∀ a, IsClosed {p | a ∈ I p})
    (hact : ∀ p {a b}, (G p).Adj a b → a ∈ I p)
    (htop : ∀ p, I p=Finset.univ → (G p).IsAcyclic)
    (hnosq : ∀ p, I p ≠ Finset.univ → ¬Sq (G p))
    (htri : ∀ p, Tri (G p) → ∀ i ∉ I p, sat i p)
    (hiso : ∀ p i, sat i p → ∀ᶠ q in 𝓝 p, sat i q → q=p) :
    IsClosed (cyclic G) ∧ IsDiscrete (cyclic G) := by
  have hm (p : X) (hp : p ∈ cyclic G) : I p ≠ Finset.univ := fun h => hp (htop p h)
  refine ⟨cyclic_closed _ (graph_usc G hG),cyclic_discrete G I sat (active_usc I hI) ?_ ?_ hiso⟩
  · intro p hp
    by_contra! h
    exact hm p hp (Finset.eq_univ_of_forall h)
  · intro p hp i hi
    have hc : (I p).card ≤ 4 := by
      have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (hm p hp))
      simp at hlt; omega
    exact htri p ((tri_or_sq _ _ (hact p) hc hp).resolve_right (hnosq p (hm p hp))) i hi
end Topology
end Forest22
#print axioms Forest22.armForest
#print axioms Forest22.cyclic_regular
