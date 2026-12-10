import Mathlib

/-! # Transfer of honest links across compact-window fragment maps -/
namespace HN.ClipHonest
open Set Topology SimpleGraph
variable {E X V I : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- Honest pair link, on any topological domain and finite or infinite label set. -/
def graph (F : I → Set E) (p : E) : SimpleGraph I where
  Adj i j := i ≠ j ∧ p ∈ closure {x | {k | x ∈ F k} = ({i,j} : Set I)}
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem adj_mem {F : V → Set X} (hcl : ∀ v, IsClosed (F v))
    {x : X} {i j : V} (h : (graph F x).Adj i j) : x ∈ F i := by
  apply closure_minimal _ (hcl i) h.2
  intro z hz; change {v | z ∈ F v} = ({i,j} : Set V) at hz
  change i ∈ {v | z ∈ F v}; simp [hz]

theorem adj_map {G : I → Set E} {F : V → Set X} {φ : X → E} (hφ : Continuous φ)
    (col : V → I) (hcl : ∀ v, IsClosed (F v))
    (hmap : ∀ x, col '' {v | x ∈ F v} = {i | φ x ∈ G i})
    (hinj : ∀ x, InjOn col {v | x ∈ F v}) {x : X} {v w : V} (h : (graph F x).Adj v w) :
    (graph G (φ x)).Adj (col v) (col w) := by
  refine ⟨fun hh ↦ h.1 <| hinj x (adj_mem hcl h) (adj_mem hcl h.symm) hh, ?_⟩
  apply hφ.closure_preimage_subset _ (closure_mono _ h.2)
  intro y hy
  change {v' | y ∈ F v'} = ({v,w} : Set V) at hy
  change {i | φ y ∈ G i} = ({col v,col w} : Set I)
  rw [← hmap y, hy]
  exact Set.image_pair col v w

theorem acyclic_map {G : I → Set E} {F : V → Set X} {φ : X → E} (hφ : Continuous φ)
    (col : V → I) (hcl : ∀ v, IsClosed (F v))
    (hmap : ∀ x, col '' {v | x ∈ F v} = {i | φ x ∈ G i})
    (hinj : ∀ x, InjOn col {v | x ∈ F v}) (x : X) (hG : (graph G (φ x)).IsAcyclic) :
    (graph F x).IsAcyclic := by
  apply isAcyclic_iff_free_cycleGraph.mpr
  intro n hn ⟨c⟩
  apply isAcyclic_iff_free_cycleGraph.mp hG n hn
  have hm (i : Fin n) : x ∈ F (c i) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    replace hk : n = k+2 := by omega
    subst n; refine adj_mem hcl (c.toHom.map_rel' (show (cycleGraph (k+2)).Adj i (i+1) from ?_))
    exact cycleGraph_adj.mpr (.inr (by simp))
  refine ⟨⟨⟨fun i ↦ col (c i), fun z ↦ adj_map hφ col hcl hmap hinj (c.toHom.map_rel' z)⟩, ?_⟩⟩
  intro i j h
  exact c.injective (hinj x (hm i) (hm j) h)

omit [TopologicalSpace E] in
/-- `col` identifies the active fragments with the honest original labels at every point
in `Q`. The relation remains exact when further restricting the domain to ANY subset of Q. -/
theorem fragment_masks {G : I → Set E} {F : V → Set E} (col : V → I) (Q : Set E)
    (hfull : ∀ i, (⋃ j ∈ {j | col j = i}, F j) = Q ∩ G i)
    (hs : ∀ j k, j ≠ k → col j = col k → Disjoint (F j) (F k)) (x : E) (hx : x ∈ Q) :
    col '' {v | x ∈ F v} = {i | x ∈ G i} ∧ InjOn col {v | x ∈ F v} := by
  refine ⟨?_, fun j hj k hk h ↦ by_contra (fun hne ↦ (hs j k hne h).le_bot ⟨hj,hk⟩)⟩
  ext i; constructor
  · rintro ⟨j,hj,rfl⟩
    have hxU : x ∈ ⋃ v ∈ {v | col v = col j}, F v := mem_iUnion₂.mpr ⟨j,rfl,hj⟩
    rw [hfull] at hxU; exact hxU.2
  · intro hi
    have hxU : x ∈ ⋃ v ∈ {v | col v = i}, F v := hfull i ▸ ⟨hx,hi⟩
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hxU; exact ⟨j,hj',hj⟩

theorem acyclic_fragments {G : I → Set E} {F : V → Set E} (col : V → I) (Q : Set E)
    (hfull : ∀ i, (⋃ j ∈ {j | col j = i}, F j) = Q ∩ G i)
    (hs : ∀ j k, j ≠ k → col j = col k → Disjoint (F j) (F k)) (hF : ∀ j, IsClosed (F j))
    (S : Set E) (hSQ : S ⊆ Q) (p : S) (hp : (graph G p.val).IsAcyclic) :
    (graph (fun j ↦ Subtype.val ⁻¹' F j) p).IsAcyclic :=
  acyclic_map continuous_subtype_val col (fun i ↦ (hF i).preimage continuous_subtype_val)
    (fun x ↦ (fragment_masks col Q hfull hs x.val (hSQ x.prop)).1)
    (fun x ↦ (fragment_masks col Q hfull hs x.val (hSQ x.prop)).2) p hp

omit [TopologicalSpace E] in
/-- Trace locus of multiplicity at least three. -/
def triple (F : I → Set E) : Set E :=
  {x | ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ∈ F a ∧ x ∈ F b ∧ x ∈ F c}

theorem td_map {G : I → Set E} {F : V → Set X} {φ : X → E} (hφ : Continuous φ)
    (hφi : Function.Injective φ) (col : V → I)
    (hmap : ∀ x, col '' {v | x ∈ F v} = {i | φ x ∈ G i})
    (hinj : ∀ x, InjOn col {v | x ∈ F v}) (hT : IsTotallyDisconnected (triple G)) :
    IsTotallyDisconnected (triple F) := by
  apply isTotallyDisconnected_of_image hφ.continuousOn hφi
  have hsub : φ '' triple F ⊆ triple G := by
    rintro _ ⟨x,⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩,rfl⟩
    have h (v : V) (hv : x ∈ F v) : φ x ∈ G (col v) := by
      change col v ∈ {i | φ x ∈ G i}; rw [← hmap x]; exact ⟨v,hv,rfl⟩
    exact ⟨col a,col b,col c,fun H ↦ hab (hinj x ha hb H),fun H ↦ hac (hinj x ha hc H),
      fun H ↦ hbc (hinj x hb hc H),h _ ha,h _ hb,h _ hc⟩
  exact fun _ hW hcon ↦ hT _ (hW.trans hsub) hcon

theorem td_fragments {G : I → Set E} {F : V → Set E} (col : V → I) (Q : Set E)
    (hfull : ∀ i, (⋃ j ∈ {j | col j = i}, F j) = Q ∩ G i)
    (hs : ∀ j k, j ≠ k → col j = col k → Disjoint (F j) (F k))
    (S : Set E) (hSQ : S ⊆ Q) (hT : IsTotallyDisconnected (triple G)) :
    IsTotallyDisconnected (triple (E := S) (fun j ↦ Subtype.val ⁻¹' F j)) :=
  td_map continuous_subtype_val Subtype.val_injective col
    (fun x ↦ (fragment_masks col Q hfull hs x.val (hSQ x.prop)).1)
    (fun x ↦ (fragment_masks col Q hfull hs x.val (hSQ x.prop)).2) hT

end HN.ClipHonest