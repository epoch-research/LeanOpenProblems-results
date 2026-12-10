import Submission.Base

/-! A parity-vector proof of the even-core reduction.  Among the subsets
of more than `|K|` remaining edges two have the same degree parities. Their
symmetric difference is a nonempty even graph. -/

namespace EG184.BP
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]

private theorem nbr_mono {X Y : Edges V} (h : X ⊆ Y) (K : Finset V) (v : V) :
    nbr X K v ⊆ nbr Y K v := by
  intro w hw
  obtain ⟨hk, he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hk, h he⟩

private theorem nbr_sdiff (X Y : Edges V) (K : Finset V) (v : V) :
    nbr (X \ Y) K v = nbr X K v \ nbr Y K v := by
  ext w; simp [nbr]; tauto

private theorem nbr_union (X Y : Edges V) (K : Finset V) (v : V) :
    nbr (X ∪ Y) K v = nbr X K v ∪ nbr Y K v := by
  ext w; simp [nbr]; tauto

private theorem nbr_disj {X Y : Edges V} (h : Disjoint X Y) (K : Finset V) (v : V) :
    Disjoint (nbr X K v) (nbr Y K v) := by
  apply disjoint_left.mpr
  intro w hw hw'
  exact disjoint_left.mp h (mem_filter.mp hw).2 (mem_filter.mp hw').2

private theorem even_subset (F : Edges V) (K : Finset V) (hn : K.card < F.card) :
    ∃ T ⊆ F, T.Nonempty ∧ ∀ v ∈ K, (nbr T K v).card % 2 = 0 := by
  classical
  let sig (S : Edges V) := K.filter (fun v => (nbr S K v).card % 2 = 1)
  have hc : K.powerset.card < F.powerset.card := by
    simpa only [card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) hn
  obtain ⟨U,hU,W,hW,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := sig) (fun S _ => mem_powerset.mpr (filter_subset _ _))
  have hu := mem_powerset.mp hU
  have hw := mem_powerset.mp hW
  let T := (U \ W) ∪ (W \ U)
  refine ⟨T, union_subset (sdiff_subset.trans hu) (sdiff_subset.trans hw), ?_, ?_⟩
  · by_contra! hempty
    apply hne
    apply Subset.antisymm <;> intro x hx <;> by_contra hnmem
    · have : x ∈ T := mem_union_left _ (mem_sdiff.mpr ⟨hx, hnmem⟩)
      simp [hempty] at this
    · have : x ∈ T := mem_union_right _ (mem_sdiff.mpr ⟨hx, hnmem⟩)
      simp [hempty] at this
  · intro v hv
    have he := Finset.ext_iff.mp heq v
    simp [sig, hv] at he
    have hd : Disjoint (U \ W) (W \ U) := by apply disjoint_left.mpr; grind
    rw [show T = _ from rfl, nbr_union, card_union_of_disjoint (nbr_disj hd K v),
      nbr_sdiff, nbr_sdiff, card_sdiff, card_sdiff, inter_comm (nbr W K v)]
    have h₁ := card_le_card (inter_subset_left (s₂ := nbr W K v) (s₁ := nbr U K v))
    have h₂ := card_le_card (inter_subset_right (s₂ := nbr W K v) (s₁ := nbr U K v))
    omega

/-- A largest even subgraph leaves at most `|K|` edges out. -/
theorem even_core (E : Edges V) (K : Finset V) :
    ∃ G ⊆ E, (E \ G).card ≤ K.card ∧ ∀ v ∈ K, (nbr G K v).card % 2 = 0 := by
  classical
  let good (G : Edges V) := ∀ v ∈ K, (nbr G K v).card % 2 = 0
  let C := E.powerset.filter good
  have hc (G) : G ∈ C ↔ G ⊆ E ∧ good G := by simp [C]
  have hempty : ∅ ∈ C := (hc _).2 ⟨empty_subset _, by simp [good, nbr]⟩
  obtain ⟨G,hG,hmax⟩ := C.exists_max_image card ⟨_, hempty⟩
  obtain ⟨hsub,hgood⟩ := (hc _).1 hG
  refine ⟨G,hsub,?_, hgood⟩
  by_contra! hlarge
  obtain ⟨T,hT,hn,hpar⟩ := even_subset (E \ G) K hlarge
  have hd : Disjoint G T := disjoint_left.mpr fun _ hg ht => (mem_sdiff.mp (hT ht)).2 hg
  have hp : good (G ∪ T) := by
    intro v hv
    rw [nbr_union, card_union_of_disjoint (nbr_disj hd K v)]
    have := hgood v hv
    have := hpar v hv
    omega
  have hh := hmax (G ∪ T) ((hc _).2 ⟨union_subset hsub (hT.trans sdiff_subset), hp⟩)
  rw [card_union_of_disjoint hd] at hh
  have := card_pos.mpr hn
  omega

end EG184.BP
