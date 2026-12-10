import Submission.PortValley
import Submission.CapLock

/-!
# From port planting to book locking

Numbering the pages of a `CapLock.Book` produces a `Ports.RootBook` on exactly
its off-root footprint. Thus packed richness implies the fresh-book property
used by port planting, while a lock against all indexed books implies a lock
against the original books. The two wedge statistics count ordered pairs of
*distinct* endpoints, weighted by their number of rich common witnesses.
-/

noncomputable section
namespace E713.PortCapBridge
open Finset

section Comparisons

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private def bookLabel {r : V} (b : CapLock.Book G r) : Ports.BookSlots → V
  | .inl _ => b.hub
  | .inr (.inl i) => (b.pageAt G i).val.1
  | .inr (.inr i) => (b.pageAt G i).val.2

private theorem image_bookLabel {r : V} (b : CapLock.Book G r) :
    univ.image (bookLabel G b) = b.offRoot := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [CapLock.Book.offRoot, mem_insert, mem_biUnion, CapLock.ends, mem_singleton] at hz
    apply mem_image.mpr
    rcases hz with rfl | ⟨p, hp, hz⟩
    · exact ⟨Ports.hubIx, mem_univ _, rfl⟩
    · obtain ⟨i, hi⟩ := (b.pageAt G).surjective ⟨p, hp⟩
      have he : (b.pageAt G i).val = p := congrArg Subtype.val hi
      rcases hz with rfl | rfl
      · exact ⟨Ports.nearIx i, mem_univ _, congrArg Prod.fst he⟩
      · exact ⟨Ports.farIx i, mem_univ _, congrArg Prod.snd he⟩
  · exact card_image_le.trans (by simp [Ports.BookSlots, b.card_offRoot G])

/-- Index a book by the hub, fourteen first interiors, and fourteen second interiors. -/
def rootBook {r : V} (b : CapLock.Book G r) : Ports.RootBook G r where
  site := ⟨bookLabel G b, by
    have hc : (univ.image (bookLabel G b)).card = (univ : Finset Ports.BookSlots).card := by
      simp [image_bookLabel, b.card_offRoot G, Ports.BookSlots]
    intro i j h
    exact (card_image_iff.mp hc) (mem_univ i) (mem_univ j) h⟩
  root_ne j h := b.root_notMem (by
    rw [← image_bookLabel G b]
    exact mem_image.mpr ⟨j, mem_univ _, h.symm⟩)
  central := b.spine
  near_adj i := (b.page _ (b.pageAt G i).property).1
  rung i := (b.page _ (b.pageAt G i).property).2.1
  far_adj i := (b.page _ (b.pageAt G i).property).2.2.1

@[simp] theorem rootBook_foot {r : V} (b : CapLock.Book G r) :
    (rootBook G b).foot = b.offRoot := by
  rw [Ports.RootBook.foot, map_eq_image]
  exact image_bookLabel G b

/-- A packing supplies the indexed book avoiding each forbidden set of size `< 1815`. -/
theorem rich_to_ports {r : V} (h : CapLock.Rich G r) : Ports.Rich G r := by
  intro F hF
  obtain ⟨b, hb⟩ := h.avoids G F hF
  exact ⟨rootBook G b, by simpa only [rootBook_foot] using hb⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- The classical relation finset and the graph's native neighbor finsets count the same labels. -/
theorem cdeg_eq_codeg (x y : V) : Ports.cdeg G.Adj x y = CapLock.codeg G x y := by
  have h : Ports.joint G.Adj x y = CapLock.common G x y := by
    ext z; rw [Ports.mem_joint, CapLock.mem_common]
  exact congrArg Finset.card h

theorem locked_to_cap {K : ℕ} (h : Ports.Locked G K) : CapLock.Locked G K := by
  intro r s hs b
  rw [← rootBook_foot G b]
  exact h r s hs.1 (by rw [cdeg_eq_codeg]; exact hs.2) (rootBook G b)

/-- Richness is required of the common witness, not of either endpoint. -/
theorem richCommon_subset (x y : V) :
    CapLock.richCommon G (CapLock.Rich G) x y ⊆ Ports.joint (Ports.richRel G) x y := by
  classical
  intro z hz
  rw [CapLock.richCommon, mem_filter, CapLock.mem_common] at hz
  have hr := rich_to_ports G hz.2
  exact Ports.mem_joint.mpr ⟨⟨hz.1.1, hr⟩, hz.1.2, hr⟩

theorem richWedgeMass_le :
    CapLock.richWedgeMass G (CapLock.Rich G) ≤ Ports.wedgeMass (Ports.richRel G) 2 := by
  unfold CapLock.richWedgeMass Ports.wedgeMass
  apply sum_le_sum; intro x _
  apply le_trans _ (sum_le_sum_of_subset (erase_subset x univ))
  apply sum_le_sum; intro y hy
  have hc : (CapLock.richCommon G (CapLock.Rich G) x y).card ≤ Ports.cdeg (Ports.richRel G) x y :=
    card_le_card (richCommon_subset G x y)
  by_cases h : 2 ≤ (CapLock.richCommon G (CapLock.Rich G) x y).card
  · rw [if_pos h, if_pos ⟨(mem_erase.mp hy).1.symm, h.trans hc⟩]
    exact hc
  · rw [if_neg h]; exact Nat.zero_le _

/-- Convert a port lock after isolation and charge only edges incident to the cut. -/
theorem isolated_locked_loss (S : Finset V) {K D : ℕ} (h : Ports.Locked (Ports.packageIsolate G S) K)
    (hd : ∀ v ∈ S, G.degree v ≤ D) :
    CapLock.Locked (Ports.packageIsolate G S) K ∧
      G.edgeFinset.card - (Ports.packageIsolate G S).edgeFinset.card ≤ S.card * D :=
  ⟨locked_to_cap _ h, Ports.packageIsolate_edge_loss_le G S hd⟩

end Comparisons

universe u

/-- Uniformly at degree scale `D² ≤ C n`, the mass of ordered wedges with two
or more packed-rich common witnesses is less than `n²/B` in a `J`-free host. -/
theorem small_rich_mass (C B : ℕ) (hc : 0 < C) (hb : 0 < B) : ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    N ≤ Fintype.card V → D^2 ≤ C * Fintype.card V → (∀ v, G.degree v ≤ D) → J.Free G →
    B * CapLock.richWedgeMass G (CapLock.Rich G) < (Fintype.card V)^2 := by
  obtain ⟨N, hN⟩ := Ports.small_rich_mass.{u} C B hc hb
  refine ⟨N, ?_⟩
  intro V _ _ G _ D hn hd hdeg hJ
  exact (Nat.mul_le_mul_left B (richWedgeMass_le G)).trans_lt (hN G D hn hd hdeg hJ)

/-- Isolate fewer than `n/B` labels to lock the remaining graph at threshold
`K`, losing at most `S.card * D` unordered edges. Isolation keeps the vertex
type and uses the adjacency decision procedure induced from the caller's. -/
theorem small_locked_cut (C B B₀ : ℕ) (hc : 0 < C) (hb : 0 < B) (hb₀ : 0 < B₀) : ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D K : ℕ),
    N ≤ Fintype.card V → D^2 ≤ C * Fintype.card V → (∀ v, G.degree v ≤ D) →
    Fintype.card V ≤ B₀ * K^2 → 62 ≤ K → J.Free G → ∃ S : Finset V, B * S.card < Fintype.card V ∧
      CapLock.Locked (Ports.packageIsolate G S) K ∧
      G.edgeFinset.card - (Ports.packageIsolate G S).edgeFinset.card ≤ S.card * D := by
  obtain ⟨N, hN⟩ := Ports.small_locked_cut.{u} C B B₀ hc hb hb₀
  refine ⟨N, ?_⟩
  intro V _ _ G _ D K hn hd hdeg hscale hK hJ
  obtain ⟨S, hS, hl⟩ := hN G D K hn hd hdeg hscale hK hJ
  exact ⟨S, hS, isolated_locked_loss G S hl (fun v _ => hdeg v)⟩

#print axioms small_rich_mass
#print axioms small_locked_cut

end E713.PortCapBridge
