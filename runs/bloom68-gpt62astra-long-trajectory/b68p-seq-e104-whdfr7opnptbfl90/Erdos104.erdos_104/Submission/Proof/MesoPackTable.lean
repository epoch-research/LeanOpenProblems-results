import Submission.Proof.MesoPackFinite
import Submission.Proof.CrossPowerIso

/-! # Physical, restrictable tables of unit triples

Site and pin keys are numerical points of the real plane, not abstract copies.
There is exactly one ordered mark at each member of `sites`; nothing requires
that the three assigned witnesses are its *only* unit neighbours.
-/
namespace MesoPack
noncomputable section
open Finset
open scoped Classical

structure Table where
  pins : Finset ℂ
  sites : Finset ℂ
  w : ℂ → Fin 3 → ℂ
  pin_mem : ∀ h ∈ sites, ∀ i, w h i ∈ pins
  distinct : ∀ h ∈ sites, Function.Injective (w h)
  incident : ∀ h ∈ sites, ∀ i, dist h (w h i) = 1

namespace Table
variable (T : Table)

def key (h : ℂ) := univ.image (T.w h)

theorem key_card {h : ℂ} (hh : h ∈ T.sites) : (T.key h).card = 3 := by
  simp [key,card_image_of_injective _ (T.distinct h hh)]

theorem key_mem {h p : ℂ} (hh : h ∈ T.sites) (hp : p ∈ T.key h) : p ∈ T.pins := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact T.pin_mem h hh i

theorem dist_of_key {h p : ℂ} (hh : h ∈ T.sites) (hp : p ∈ T.key h) : dist h p = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact T.incident h hh i

theorem used_subset {s : Finset ℂ} (hs : s ⊆ T.sites) : used T.key s ⊆ T.pins := by
  intro p hp; obtain ⟨h,hh,hk⟩ := mem_biUnion.mp hp; exact T.key_mem (hs hh) hk

theorem sparse : PairSparse T.key T.sites := by
  refine ⟨fun e he => by rw [T.key_card he]; decide, fun p q hn => ?_⟩
  apply Audit104.CrossPower.two_circle_card_le_two (r := 1) (s := 1) hn
  intro e he; obtain ⟨hs,hp,hq⟩ := mem_filter.mp he
  exact ⟨T.dist_of_key hs hp,T.dist_of_key hs hq⟩

/-- At a pin, each marked triple contributes two *other* witnesses, and
any other pin can contribute to at most two such sites. -/
theorem degree_le {p : ℂ} (hp : p ∈ T.pins) : degree T.key T.sites p ≤ T.pins.card-1 := by
  let S := T.sites.filter (fun z => p ∈ T.key z)
  let V := T.pins.erase p
  let r (z q : ℂ) := q ∈ T.key z
  have lo (z : ℂ) (hz : z ∈ S) : 2 ≤ (V.bipartiteAbove r z).card := by
    obtain ⟨hz,hk⟩ := mem_filter.mp hz
    have hsub : (T.key z).erase p ⊆ V.bipartiteAbove r z := by
      intro q hq; obtain ⟨hne,hm⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,T.key_mem hz hm⟩,hm⟩
    simpa [card_erase_of_mem hk,T.key_card hz] using card_le_card hsub
  have hi (q : ℂ) (hq : q ∈ V) : (S.bipartiteBelow r q).card ≤ 2 := by
    simpa [S,bipartiteBelow,r,filter_filter] using T.sparse.pair p q (mem_erase.mp hq).1.symm
  simpa [V,S,degree,card_erase_of_mem hp] using
    Nat.le_of_mul_le_mul_right (card_mul_le_card_mul r lo hi) (by decide : 0 < 2)

theorem sites_le : T.sites.card ≤ T.pins.card^2 :=
  T.sparse.square.trans (Nat.pow_le_pow_left (card_le_card (T.used_subset Subset.rfl)) 2)

/-- Restrict just the assigned marks; retain exactly their used physical pins. -/
def restrict (s : Finset ℂ) (hs : s ⊆ T.sites) : Table where
  pins := used T.key s
  sites := s
  w := T.w
  pin_mem h hh i := mem_biUnion.mpr ⟨h,hh,mem_image_of_mem _ (mem_univ i)⟩
  distinct h hh := T.distinct h (hs hh)
  incident h hh := T.incident h (hs hh)

/-- The initial dense-parent cleanup of §1, as an optional application of
current-degree pruning. The packing theorem itself does not need this step. -/
theorem dense_core {ε : ℝ} (he : 0 ≤ ε) {n : ℕ} (hn : T.pins.card ≤ n)
    (hm : ε*(n:ℝ)^2 ≤ T.sites.card) : ∃ s : Finset ℂ, ∃ hs : s ⊆ T.sites,
    (ε/2)*(n:ℝ)^2 ≤ s.card ∧ ∀ p ∈ (T.restrict s hs).pins, (ε/2)*n ≤ degree T.key s p := by
  have hd : 0 ≤ (ε/2)*n := by positivity
  obtain ⟨s,hs,hl,hd'⟩ := prune T.key T.sites _ hd
  have hN : ((used T.key T.sites).card : ℝ) ≤ n :=
    Nat.cast_le.mpr ((card_le_card (T.used_subset Subset.rfl)).trans hn)
  exact ⟨s,hs,by nlinarith only [hl,hm,mul_le_mul_of_nonneg_left hN hd],hd'⟩

end Table

/-- The actual child table of an entry of a packing, with the original ordered keys. -/
def Pieces.child {T : Table} {m d v l : ℝ} (P : Pieces T.key T.sites m d v l)
    (s : P.sets) : Table := T.restrict s.val (P.subset _ s.property)

end
end MesoPack
