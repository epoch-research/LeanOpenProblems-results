import Submission.E101.Weld.TilePhysical

/-! # Emission from all-four rows on finite physical tiles

Names are counted with slot multiplicity relative to the measured rays: two
different wires remain different even if the camera gives the same ray. -/
namespace E101.Weld
open Finset
open scoped Classical
noncomputable section
namespace Patch
variable {W P : Type*} {D : Patch W P} {A : ℝ} {s N e r : ℕ} {G : Tile → Bool}

/-- `r` is the desired *net* good row count. `e*s` covers all rows touching
one of at most `e` exceptional names (a wire has at most `s` sites here). -/
structure Quality (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (r N e : ℕ) : Prop where
  width : 2 ≤ A
  size : 0 < s
  rows_le : ∀ u, G u = true → r + e*s ≤ (D.rows s u).card
  wires_le : ∀ u, G u = true → (D.wires A s u).card ≤ N

/-- Chosen *after* the good tiles, the budget, and both seed centers. All
wires on the whole offset list are tested, not just marked flags. -/
structure Test (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (e : ℕ) where
  E : W → Bool
  sign : Tile → Bool
  few : ∀ u, G u = true → ((D.wires A s u).filter fun i => E i ≠ sign u).card ≤ e

variable (Q : D.Quality A s G r N e) (T : D.Test A s G e)

def Test.color : Coloring := fun u => if G u then some (T.sign u) else none

theorem Test.of_color {u b} (h : T.color u = some b) : G u = true ∧ T.sign u = b := by
  cases hg : G u <;> simp_all [Test.color]

def Test.pureRows (u : Tile) := (D.rows s u).filter fun p => ∀ a, T.E (D.slot p a) = T.sign u

include Q in
/-- Charge a failed row only once, even if several flags fail. -/
theorem pureRows_lower {u : Tile} (hg : G u = true) : r ≤ (T.pureRows u).card := by
  let F := (D.rows s u).filter fun p => ¬ ∀ a, T.E (D.slot p a) = T.sign u
  let X := (D.wires A s u).filter fun i => T.E i ≠ T.sign u
  let L (i : W) := (D.rows s u).filter fun p => D.On (D.pos p) i
  have hsub : F ⊆ X.biUnion L := by
    intro p hp; obtain ⟨hp,fail⟩ := mem_filter.mp hp
    obtain ⟨a,ha⟩ := not_forall.mp fail
    exact mem_biUnion.mpr ⟨D.slot p a, mem_filter.mpr ⟨D.slot_listed Q.width Q.size hp a,ha⟩,
      mem_filter.mpr ⟨hp,D.onWire p (mem_filter.mp hp).1 a⟩⟩
  have loss : F.card ≤ e*s := calc
    _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ X, s := sum_le_sum fun i hi => by
      have bound := D.wire_load (n := 0) (z := u) (F := L i) Q.size
        (mem_filter.mp (mem_filter.mp hi).1).1
        (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1)
        (fun p hp => by simpa using (mem_filter.mp (mem_filter.mp hp).1).2)
        (fun p hp => (mem_filter.mp hp).2)
      simpa [side] using bound
    _ ≤ _ := by simpa using Nat.mul_le_mul_right s (T.few u hg)
  have part : (T.pureRows u).card + F.card = (D.rows s u).card := card_filter_add_card_filter_not ..
  have enough := Q.rows_le u hg
  omega

def Test.tiles (z : Tile) (n : ℕ) (b : Bool) := (square z n).filter fun u => T.color u = some b

def Test.sourceRows (z : Tile) (n : ℕ) (b : Bool) := (T.tiles z n b).biUnion T.pureRows

def Test.emit (z : Tile) (n : ℕ) (b : Bool) (a : Fin 4) :=
  (T.sourceRows z n b).image fun p => D.slot p a

theorem Test.source_spec {z n b p} (hp : p ∈ T.sourceRows z n b) :
    p ∈ D.sites ∧ addr s (D.pos p) ∈ square z n ∧ ∀ a, T.E (D.slot p a) = b := by
  obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hp
  obtain ⟨hz,c⟩ := mem_filter.mp hu
  obtain ⟨hr,all⟩ := mem_filter.mp hr
  obtain ⟨hs,eq⟩ := mem_filter.mp hr
  exact ⟨hs,eq ▸ hz,fun a => (all a).trans (T.of_color c).2⟩

theorem Test.emit_spec {z n b a i} (hi : i ∈ T.emit z n b a) :
    i ∈ D.bank ∧ D.role i = a ∧ T.E i = b ∧
    ∃ p : ℝ × ℝ, addr s p ∈ square z n ∧ D.On p i := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,hz,h⟩ := T.source_spec hp
  exact ⟨D.live _ hs _,D.port _ hs _,h _,D.pos p,hz,D.onWire _ hs _⟩

include Q in
/-- Lower bound on the supply of actual wires in *each specified port*. The
sites in different tiles are disjoint, and each wire pays once per site. -/
theorem emission (z : Tile) (n : ℕ) (b : Bool) (a : Fin 4) :
    r * count T.color z n (some b) ≤ side s n * (T.emit z n b a).card := by
  let F := T.sourceRows z n b
  let I := T.tiles z n b
  have dis : (I : Set Tile).PairwiseDisjoint T.pureRows := by
    intro u _ v _ ne; apply disjoint_left.mpr; intro p h h'
    exact ne ((mem_filter.mp (mem_filter.mp h).1).2.symm.trans (mem_filter.mp (mem_filter.mp h').1).2)
  have lo : r * I.card ≤ F.card := calc
    _ = ∑ _u ∈ I, r := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ I, (T.pureRows u).card := sum_le_sum fun u hu => pureRows_lower Q T (T.of_color (mem_filter.mp hu).2).1
    _ = _ := (card_biUnion dis).symm
  have fibers := card_eq_sum_card_fiberwise (f := fun p => D.slot p a) (s := F) (t := T.emit z n b a)
    (fun _ hp => mem_image_of_mem _ hp)
  apply lo.trans; rw [fibers]
  calc _ ≤ ∑ _i ∈ T.emit z n b a, side s n := sum_le_sum fun i hi =>
          D.wire_load (F := F.filter fun p => D.slot p a = i) Q.size (T.emit_spec hi).1 (fun p h => (T.source_spec (mem_filter.mp h).1).1)
            (fun p h => (T.source_spec (mem_filter.mp h).1).2.1)
            (fun p h => (mem_filter.mp h).2 ▸ D.onWire p (T.source_spec (mem_filter.mp h).1).1 a)
       _ = _ := by simp [Nat.mul_comm]

end Patch
end
end E101.Weld
