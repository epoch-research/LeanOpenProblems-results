import Submission.Small

/-! Restricting the locked configuration and local rank bounds to a set of points. -/

namespace EP713.Tower
open Finset
open scoped Classical

section
variable {T : Tower} {S : Set T.Point}

private def ambientTile (a : Tile S) : Tile T.Point where
  p i := Subtype.val ∘ a.p i
  t i := Subtype.val ∘ a.t i
  c := Subtype.val ∘ a.c

private lemma ambientTile_side (a : Tile S) (k : ℕ) (b : Bool) :
    (ambientTile a).side k b = Subtype.val ∘ a.side k b := by
  cases b <;> rfl

private lemma ambientTile_tags (a : Tile S) (k : ℕ) (b : Bool) :
    (ambientTile a).tags k b = (a.tags k b).image Subtype.val := by
  rw [Tile.tags, ambientTile_side, Tile.tags]
  simp only [Tile.core, bank, ambientTile, image_union, biUnion_image, image_image]

private lemma ambientTile_valid {L M : S} {k : ℕ} {a : Tile S}
    (ha : a.Valid (T.subgraph S) L M k) :
    (ambientTile a).Valid T.graph L.val M.val k := by
  have car {z : S} (h : z ≠ L ∧ z ≠ M) : z.val ≠ L.val ∧ z.val ≠ M.val :=
    ⟨Subtype.val_injective.ne h.1, Subtype.val_injective.ne h.2⟩
  refine {
    on_car := ?_
    left := ha.left
    right := ha.right
    center := ha.center
    pp := fun i j hi hj o r h => ha.pp i j hi hj o r (Subtype.ext h)
    tt := fun i j hi hj o r h => ha.tt i j hi hj o r (Subtype.ext h)
    cc := fun i j hi hj h => ha.cc i j hi hj (Subtype.ext h)
    pt := fun i j hi hj o r => Subtype.val_injective.ne (ha.pt i j hi hj o r)
    pc := fun i j hi hj o => Subtype.val_injective.ne (ha.pc i j hi hj o)
    tc := fun i j hi hj o => Subtype.val_injective.ne (ha.tc i j hi hj o)
    p_car := fun i hi o => car (ha.p_car i hi o)
    t_car := fun i hi o => car (ha.t_car i hi o)
    c_car := fun i hi => car (ha.c_car i hi) }
  intro i hi o
  rw [show carrier L.val M.val i = (carrier L M i).val by unfold carrier; split <;> rfl]
  exact ha.on_car i hi o

private lemma ambient_freeTile {L M : S} {k : ℕ} {u v : Occ → S}
    (hf : FreeTile (T.subgraph S) (T.subrank S) L M k u v) :
    FreeTile T.graph T.rank L.val M.val k (Subtype.val ∘ u) (Subtype.val ∘ v) := by
  obtain ⟨a, ha, rfl, rfl, hd⟩ := hf
  refine ⟨ambientTile a, ambientTile_valid ha, rfl, rfl, ?_⟩
  intro b w hw
  rw [ambientTile_tags] at hw
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
  simpa only [subrank, image_insert, ambientTile_side, bank, image_image] using hd b z hz

end

theorem subrank_locked (T : Tower) (S : Set T.Point) :
    Locked (T.subgraph S) (T.subrank S) := by
  intro k hk L M hLM x y hx hy hxy hcar hon hf
  refine T.rank_locked k hk L.val M.val (Subtype.val_injective.ne hLM)
    (Subtype.val ∘ x) (fun s => Subtype.val ∘ y s)
    (Subtype.val_injective.comp hx) (Subtype.val_injective.comp hy)
    (fun j s o => Subtype.val_injective.ne (hxy j s o)) ?_ hon
    (fun s b => ambient_freeTile (hf s b))
  exact fun j => ⟨Subtype.val_injective.ne (hcar j).1, Subtype.val_injective.ne (hcar j).2⟩

theorem subrank_inc (T : Tower) (S : Set T.Point) {x y : S}
    (h : (T.subgraph S).Adj x y) : T.subrank S {x,y} ≤ T.subrank S {x} + 1 := by
  simp only [subrank, image_insert, image_singleton]
  exact T.rank_inc h

theorem subrank_vertex (T : Tower) (S : Set T.Point) (x : S) : T.subrank S {x} ≤ 2 := by
  simpa only [subrank, image_singleton] using T.rank_vertex x.val

end EP713.Tower
