import Submission.Wire713.Located

/-! Lift a folded layout through dense cells, reserving a private bag for each middle. -/

namespace Wire713

open Finset SimpleGraph

variable {I V : Type*} [Fintype I]
variable {J : SimpleGraph I} {G : SimpleGraph V} {C : I → Finset V} {r : ℕ}

private abbrev Seed (r : ℕ) := Role × Fin (extra r + 1)
private abbrev FlagIndex := {p : Fin 7 × Fin 10 // flag p.1 p.2}

private def pointSeed (r : ℕ) (i : Fin 7) : Seed r := (.inl i, 0)
private def lineSeed (r : ℕ) (i : Fin 7) (j : Fin 10) : Seed r := (.inr j, (flagPort r i j).2)

private theorem s_large (hr : 100 ≤ r) : 10000 ≤ s r := by
  simpa only [s, pow_two] using Nat.mul_le_mul hr hr

private theorem seedSheets (hr : 100 ≤ r) (lay : Layout J)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hsize : ∀ i, 99 * s r ≤ 100 * (C i).card) (h : WireCell.DenseCells J G C) :
    ∃ f : Seed r ↪ V, (∀ a, f a ∈ WireCell.good J G C (lay.loc a.1)) ∧
      ∀ i j, flag i j → G.Adj (f (pointSeed r i)) (f (lineSeed r i j)) := by
  classical
  let points := univ.image (pointSeed r)
  let lines := univ.image (fun p : FlagIndex ↦ lineSeed r p.1.1 p.1.2)
  have nFlags : Fintype.card FlagIndex = 26 := by decide
  have hc : (points ∪ lines).card ≤ 33 := calc
    _ ≤ points.card + lines.card := card_union_le ..
    _ ≤ (univ : Finset (Fin 7)).card + (univ : Finset FlagIndex).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = 33 := by simp [nFlags]
  let k := fun a : Seed r ↦ lay.loc a.1
  have load (z : I) : WireCell.load k z ≤ 3 * L r := by
    change ((univ ×ˢ univ).filter fun a : Role × Fin (L r) ↦ lay.loc a.1 = z).card ≤ _
    rw [filter_product_left (fun a : Role ↦ lay.loc a = z), card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (lay.cap z)
  have room (z : I) : 15 * L r ≤ 4 * (C z).card := by
    have := s_large hr
    have := hsize z
    dsimp only [L, extra]; omega
  obtain ⟨f, hf, he⟩ := WireCell.exists_seed_sheets_three h hd k (points ∪ lines) hc (L r) load room
  refine ⟨f, hf, fun i j hij ↦ ?_⟩
  apply he _ (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)) _
    (mem_union_right _ (mem_image.mpr ⟨⟨(i,j),hij⟩, mem_univ _, rfl⟩))
  exact lay.inc i j hij

open scoped Classical in
/-- A Hall obstruction would consist of fewer bags than requests. Forbid all its
bags as well as the old bags: `fresh_common` then contradicts the obstruction. -/
private theorem commonBlocks {D : Type*} [Fintype D] (hr : 100 ≤ r)
    (hsize : ∀ i, 99 * s r ≤ 100 * (C i).card) (h : WireCell.DenseCells J G C)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i)
    (used : Finset I) (cost : used.card + Fintype.card D ≤ budget r)
    (home : D → I) (x y : D → V) (active : ∀ d, 0 < J.degree (home d))
    (hx : ∀ d, x d ∈ WireCell.good J G C (home d))
    (hy : ∀ d, y d ∈ WireCell.good J G C (home d)) (n : ℕ) (hn : n ≤ s r / 2 + 1) :
    ∃ b : D ↪ I, ∃ f : D → Fin n ↪ V, ∀ d, b d ∉ used ∧ 0 < J.degree (b d) ∧
      ∀ k, f d k ∈ WireCell.good J G C (b d) ∧ G.Adj (x d) (f d k) ∧ G.Adj (y d) (f d k) := by
  classical
  let pool (d : D) := univ.filter fun j ↦ j ∉ used ∧ J.Adj (home d) j ∧
    17 * (C j).card ≤ 20 * (WireCell.commonGood J G C j (x d) (y d)).card
  have hall (t : Finset D) : t.card ≤ (t.biUnion pool).card := by
    by_contra! hsmall
    obtain ⟨d, hdt⟩ := card_pos.mp (show 0 < t.card by omega)
    let avoid := used ∪ t.biUnion pool
    have ha : avoid.card ≤ budget r := (card_union_le ..).trans <|
      (Nat.add_le_add_left (hsmall.le.trans t.card_le_univ) _).trans cost
    obtain ⟨j, hadj, hfree, _, _, hcard⟩ := WireCell.fresh_common h (hx d) (hy d) (active d)
      ((Nat.mul_le_mul_left 10 ha).trans (hmin _ (active d)))
    have hnew : j ∉ used := fun hj ↦ hfree (mem_union_left _ hj)
    have hj : j ∈ pool d := mem_filter.mpr ⟨mem_univ _, hnew, hadj, hcard⟩
    exact hfree (mem_union_right _ (mem_biUnion.mpr ⟨d, hdt, hj⟩))
  obtain ⟨b, hbij, hb⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  have hp (d : D) := (mem_filter.mp (hb d)).2
  have sheets (d : D) : ∃ e : Fin n ↪ V, ∀ k, e k ∈ WireCell.commonGood J G C (b d) (x d) (y d) := by
    have := (hp d).2.2
    have := hsize (b d)
    have := s_large hr
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n)
      (s := WireCell.commonGood J G C (b d) (x d) (y d)) (by rw [Fintype.card_fin]; omega)
    exact ⟨e, fun k ↦ he ⟨k,rfl⟩⟩
  choose f hf using sheets
  exact ⟨⟨b,hbij⟩, f, fun d ↦ ⟨(hp d).1, (hp d).2.1.degree_pos_right,
    fun k ↦ WireCell.mem_commonGood.mp (hf d k)⟩⟩

private theorem good_bag_eq (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) {i j : I} {v w : V}
    (hv : v ∈ WireCell.good J G C i) (hw : w ∈ WireCell.good J G C j) (he : v = w) : i = j := by
  subst w
  by_contra hne
  exact disjoint_left.mp (hd hne) (WireCell.good_subset hv) (WireCell.good_subset hw)

open scoped Classical in
private theorem loc_active (lay : Layout J) (a : Role) : 0 < J.degree (lay.loc a) := by
  rcases a with i | j
  · have allPoints : ∀ p : Fin 7, ∃ l, flag p l := by decide
    obtain ⟨l, hl⟩ := allPoints i
    exact (lay.inc i l hl).degree_pos_left
  · obtain ⟨i, hf, _⟩ := ref_present j
    exact (lay.inc i j hf).degree_pos_right

private abbrev Prefix (r : ℕ) := Tab r ⊕ Port r
private abbrev GuardPorts (r : ℕ) := Guard r × Fin (s r / 2 + 1)

/-- The names used to assign the prefix: a seed slot or a slot of a guard's private bag. -/
private def prefixName {r} : Prefix r → Seed r ⊕ GuardPorts r
  | .inl (i,k) => .inl (.inl i,k)
  | .inr ⟨.inl j,k⟩ => .inl (.inr j,k)
  | .inr ⟨.inr g,k⟩ => .inr (g,k)

private def readName {r} : Seed r ⊕ GuardPorts r → Prefix r
  | .inl (.inl i,k) => .inl (i,k)
  | .inl (.inr j,k) => .inr ⟨.inl j,k⟩
  | .inr (g,k) => .inr ⟨.inr g,k⟩

private theorem prefixName_injective : Function.Injective (@prefixName r) := by
  apply Function.LeftInverse.injective (g := readName)
  rintro (⟨i,k⟩ | ⟨j|g,k⟩) <;> rfl

private def prefixBag (pt : Fin 7 → I) (col : Group r → I) : Prefix r → I :=
  Sum.elim (fun a ↦ pt a.1) (fun p ↦ col p.1)

open scoped Classical in
private structure PortStage (J : SimpleGraph I) (G : SimpleGraph V) (C : I → Finset V) (r : ℕ) where
  e : Prefix r ↪ V
  pt : Fin 7 → I
  col : Group r → I
  good : ∀ a, e a ∈ WireCell.good J G C (prefixBag pt col a)
  active : ∀ a, 0 < J.degree (prefixBag pt col a)
  flags : ∀ i j, flag i j → G.Adj (e (.inl (i,0))) (e (.inr (flagPort r i j)))
  guards : ∀ g : Guard r, G.Adj (e (.inl (g.1,0))) (e (.inr (ref (.inr g)))) ∧
    G.Adj (e (.inl (g.1,g.2.1.succ))) (e (.inr (ref (.inr g))))

private theorem card_guard_le (r : ℕ) : Fintype.card (Guard r) ≤ Fintype.card (XVert r) :=
  Fintype.card_le_of_injective (fun g : Guard r ↦ XVert.old (.port (ref (.inr g)))) fun _ _ he ↦
    Sum.inr.inj (congrArg (fun p : Port r ↦ p.1) (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj he))))

open scoped Classical in
private theorem placePorts (hr : 100 ≤ r) (lay : Layout J)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hsize : ∀ i, 99 * s r ≤ 100 * (C i).card) (h : WireCell.DenseCells J G C)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i) :
    Nonempty (PortStage J G C r) := by
  classical
  obtain ⟨seed, hs, hflags⟩ := seedSheets hr lay hd hsize h
  let used := univ.image lay.loc
  have hu : used.card ≤ 17 := card_image_le.trans_eq (by simp [Role])
  have cost : used.card + Fintype.card (Guard r) ≤ budget r := by
    have := card_guard_le r
    unfold budget; omega
  let first := fun g : Guard r ↦ pointSeed r g.1
  let second := fun g : Guard r ↦ ((.inl g.1, g.2.1.succ) : Seed r)
  obtain ⟨b, f, spec⟩ := commonBlocks hr hsize h hmin used cost
    (fun g ↦ lay.loc (.inl g.1)) (fun g ↦ seed (first g)) (fun g ↦ seed (second g))
    (fun g ↦ loc_active lay (.inl g.1)) (fun g ↦ hs (first g)) (fun g ↦ hs (second g))
    (s r / 2 + 1) le_rfl
  let gp := fun p : GuardPorts r ↦ f p.1 p.2
  have hgp : Function.Injective gp := by
    rintro ⟨g,k⟩ ⟨g',k'⟩ he
    obtain rfl : g = g' := b.injective (good_bag_eq hd ((spec g).2.2 k).1 ((spec g').2.2 k').1 he)
    obtain rfl : k = k' := (f g).injective he
    rfl
  have apart (a : Seed r) (p : GuardPorts r) : seed a ≠ gp p := by
    intro he
    have hb := good_bag_eq hd (hs a) ((spec p.1).2.2 p.2).1 he
    exact (spec p.1).1 (mem_image.mpr ⟨a.1, mem_univ _, hb⟩)
  let join : Seed r ⊕ GuardPorts r ↪ V := ⟨Sum.elim seed gp, seed.injective.sumElim hgp apart⟩
  let e := (⟨prefixName, prefixName_injective⟩ : Prefix r ↪ _).trans join
  let pt := fun i : Fin 7 ↦ lay.loc (.inl i)
  let col : Group r → I := Sum.elim (fun j ↦ lay.loc (.inr j)) b
  refine ⟨⟨e, pt, col, ?_, ?_, ?_, ?_⟩⟩
  · rintro (⟨i,k⟩ | ⟨j|g,k⟩)
    · exact hs (.inl i,k)
    · exact hs (.inr j,k)
    · exact ((spec g).2.2 k).1
  · rintro (⟨i,k⟩ | ⟨j|g,k⟩)
    · exact loc_active lay (.inl i)
    · exact loc_active lay (.inr j)
    · exact (spec g).2.1
  · exact hflags
  · intro g
    exact ((spec g).2.2 0).2

open scoped Classical in
private noncomputable abbrev stdLocallyFinite (J : SimpleGraph I) : J.LocallyFinite :=
  fun _ ↦ inferInstance

/-- A layout lifts to an injective skeleton placement, all of whose middles have
private bags. No sheet or bag is chosen independently across competing requests. -/
theorem located_of_layout [Fintype V] [lf : J.LocallyFinite] (hr : 100 ≤ r)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hsize : ∀ i, 99 * s r ≤ 100 * (C i).card) (h : WireCell.DenseCells J G C)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i) (lay : Layout J) :
    Nonempty (Located J G C r) := by
  classical
  have hlf : lf = stdLocallyFinite J := Subsingleton.elim _ _
  subst lf
  obtain ⟨p⟩ := placePorts hr lay hd hsize h hmin
  let oldBag := prefixBag p.pt p.col
  let used := univ.image oldBag
  have hu : used.card ≤ Fintype.card (Prefix r) := card_image_le.trans_eq card_univ
  have cost : used.card + Fintype.card (Mid r) ≤ budget r := calc
    _ ≤ Fintype.card (Prefix r) + Fintype.card (Mid r) := Nat.add_le_add_right hu _
    _ = Fintype.card (SkVert r) := (Fintype.card_sum ..).symm
    _ ≤ Fintype.card (XVert r) := Fintype.card_le_of_embedding Function.Embedding.inl
    _ ≤ _ := Nat.le_add_right _ _
  let port₀ := fun m : Mid r ↦ (Sum.inr (ref m.1.1) : Prefix r)
  let port₁ := fun m : Mid r ↦ (Sum.inr (nextPort m.1) : Prefix r)
  obtain ⟨b, f, spec⟩ := commonBlocks hr hsize h hmin used cost (fun m ↦ p.col m.1.1)
    (fun m ↦ p.e (port₀ m)) (fun m ↦ p.e (port₁ m)) (fun m ↦ p.active (port₀ m))
    (fun m ↦ p.good (port₀ m)) (fun m ↦ p.good (port₁ m)) 1 (by omega)
  let mid := fun m : Mid r ↦ f m 0
  have hmid : Function.Injective mid := fun a a' he ↦
    b.injective (good_bag_eq hd ((spec a).2.2 0).1 ((spec a').2.2 0).1 he)
  have bag_ne (a : Prefix r) (m : Mid r) : oldBag a ≠ b m := fun he ↦
    (spec m).1 (mem_image.mpr ⟨a, mem_univ _, he⟩)
  have apart (a : Prefix r) (m : Mid r) : p.e a ≠ mid m := fun he ↦
    bag_ne a m (good_bag_eq hd (p.good a) ((spec m).2.2 0).1 he)
  let e : SkVert r ↪ V := ⟨Sum.elim p.e mid, p.e.injective.sumElim hmid apart⟩
  refine ⟨⟨skCopy e ?_, Sum.elim oldBag b, ?_, ?_, ?_⟩⟩
  · intro x y hxy
    cases hxy with
    | flag i j hf => exact p.flags i j hf
    | guard0 g => exact (p.guards g).1
    | guardS g => exact (p.guards g).2
    | wire0 m => exact ((spec m).2.2 0).2.1.symm
    | wireS m => exact ((spec m).2.2 0).2.2.symm
  · rintro (a | m)
    · exact p.good a
    · exact ((spec m).2.2 0).1
  · rintro (a | m)
    · exact p.active a
    · exact (spec m).2.1
  · rintro m (a | m') he
    · exact (bag_ne a m he).elim
    · exact congrArg Sum.inr (b.injective he)

end Wire713
