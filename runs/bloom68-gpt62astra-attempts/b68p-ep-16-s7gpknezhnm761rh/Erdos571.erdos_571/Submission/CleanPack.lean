import Submission.Packed

/-!
# Packing paths with thin cuts

First average over the endpoints and over colorings of the vertices by positions.
Within the resulting family, the two intermediate endpoints together determine a
path up to `B` choices, and a hit at a fixed interior position costs at most `B²`
choices. A maximal conflict-free subfamily therefore retains a uniform fraction.
-/

namespace E571

open E571.Seq

private theorem pick_hubs {X : Type} [Fintype X] [Nonempty X] {n : ℕ}
    (T : Finset (Seq X n)) :
    ∃ u v : X, T.card ≤ (Fintype.card X) ^ 2 * (fiber T u v).card := by
  classical
  let f (p : Seq X n) := (first p, last p)
  obtain ⟨⟨u, v⟩, hmax⟩ := Finite.exists_max (fun t : X × X => (T.filter (fun p => f p = t)).card)
  have h := Finset.card_le_mul_card_image_of_maps_to (s := T) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _) _ (fun t _ => hmax t)
  rw [Nat.mul_comm] at h
  exact ⟨u, v, by simpa [f, fiber, pow_two] using h⟩

open scoped Classical in
/-- For a given injection `p`, overwrite the colors on its image by the position
labels. The overwritten coloring and the old labels on `p` recover every color. -/
private theorem coloring_count {I X : Type} [Fintype I] [Fintype X]
    (p : I → X) (hp : Function.Injective p) :
    Fintype.card (X → I) ≤ Fintype.card (I → I) *
      (Finset.univ.filter (fun c : X → I => ∀ i, c (p i) = i)).card := by
  classical
  change (Finset.univ : Finset (X → I)).card ≤ (Finset.univ : Finset (I → I)).card * _
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun c : X → I => (c ∘ p, Function.extend p id c))
  · exact fun c _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.extend_apply id c⟩⟩
  · intro c _ d _ h
    funext x
    by_cases hx : ∃ i, p i = x
    · obtain ⟨i, rfl⟩ := hx
      exact congrFun (congrArg Prod.fst h) i
    · have he : Function.extend p id c x = Function.extend p id d x :=
        congrFun (congrArg Prod.snd h) x
      simpa only [Function.extend_apply' _ _ _ hx] using he

open scoped Classical in
/-- Double counting incidences between paths and position colorings. -/
private theorem pick_coloring {I X : Type} [Fintype I] [Nonempty I] [Fintype X]
    (U : Finset (I → X)) (hinj : ∀ p ∈ U, Function.Injective p) :
    ∃ c : X → I, U.card ≤ Fintype.card (I → I) *
      (U.filter fun p => ∀ i, c (p i) = i).card := by
  classical
  let r (p : I → X) (c : X → I) := ∀ i, c (p i) = i
  let good (c : X → I) := U.filter (fun p => r p c)
  let N := Fintype.card (X → I)
  let K := Fintype.card (I → I)
  obtain ⟨c, hmax⟩ := Finite.exists_max (fun c => (good c).card)
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := N) ?_ Fintype.card_pos⟩
  calc
    N * U.card = ∑ _p ∈ U, N := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ U, K * (Finset.univ.filter (r p)).card :=
      Finset.sum_le_sum fun p hp => coloring_count p (hinj p hp)
    _ = K * ∑ d : X → I, (good d).card := by
      rw [← Finset.mul_sum]
      exact congrArg (K * ·) (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r)
    _ ≤ K * ((Finset.univ : Finset (X → I)).card * (good c).card) :=
      Nat.mul_le_mul_left _ (Finset.univ.sum_le_card_nsmul _ _ fun d _ => hmax d)
    _ = N * (K * (good c).card) := by change K * (N * _) = _; ac_rfl

open scoped Classical in
/-- On an endpoint fiber, the slice between `posA` and `posB` omits only the
fixed hubs. Thus the multiplicity of its ordered endpoint pair is at most `B`. -/
private theorem card_pair {X : Type} {k B : ℕ} {T : Finset (Seq X (k + 3))}
    (hthin : ThinCuts T (k + 1) B) (u v a b : X) :
    ((fiber T u v).filter fun p => p (posA k) = a ∧ p (posB k) = b).card ≤ B := by
  classical
  have h := hthin 1 (k + 1) (by omega) (by omega) le_rfl a b
  refine (Finset.card_le_card_of_injOn (fun p : Seq X (k + 3) => slice p 1 (k + 1) (by omega))
    ?_ ?_).trans h
  · intro p hp
    obtain ⟨hpF, ha, hb⟩ := Finset.mem_filter.mp hp
    exact mem_fiber.mpr ⟨slice_mem_cut (mem_fiber.mp hpF).1 _ _ _, ha,
      by simpa only [last_slice, Nat.add_comm 1, posB] using hb⟩
  · intro p hp q hq heq
    obtain ⟨_, hpu, hpv⟩ := mem_fiber.mp (Finset.mem_filter.mp hp).1
    obtain ⟨_, hqu, hqv⟩ := mem_fiber.mp (Finset.mem_filter.mp hq).1
    funext i
    by_cases h0 : i.val = 0
    · obtain rfl : i = 0 := Fin.ext h0
      exact hpu.trans hqu.symm
    by_cases hl : i.val = k + 3
    · obtain rfl : i = Fin.last (k + 3) := Fin.ext hl
      exact hpv.trans hqv.symm
    have hi : (⟨1 + (i.val - 1), by omega⟩ : Fin ((k + 3) + 1)) = i :=
      Fin.ext (show 1 + (i.val - 1) = i.val by omega)
    have hmid := congrFun heq (⟨i.val - 1, by omega⟩ : Fin ((k + 1) + 1))
    simpa only [slice, hi] using hmid

/-- The `k` positions strictly between `posA` and `posB`. -/
private def innerPos {k : ℕ} (j : Fin k) : Fin ((k + 3) + 1) := ⟨j.val + 2, by omega⟩

open scoped Classical in
private theorem card_inner {X : Type} {k B : ℕ} {T : Finset (Seq X (k + 3))}
    (hthin : ThinCuts T (k + 1) B) (j : Fin k) (u v z : X) :
    ((fiber T u v).filter fun p => p (innerPos j) = z).card ≤ B ^ 2 := by
  have h₁ : 1 < (innerPos j).val := by dsimp [innerPos]; omega
  have h₂ : (innerPos j).val < k + 2 := by dsimp [innerPos]; omega
  rw [pow_two]
  exact (card_filter_fiber_apply_le_mul T (innerPos j) u v z).trans (Nat.mul_le_mul
    (hthin 0 _ (by omega) (by omega) (by omega) u z)
    (hthin (innerPos j).val _ (by omega) (by omega) (by omega) z v))

private def conflict {X : Type} {k : ℕ} (p q : Seq X (k + 3)) : Prop :=
  (p (posA k) = q (posA k) ∧ p (posB k) = q (posB k)) ∨
    ∃ j : Fin k, p (innerPos j) = q (innerPos j)

open scoped Classical in
private theorem card_conflicts {X : Type} {k B : ℕ} {T W : Finset (Seq X (k + 3))}
    (hthin : ThinCuts T (k + 1) B) {u v : X} (hW : W ⊆ fiber T u v) (p : Seq X (k + 3)) :
    (W.filter (conflict p)).card ≤ B + k * B ^ 2 := by
  classical
  let pair := (fiber T u v).filter fun q => q (posA k) = p (posA k) ∧ q (posB k) = p (posB k)
  let hit (j : Fin k) := (fiber T u v).filter fun q => q (innerPos j) = p (innerPos j)
  have cover : W.filter (conflict p) ⊆ pair ∪ Finset.univ.biUnion hit := by
    intro q hq
    obtain ⟨hqW, h⟩ := Finset.mem_filter.mp hq
    rcases h with ⟨ha, hb⟩ | ⟨j, hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hW hqW, ha.symm, hb.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hW hqW, hj.symm⟩⟩)
  calc
    _ ≤ (pair ∪ Finset.univ.biUnion hit).card := Finset.card_le_card cover
    _ ≤ pair.card + (Finset.univ.biUnion hit).card := Finset.card_union_le _ _
    _ ≤ B + k * B ^ 2 := Nat.add_le_add (card_pair hthin u v _ _) (by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.univ.card_biUnion_le_card_mul hit (B ^ 2) (fun j _ => card_inner hthin j u v _))

open scoped Classical in
/-- A maximum conflict-free subfamily covers the whole family by its closed
conflict neighborhoods. Counting the cover loses at most the neighborhood bound. -/
private theorem pack_relation {α : Type} (W : Finset α) (r : α → α → Prop)
    (hr : ∀ a, r a a) (hs : ∀ ⦃a b⦄, r a b → r b a) {D : ℕ}
    (hD : ∀ a ∈ W, (W.filter (r a)).card ≤ D) :
    ∃ S ⊆ W, (∀ a ∈ S, ∀ b ∈ S, r a b → a = b) ∧ W.card ≤ D * S.card := by
  classical
  let good (S : Finset α) := ∀ a ∈ S, ∀ b ∈ S, r a b → a = b
  let choices := W.powerset.filter good
  have h₀ : ∅ ∈ choices := by simp [choices, good]
  obtain ⟨S, hS, hmax⟩ := choices.exists_max_image Finset.card ⟨_, h₀⟩
  have hSW : S ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hind : good S := (Finset.mem_filter.mp hS).2
  have hits (b : α) (hb : b ∈ W) : ∃ a ∈ S, r a b := by
    by_contra! h
    have hbS : b ∉ S := fun hb' => h b hb' (hr b)
    have hins : insert b S ∈ choices := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hSW), ?_⟩
      intro a ha c hc hac
      rcases Finset.mem_insert.mp ha with he | haS <;> rcases Finset.mem_insert.mp hc with he' | hcS
      · exact he.trans he'.symm
      · exact (h c hcS (hs (he ▸ hac))).elim
      · exact (h a haS (he' ▸ hac)).elim
      · exact hind a haS c hcS hac
    have := hmax _ hins
    simp [hbS] at this
  have cover : W ⊆ S.biUnion (fun a => W.filter (r a)) := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := hits b hb
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
  refine ⟨S, hSW, hind, (Finset.card_le_card cover).trans ?_⟩
  rw [Nat.mul_comm D]
  exact S.card_biUnion_le_card_mul _ D (fun a ha => hD a (hSW ha))

/-- Extract uniformly positioned paths between two fixed hubs, with distinct
intermediate endpoint pairs and private interior vertices. The loss `J` is
independent of the graph and of the family of paths. -/
theorem pack_clean_paths (k B : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ (X : Type) [Fintype X] [Nonempty X]
      (G : SimpleGraph X) (T : Finset (Seq X (k + 3))),
      T ⊆ Seq.paths G (k + 3) → Seq.ThinCuts T (k + 1) B →
      ∃ u v : X, ∃ S : Finset (Seq X (k + 3)), Packed G k u v S ∧
        T.card ≤ (Fintype.card X) ^ 2 * J * S.card := by
  classical
  let K := (k + 4) ^ (k + 4)
  let D := B + k * B ^ 2
  refine ⟨K * (D + 1), Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _), ?_⟩
  intro X _ _ G T hT hthin
  obtain ⟨u, v, hhub⟩ := pick_hubs T
  let U := fiber T u v
  have hinj (p : Seq X (k + 3)) (hp : p ∈ U) : Function.Injective p :=
    (mem_paths.mp (hT (mem_fiber.mp hp).1)).1
  obtain ⟨c, hc⟩ := pick_coloring U hinj
  let W := U.filter fun p => ∀ i, c (p i) = i
  have hcol : U.card ≤ K * W.card := by
    simp only [Fintype.card_fun, Fintype.card_fin] at hc
    convert! hc using 4
  have hWU : W ⊆ U := Finset.filter_subset _ _
  have hcolor {p : Seq X (k + 3)} (hp : p ∈ W) : ∀ i, c (p i) = i := (Finset.mem_filter.mp hp).2
  have hr (p : Seq X (k + 3)) : conflict p p := .inl ⟨rfl, rfl⟩
  have hs {p q : Seq X (k + 3)} : conflict p q → conflict q p := by
    rintro (⟨ha, hb⟩ | ⟨j, hj⟩)
    · exact .inl ⟨ha.symm, hb.symm⟩
    · exact .inr ⟨j, hj.symm⟩
  obtain ⟨S, hSW, hind, hpack⟩ := pack_relation W conflict hr (fun {_ _} h => hs h) (D := D + 1)
    (fun p _ => (card_conflicts hthin hWU p).trans (Nat.le_succ D))
  refine ⟨u, v, S, ?_, ?_⟩
  · have hf {p : Seq X (k + 3)} (hp : p ∈ S) := mem_fiber.mp (hWU (hSW hp))
    refine ⟨fun _ hp => mem_paths.mp (hT (hf hp).1), fun _ hp => (hf hp).2.1,
      fun _ hp => (hf hp).2.2, ?_, ?_, ?_⟩
    · intro p hp q hq i j hij
      exact (hcolor (hSW hp) i).symm.trans ((congrArg c hij).trans (hcolor (hSW hq) j))
    · intro p hp q hq ha hb
      exact hind p hp q hq (.inl ⟨ha, hb⟩)
    · intro p hp q hq i h₁ h₂ hi
      let j : Fin k := ⟨i.val - 2, by omega⟩
      have hj : innerPos j = i := Fin.ext (show i.val - 2 + 2 = i.val by omega)
      exact hind p hp q hq (.inr ⟨j, by simpa only [hj] using hi⟩)
  · calc
      T.card ≤ (Fintype.card X) ^ 2 * U.card := hhub
      _ ≤ (Fintype.card X) ^ 2 * (K * W.card) := Nat.mul_le_mul_left _ hcol
      _ ≤ (Fintype.card X) ^ 2 * (K * ((D + 1) * S.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpack)
      _ = _ := by ac_rfl

end E571
