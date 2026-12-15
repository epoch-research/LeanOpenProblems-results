import Submission.TestDef

/-!
# Passing the guards to the limit

A finite collection of vertices can be read at a common site, preserving
incidences and distinctness. For a free tile there are only finitely many
possible tags. Predicting any fixed one on a set in `uf` would contradict
freeness.
-/

namespace EP713.Tower
open Filter
open scoped Classical

section
variable (T : Tower)

private lemma site_faithful (S : Finset T.Point) :
    ∀ᶠ i in uf, ∀ x ∈ S, ∀ y ∈ S,
      (T.atSite x i = T.atSite y i → x = y) ∧
      (T.graph.Adj x y → (T.G i).Adj (T.atSite x i) (T.atSite y i)) := by
  simp only [eventually_all_finset, eventually_and, Ultrafilter.eventually_imp,
    eventually_const, ← T.eq_iff]
  intro x _ y _
  exact ⟨id, id⟩

private noncomputable def siteTile (a : Tile T.Point) (i : ℕ) : Tile (T.Base i) where
  p j o := T.atSite (a.p j o) i
  t j o := T.atSite (a.t j o) i
  c j := T.atSite (a.c j) i

private lemma siteTile_side (a : Tile T.Point) (i k : ℕ) (b : Bool) :
    (T.siteTile a i).side k b = fun o => T.atSite (a.side k b o) i := by
  cases b <;> rfl

private lemma siteTile_tags (a : Tile T.Point) (i k : ℕ) (b : Bool) :
    (T.siteTile a i).tags k b = (a.tags k b).image (fun w => T.atSite w i) := by
  rw [Tile.tags, siteTile_side, Tile.tags]
  simp only [Tile.core, bank, siteTile, Finset.image_union,
    Finset.biUnion_image, Finset.image_image, Function.comp_def]
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]

open Finset in
private lemma siteTile_valid {L M : T.Point} {a : Tile T.Point} {k : ℕ}
    (ha : a.Valid T.graph L M k) :
    ∀ᶠ i in uf, (T.siteTile a i).Valid (T.G i) (T.atSite L i) (T.atSite M i) k := by
  -- Only these finitely many vertices of the infinite arrays occur in `Valid`.
  let S := insert L (insert M (a.core k ∪ (range (k+1)).biUnion fun j => bank (a.p j)))
  have hL : L ∈ S := mem_insert_self ..
  have hM : M ∈ S := mem_insert_of_mem (mem_insert_self ..)
  have hcore : a.core k ⊆ S := fun _ hw =>
    mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hw))
  have hp (j : ℕ) (hj : j ≤ k) (o : Occ) : a.p j o ∈ S := by
    refine mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ?_)))
    exact ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), mem_image_of_mem _ (mem_univ o)⟩
  have ht (j : ℕ) (hj : j < k) (o : Occ) : a.t j o ∈ S :=
    hcore <| Tile.mem_core.mpr (.inr (.inl ⟨j, o, hj, rfl⟩))
  have hc (j : ℕ) (hj : j < k) : a.c j ∈ S :=
    hcore <| Tile.mem_core.mpr (.inl ⟨j, hj, rfl⟩)
  filter_upwards [T.site_faithful S] with i hi
  have reflect {x y : T.Point} (hx : x ∈ S) (hy : y ∈ S) := (hi x hx y hy).1
  have adj {x y : T.Point} (hx : x ∈ S) (hy : y ∈ S) := (hi x hx y hy).2
  have ne {x y : T.Point} (hx : x ∈ S) (hy : y ∈ S) (h : x ≠ y) := mt (reflect hx hy) h
  have car {x : T.Point} (hx : x ∈ S) (h : x ≠ L ∧ x ≠ M) :=
    And.intro (ne hx hL h.1) (ne hx hM h.2)
  refine {
    on_car := ?_
    left := fun j hj o => adj (ht j hj o) (hp j hj.le o) (ha.left j hj o)
    right := fun j hj o => adj (ht j hj o) (hp _ hj o) (ha.right j hj o)
    center := fun j hj o => adj (ht j hj o) (hc j hj) (ha.center j hj o)
    pp := fun j l hj hl o r h => ha.pp j l hj hl o r (reflect (hp j hj o) (hp l hl r) h)
    tt := fun j l hj hl o r h => ha.tt j l hj hl o r (reflect (ht j hj o) (ht l hl r) h)
    cc := fun j l hj hl h => ha.cc j l hj hl (reflect (hc j hj) (hc l hl) h)
    pt := fun j l hj hl o r => ne (hp j hj o) (ht l hl r) (ha.pt j l hj hl o r)
    pc := fun j l hj hl o => ne (hp j hj o) (hc l hl) (ha.pc j l hj hl o)
    tc := fun j l hj hl o => ne (ht j hj o) (hc l hl) (ha.tc j l hj hl o)
    p_car := fun j hj o => car (hp j hj o) (ha.p_car j hj o)
    t_car := fun j hj o => car (ht j hj o) (ha.t_car j hj o)
    c_car := fun j hj => car (hc j hj) (ha.c_car j hj) }
  intro j hj o
  have hmem : carrier L M j ∈ S := by unfold carrier; split <;> assumption
  rw [show carrier (T.atSite L i) (T.atSite M i) j = T.atSite (carrier L M j) i by
    unfold carrier; split <;> rfl]
  exact adj hmem (hp j hj o) (ha.on_car j hj o)

private lemma site_arrangement (L M : T.Point) (hlm : L ≠ M)
    (x : Joint → T.Point) (y : Letter → Occ → T.Point)
    (hx : Function.Injective x) (hy : Function.Injective (fun z : Letter × Occ => y z.1 z.2))
    (hxy : ∀ j s o, x j ≠ y s o) (hcar : ∀ j, x j ≠ L ∧ x j ≠ M)
    (hon : ∀ j, T.graph.Adj L (x j)) :
    ∀ᶠ i in uf, T.atSite L i ≠ T.atSite M i ∧
      Function.Injective (fun j => T.atSite (x j) i) ∧
      Function.Injective (fun z : Letter × Occ => T.atSite (y z.1 z.2) i) ∧
      (∀ j s o, T.atSite (x j) i ≠ T.atSite (y s o) i) ∧
      (∀ j, T.atSite (x j) i ≠ T.atSite L i ∧ T.atSite (x j) i ≠ T.atSite M i) ∧
      (∀ j, (T.G i).Adj (T.atSite L i) (T.atSite (x j) i)) := by
  simp only [Function.Injective, eventually_and, eventually_all, ne_eq, Ultrafilter.eventually_not,
    Ultrafilter.eventually_imp, eventually_const, ← T.eq_iff]
  exact ⟨hlm, hx, hy, hxy, hcar, hon⟩

end

theorem locked_of_guards (T : Tower) (d : Finset T.Point → ℝ)
    (hpred : ∀ k L M u w, (∀ᶠ i in uf, T.atSite w i ∈ T.pred i k (T.atSite L i)
         (T.atSite M i) (fun o => T.atSite (u o) i)) →
         let A := insert L (insert M (bank u))
         d (insert w A) ≤ d A) : Locked T.graph d := by
  intro k hk L M hlm x y hx hy hxy hcar hon hfree
  have htiles : ∀ᶠ i in uf, ∀ s b, ∃ a : Tile (T.Base i),
      a.Valid (T.G i) (T.atSite L i) (T.atSite M i) k ∧
      a.p 0 = (fun o => T.atSite (x (port s b o)) i) ∧
      a.p k = (fun o => T.atSite (y s o) i) ∧
      ∀ c, Disjoint (T.pred i k (T.atSite L i) (T.atSite M i) (a.side k c))
        (a.tags k (!c)) := by
    simp only [eventually_all]
    intro s b
    obtain ⟨a, ha, h0, hfinish, hdim⟩ := hfree s b
    -- For both orientations, exclude every tag of the opposite bank and core.
    have avoid : ∀ᶠ i in uf, ∀ c, ∀ w ∈ a.tags k (!c),
        T.atSite w i ∉ T.pred i k (T.atSite L i) (T.atSite M i)
          (fun o => T.atSite (a.side k c o) i) := by
      simp only [eventually_all, eventually_all_finset]
      intro c w hw
      exact Ultrafilter.eventually_not.mpr fun h =>
        not_le_of_gt (hdim c w hw) (hpred k L M (a.side k c) w h)
    filter_upwards [T.siteTile_valid ha, avoid] with i hi hi'
    refine ⟨T.siteTile a i, hi, ?_, ?_, ?_⟩
    · simp only [siteTile, h0]
    · simp only [siteTile, hfinish]
    · intro c
      rw [siteTile_side, siteTile_tags, Finset.disjoint_right]
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact hi' c w hw
  have blocked : ∀ᶠ i in uf, Guarded (T.G i) k (T.pred i k) :=
    (T.blocked k hk).filter_mono Nat.hyperfilter_le_atTop
  have arr := T.site_arrangement L M hlm x y hx hy hxy hcar hon
  obtain ⟨i, hg, ⟨hlm', hx', hy', hxy', hcar', hon'⟩, ht⟩ :=
    (blocked.and (arr.and htiles)).exists
  exact hg (T.atSite L i) (T.atSite M i) hlm' (fun j => T.atSite (x j) i)
    (fun s o => T.atSite (y s o) i) hx' hy' hxy' hcar' hon' ht

end EP713.Tower
