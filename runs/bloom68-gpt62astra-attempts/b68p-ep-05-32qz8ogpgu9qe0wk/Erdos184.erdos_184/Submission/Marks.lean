import Submission.MarksGroups

/-! Bounded common-hub lists and their reserved spokes. A tail at level `i`
avoids the entire exceptional prefix through `i`, so no edge can be listed
with both orientations, even if pools at different levels overlap. -/
namespace EG184.Marking
open Finset

/-- A fixed subset of at most `k` elements, of size exactly `k` if available. -/
private noncomputable def trim (k : ℕ) (S : Block) : Block :=
  (exists_subset_card_eq (min_le_right k S.card)).choose

private lemma trim_sub (k : ℕ) (S : Block) : trim k S ⊆ S :=
  (exists_subset_card_eq (min_le_right k S.card)).choose_spec.1

private lemma trim_card (k : ℕ) (S : Block) : (trim k S).card = min k S.card :=
  (exists_subset_card_eq (min_le_right k S.card)).choose_spec.2

private noncomputable def hubs (k : ℕ) (E : ES) (R : Block) (x y : ℕ) : Block :=
  trim k ((nb E x ∩ nb E y) ∩ R)

private lemma hubs_symm (k : ℕ) (E : ES) (R : Block) (x y : ℕ) :
    hubs k E R x y = hubs k E R y x :=
  congrArg (fun S : Block => trim k (S ∩ R)) (inter_comm ..)

/-- The unique group of this level containing a given marked vertex. -/
private noncomputable def groupOf {J : Family} {x : ℕ} (h : x ∈ J.biUnion id) : Block :=
  (mem_biUnion.mp h).choose

private lemma groupOf_eq {J : Family} {B : Block} {x : ℕ} (hd : (J : Set Block).PairwiseDisjoint id)
    (h : x ∈ J.biUnion id) (hB : B ∈ J) (hx : x ∈ B) : groupOf h = B := by
  obtain ⟨hG, hxG⟩ := (mem_biUnion.mp h).choose_spec
  exact hd.elim hG hB (not_disjoint_iff.mpr ⟨x, hxG, hx⟩)

variable {l b : ℕ}

/-- Union of the pair lists incident to `x` in its own group. Pairs with an
exceptional endpoint, and diagonal pairs, contribute no list. -/
private noncomputable def atLevel (s : Scales l b) (m : Marks l) (E : ES) (i : Fin l)
    (x : ℕ) : Block :=
  if hx : x ∈ m.U i \ m.exc i then
    let B := groupOf (J := m.gr i) (mem_sdiff.mp hx).1
    ((B \ m.exc i).erase x).biUnion fun y => hubs (16*(s.p i)^4) E (m.pool i) x y
  else ∅

private noncomputable def outAll (s : Scales l b) (m : Marks l) (E : ES) (x : ℕ) : Block :=
  univ.biUnion fun i => atLevel s m E i x

private noncomputable def reserveAt (s : Scales l b) (m : Marks l) (E : ES) (i : Fin l) : ES :=
  (m.U i).biUnion fun x => (atLevel s m E i x).image fun h => s(x,h)

variable {s : Scales l b} {m : Marks l} {E : ES} {A : Block}

private lemma atLevel_eq (p : Prepared s m E A) {i : Fin l} {B : Block} {x : ℕ}
    (ht : x ∈ m.U i \ m.exc i) (hB : B ∈ m.gr i) (hx : x ∈ B) :
    atLevel s m E i x = ((B \ m.exc i).erase x).biUnion fun y => hubs (16*(s.p i)^4) E (m.pool i) x y := by
  rw [atLevel, dif_pos ht]
  exact congrArg (fun G : Block => ((G \ m.exc i).erase x).biUnion fun y => hubs (16*(s.p i)^4) E (m.pool i) x y)
    (groupOf_eq (p.packed i).dis _ hB hx)

private lemma atLevel_info {i : Fin l} {x h : ℕ} (hh : h ∈ atLevel s m E i x) :
    x ∈ m.U i ∧ x ∉ m.exc i ∧ h ∈ m.pool i ∧ s(x,h) ∈ E := by
  unfold atLevel at hh
  split at hh
  next hx =>
    obtain ⟨y, _, hh⟩ := mem_biUnion.mp hh
    have hmem := trim_sub (16*(s.p i)^4) ((nb E x ∩ nb E y) ∩ m.pool i) hh
    obtain ⟨hxy, hR⟩ := mem_inter.mp hmem
    exact ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, hR, mem_nb.mp (mem_inter.mp hxy).1⟩
  next => simp at hh

private lemma reserve_info {i : Fin l} {e : Sym2 ℕ} (he : e ∈ reserveAt s m E i) :
    ∃ x h : ℕ, h ∈ m.pool i ∧ s(x,h) ∈ E ∧ s(x,h) = e := by
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp he
  obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
  obtain ⟨_, _, hR, hE⟩ := atLevel_info hh
  exact ⟨x, h, hR, hE, rfl⟩

private lemma atLevel_card (p : Prepared s m E A) (i : Fin l) (x : ℕ) (hx : x ∈ m.U i) :
    (atLevel s m E i x).card ≤ (s.p i)^16 * (16*(s.p i)^4) := by
  by_cases ht : x ∈ m.U i \ m.exc i
  · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
    rw [atLevel_eq p ht hB hxB]
    calc
      _ ≤ ((B \ m.exc i).erase x).card * (16*(s.p i)^4) :=
        card_biUnion_le_card_mul _ _ _ fun y _ => (trim_card _ _).le.trans (min_le_left ..)
      _ ≤ B.card * (16*(s.p i)^4) := Nat.mul_le_mul_right _
        (card_le_card ((erase_subset ..).trans sdiff_subset))
      _ = _ := by rw [((p.packed i).group B hB).1]
  · simp [atLevel, ht]

private lemma reserve_card (p : Prepared s m E A) (i : Fin l) :
    (reserveAt s m E i).card ≤ 64*A.card*(s.p i)^20 := calc
  _ ≤ (m.U i).card * ((s.p i)^16 * (16*(s.p i)^4)) :=
    card_biUnion_le_card_mul _ _ _ fun x hx => card_image_le.trans (atLevel_card p i x hx)
  _ ≤ A.card * ((s.p i)^16 * (16*(s.p i)^4)) := Nat.mul_le_mul_right _ (card_le_card (p.subU i))
  _ = 16*A.card*(s.p i)^20 := by ring
  _ ≤ 64*A.card*(s.p i)^20 := by gcongr; decide

/-- Read the owner, its admissibility, and the actual reserved edge from an outgoing entry. -/
private lemma out_info {x h : ℕ} (hh : h ∈ outAll s m E x) :
    ∃ i : Fin l, x ∈ m.U i ∧ x ∉ m.exc i ∧ h ∈ m.pool i ∧ s(x,h) ∈ reserveAt s m E i := by
  obtain ⟨i, _, hat⟩ := mem_biUnion.mp hh
  obtain ⟨hx, hn, hR, _⟩ := atLevel_info hat
  exact ⟨i, hx, hn, hR, mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ hat⟩⟩

private lemma pool_sub_exc {i j : Fin l} (hij : i ≤ j) : m.pool i ⊆ m.exc j :=
  fun _ hx => mem_biUnion.mpr ⟨i, mem_Iic.mpr hij, mem_union_left _ hx⟩

private lemma out_directed {x h : ℕ} (hh : h ∈ outAll s m E x) : x ∉ outAll s m E h := by
  intro hx
  obtain ⟨i, _, hxi, hhi, _⟩ := out_info hh
  obtain ⟨j, _, hhj, hxj, _⟩ := out_info hx
  rcases le_total i j with hij | hji
  · exact hhj (pool_sub_exc hij hhi)
  · exact hxi (pool_sub_exc hji hxj)

private lemma out_spoke (p : Prepared s m E A) {i : Fin l} {x h : ℕ} (hx : x ∈ m.U i)
    (hh : h ∈ outAll s m E x) : h ∈ m.pool i ∧ s(x,h) ∈ reserveAt s m E i := by
  obtain ⟨j, hxj, _, hR, he⟩ := out_info hh
  obtain rfl : j = i := p.disU.elim (Set.mem_univ _) (Set.mem_univ _)
    (not_disjoint_iff.mpr ⟨x, hxj, hx⟩)
  exact ⟨hR, he⟩

private lemma list_sub_out (p : Prepared s m E A) {i : Fin l} {B : Block} (hB : B ∈ m.gr i)
    {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) (hxe : x ∉ m.exc i) (hye : y ∉ m.exc i) :
    hubs (16*(s.p i)^4) E (m.pool i) x y ⊆ outAll s m E x := by
  have ht : x ∈ m.U i \ m.exc i := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B, hB, hx⟩, hxe⟩
  refine Finset.Subset.trans ?_ (subset_biUnion_of_mem (fun j => atLevel s m E j x) (mem_univ i))
  rw [atLevel_eq p ht hB hx]
  exact subset_biUnion_of_mem _ (mem_erase.mpr ⟨hne.symm, mem_sdiff.mpr ⟨hy, hye⟩⟩)

private lemma out_supply (p : Prepared s m E A) {i : Fin l} {B : Block} (hB : B ∈ m.gr i)
    {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) (hxe : x ∉ m.exc i) (hye : y ∉ m.exc i) :
    16*(s.p i)^4 ≤ (outAll s m E x ∩ outAll s m E y).card := by
  have enough : 16*(s.p i)^4 ≤ ((nb E x ∩ nb E y) ∩ m.pool i).card := by
    rcases p.good i B hB with hbad | hgood
    · exact False.elim (hxe (mem_biUnion.mpr ⟨i, mem_Iic.mpr le_rfl, mem_union_right _ (hbad hx)⟩))
    · exact hgood x hx y hy hne
  let L := hubs (16*(s.p i)^4) E (m.pool i) x y
  have hcard : L.card = 16*(s.p i)^4 := (trim_card _ _).trans (min_eq_left enough)
  have hleft : L ⊆ outAll s m E x := list_sub_out p hB hx hy hne hxe hye
  have hright : L ⊆ outAll s m E y := by
    rw [show L = hubs (16*(s.p i)^4) E (m.pool i) y x from hubs_symm ..]
    exact list_sub_out p hB hy hx hne.symm hye hxe
  exact hcard.ge.trans (card_le_card (subset_inter hleft hright))

/-- Fill the two remaining fields without changing any group, pool, or exceptional prefix. -/
private theorem add_lists (p : Prepared s m E A) : ∃ m' : Marks l, MarkOK s m' E A := by
  let m' : Marks l := { m with out := outAll s m E, reserve := reserveAt s m E }
  refine ⟨m', p.subU, p.disU, fun i => (p.packed i).dis, fun i B hB => ((p.packed i).group B hB).1,
    p.maximal, p.poolSub, p.badSub, p.poolSize, p.badSize, ?_, ?_, reserve_card p,
    fun _ _ hh => out_directed hh, fun _ _ hx _ hh => out_spoke p hx hh,
    fun _ _ hB _ hx _ hy hne hxe hye => out_supply p hB hx hy hne hxe hye⟩
  · intro i e he
    obtain ⟨x, h, _, hE, rfl⟩ := reserve_info he
    exact hE
  · intro i e he
    obtain ⟨x, h, hR, _, rfl⟩ := reserve_info he
    exact ⟨h, hR, Sym2.mem_mk_right ..⟩

end EG184.Marking

namespace EG184

/-- Precompute rich groups and bounded, unambiguously owned spoke lists using
only the single-level pool theorem. -/
theorem makeMarks_of_pool : HubPool → MakeMarks := by
  intro hub
  obtain ⟨b0, prepare⟩ := Marking.prepare_of_pool hub
  refine ⟨b0, ?_⟩
  intro l b s E A hb hb64 _ hA
  obtain ⟨m, hm⟩ := prepare s E A hb hb64 hA
  exact Marking.add_lists hm

end EG184
