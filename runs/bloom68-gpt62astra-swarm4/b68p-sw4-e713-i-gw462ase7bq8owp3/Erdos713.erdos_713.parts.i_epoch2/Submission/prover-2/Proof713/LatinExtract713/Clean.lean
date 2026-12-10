import Submission.Proof713.LatinExtract713.Net
import Submission.Proof713.LatinExtract713.Select

/-! # Turning one three-star into a clean partial Latin array on actual vertices

The complement of the retained corner set is an explicit union. For actual-label
separation we discard the hub, the directions, and *all their neighbors*. For each
pair of pencils we discard the **whole** repeated fibers, costing at most twice
their excess. Thus the cleanup uses no completion, matching, or part-respecting
assumption on the graph. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph Erdos713.Twins
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Points lying on a repeated, non-diagonal pair of pencil lines. -/
def clashes (G : SimpleGraph V) (x y : V) : Finset V :=
  (nb G x ×ˢ nb G y).biUnion fun rs ↦
    if rs.1 ≠ rs.2 ∧ 1 < cg G rs.1 rs.2 then cn G rs.1 rs.2 else ∅

theorem mem_clashes_of {G : SimpleGraph V} {x y p r s : V} (hr : G.Adj x r)
    (hs : G.Adj y s) (hrs : r ≠ s) (hc : 1 < cg G r s) (hp : p ∈ cn G r s) :
    p ∈ clashes G x y := by
  apply mem_biUnion.mpr; refine ⟨(r,s), mk_mem_product (mem_nb.mpr hr) (mem_nb.mpr hs), ?_⟩
  change p ∈ (if r ≠ s ∧ 1 < cg G r s then cn G r s else ∅)
  rwa [if_pos ⟨hrs, hc⟩]

theorem card_clashes_le (G : SimpleGraph V) (x y : V) : #(clashes G x y) ≤ 2 * load G x y := by
  unfold clashes; apply card_biUnion_le.trans
  rw [sum_product]; unfold load; simp_rw [mul_sum]
  apply sum_le_sum; intro r _; apply sum_le_sum; intro s _
  split_ifs with h
  · change cg G r s ≤ 2 * spill G r s
    have hrs : r ≠ s := h.1
    have hc : 1 < cg G r s := h.2
    rw [spill, if_pos hrs]; omega
  · simp

namespace Axes
variable {G : SimpleGraph V} (a : Axes G)

def special := insert a.hub (univ.image a.dir)

theorem card_special : #(a.special) ≤ 4 := by
  have h := card_insert_le a.hub (univ.image a.dir)
  have h' : #(univ.image a.dir) ≤ 3 := card_image_le.trans (by simp)
  unfold special; omega

@[simp] theorem hub_special : a.hub ∈ a.special := mem_insert_self ..
@[simp] theorem dir_special (i : Fin 3) : a.dir i ∈ a.special :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

/-- Including closed neighborhoods is essential: the point and line copies have
identical underlying vertex labels in an ordinary graph. -/
def reserved := a.special.biUnion fun t ↦ insert t (nb G t)

def unavailable := univ.biUnion fun i ↦ missing G (a.dir i)

def colliding := (univ : Finset (Fin 3 × Fin 3)).biUnion fun ij ↦
  if ij.1 < ij.2 then clashes G (a.dir ij.1) (a.dir ij.2) else ∅

def pool (i : Fin 3) := nb G (a.dir i) \ a.special

def field := (a.reserved ∪ a.unavailable ∪ a.colliding)ᶜ

theorem pool_iff (i : Fin 3) (l : V) :
    l ∈ a.pool i ↔ G.Adj (a.dir i) l ∧ l ≠ a.hub ∧ ∀ j, l ≠ a.dir j := by
  simp [pool, special, eq_comm]

theorem hub_unique (i j : Fin 3) (hij : i ≠ j) : cn G (a.dir i) (a.dir j) = {a.hub} := by
  have hm := mem_cn.mpr ⟨a.incident i, a.incident j⟩
  have hc := (a.ordinary i j hij).2
  exact eq_singleton_iff_unique_mem.mpr ⟨hm, fun x hx ↦ card_le_one.mp hc.le x hx _ hm⟩

theorem pools_disjoint (i j : Fin 3) (hij : i ≠ j) : Disjoint (a.pool i) (a.pool j) := by
  apply Finset.disjoint_left.mpr; intro l hi hj
  obtain ⟨h₁,h₂,_⟩ := (a.pool_iff i l).mp hi
  have ht := mem_cn.mpr ⟨h₁, ((a.pool_iff j l).mp hj).1⟩
  rw [a.hub_unique i j hij] at ht; exact h₂ (mem_singleton.mp ht)

theorem card_field_loss_le (D : ℕ) (hd : ∀ x, deg G x ≤ D) :
    Fintype.card V - #(a.field) ≤ 4 * (D+1) + misses G a.dir + 2 * loads G a.dir := by
  have H₁ : #(a.reserved) ≤ 4 * (D+1) := calc
    _ ≤ ∑ t ∈ a.special, #(insert t (nb G t)) := card_biUnion_le
    _ ≤ ∑ _t ∈ a.special, (D+1) := sum_le_sum fun t _ ↦ (card_insert_le t _).trans (Nat.add_le_add_right (hd t) 1)
    _ = _ * (D+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ a.card_special
  have H₂ : #(a.unavailable) ≤ misses G a.dir := card_biUnion_le
  have H₃ : #(a.colliding) ≤ 2 * loads G a.dir := calc
    _ ≤ ∑ ij : Fin 3 × Fin 3, #(if ij.1 < ij.2 then clashes G (a.dir ij.1) (a.dir ij.2) else ∅) := card_biUnion_le
    _ ≤ ∑ ij : Fin 3 × Fin 3, (if ij.1 < ij.2 then 2 * load G (a.dir ij.1) (a.dir ij.2) else 0) := by
      apply sum_le_sum; intro ij _; split_ifs
      · exact card_clashes_le ..
      · simp
    _ = _ := by simp [Fintype.sum_prod_type, Fin.sum_univ_three, loads, Fin.reduceLT]; ring
  have h₀ := card_union_le a.reserved a.unavailable
  have h₁ := card_union_le (a.reserved ∪ a.unavailable) a.colliding
  have h₂ := card_compl_add_card (a.reserved ∪ a.unavailable ∪ a.colliding)
  unfold field; omega

/-- Simultaneously avoid all reserved actual labels and all neighbors of reserved labels. -/
theorem field_away {p : V} (hp : p ∈ a.field) {t : V} (ht : t ∈ a.special) :
    p ≠ t ∧ ¬G.Adj t p := by
  have H : p ∉ a.reserved := fun h ↦ mem_compl.mp hp (mem_union_left _ (mem_union_left _ h))
  have H' : p ∉ insert t (nb G t) := fun h ↦ H (mem_biUnion.mpr ⟨t,ht,h⟩)
  simpa only [mem_insert, mem_nb, not_or] using H'

theorem field_ord {p : V} (hp : p ∈ a.field) (i : Fin 3) : Ordinary G (a.dir i) p := by
  by_contra H
  have h : p ∈ missing G (a.dir i) := mem_filter.mpr ⟨mem_univ _, H⟩
  have h' : p ∈ a.unavailable := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  exact mem_compl.mp hp (mem_union_left _ (mem_union_right _ h'))

theorem field_no_clash {p : V} (hp : p ∈ a.field) {i j : Fin 3} (hij : i < j) :
    p ∉ clashes G (a.dir i) (a.dir j) := by
  intro h
  have h' : p ∈ a.colliding := mem_biUnion.mpr ⟨(i,j),mem_univ _,by simpa only [hij,if_true] using h⟩
  exact mem_compl.mp hp (mem_union_right _ h')

private theorem exists_tag (i : Fin 3) (p : ↥a.field) : ∃ r, cn G (a.dir i) p.val = {r} :=
  card_eq_one.mp (a.field_ord p.property i).2

def chosen (i : Fin 3) (p : ↥a.field) : V := (a.exists_tag i p).choose

theorem chosen_unique (i : Fin 3) (p : ↥a.field) : cn G (a.dir i) p.val = {a.chosen i p} :=
  (a.exists_tag i p).choose_spec

theorem chosen_adj (i : Fin 3) (p : ↥a.field) : G.Adj (a.dir i) (a.chosen i p) ∧ G.Adj p.val (a.chosen i p) := by
  apply mem_cn.mp; rw [a.chosen_unique]; simp

theorem chosen_mem (i : Fin 3) (p : ↥a.field) : a.chosen i p ∈ a.pool i := by
  obtain ⟨hd,hp⟩ := a.chosen_adj i p
  exact mem_sdiff.mpr ⟨mem_nb.mpr hd, fun hs ↦ (a.field_away p.property hs).2 hp.symm⟩

private theorem pair_inj_lt {i j : Fin 3} (hij : i < j) :
    Function.Injective fun p : ↥a.field ↦ (a.chosen i p, a.chosen j p) := by
  intro p q he
  let r := a.chosen i p
  let s := a.chosen j p
  have hrs : r ≠ s := by
    intro h
    apply Finset.disjoint_left.mp (a.pools_disjoint i j hij.ne) (a.chosen_mem i p)
    change r ∈ a.pool j; rw [h]; exact a.chosen_mem j p
  have hp : p.val ∈ cn G r s := mem_cn.mpr ⟨(a.chosen_adj i p).2.symm, (a.chosen_adj j p).2.symm⟩
  have hq : q.val ∈ cn G r s := by
    apply mem_cn.mpr
    dsimp only [r,s]; rw [show a.chosen i p = a.chosen i q from congrArg Prod.fst he,
      show a.chosen j p = a.chosen j q from congrArg Prod.snd he]
    exact ⟨(a.chosen_adj i q).2.symm, (a.chosen_adj j q).2.symm⟩
  have hc : cg G r s ≤ 1 := by
    by_contra! h
    exact a.field_no_clash p.property hij (mem_clashes_of (a.chosen_adj i p).1 (a.chosen_adj j p).1 hrs h hp)
  exact Subtype.ext (card_le_one.mp hc _ hp _ hq)

theorem pair_inj {i j : Fin 3} (hij : i ≠ j) :
    Function.Injective fun p : ↥a.field ↦ (a.chosen i p, a.chosen j p) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact a.pair_inj_lt h
  · intro p q he; exact a.pair_inj_lt h (congrArg Prod.swap he)

/-- Given a star with ordinary pairs of directions, produce the actual labeled array. -/
def toCleanNet (D : ℕ) (hd : ∀ x, deg G x ≤ D) : CleanNet G D where
  hub := a.hub
  dir := a.dir
  dir_inj := fun i j h ↦ by by_contra hij; exact (a.ordinary i j hij).1 h
  incident := a.incident
  unique_hub := a.hub_unique
  pencil := a.pool
  pencil_spec := a.pool_iff
  pencil_cap := fun i ↦ (card_le_card sdiff_subset).trans (hd (a.dir i))
  pencil_disjoint := a.pools_disjoint
  corners := a.field
  corner_hub := fun _p hp ↦ (a.field_away hp a.hub_special).1
  corner_dir := fun _p hp i ↦ (a.field_away hp (a.dir_special i)).1
  corner_pencil := fun p hp i h ↦ (a.field_away hp (a.dir_special i)).2 ((a.pool_iff i p).mp h).1
  tag := a.chosen
  tag_mem := a.chosen_mem
  tag_unique := a.chosen_unique
  latin := fun _ _ ↦ a.pair_inj

end Axes

/-- **Finite low-excess graph to clean partial Latin array.**
The smallness threshold and the conclusion use only integers. The second bound is
on the number of missing actual corners, *not* on labeled copies with multiplicity. -/
theorem exists_cleanNet (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D)
    (hsep : 3 * budget G D < Fintype.card V * Q G) :
    ∃ N : CleanNet G D, (Fintype.card V - N.corners.card) * Q G ≤
      4 * (D+1) * Q G + 6 * budget G D := by
  obtain ⟨a,ha⟩ := exists_axes G D hd hsep
  refine ⟨a.toCleanNet D hd, ?_⟩
  change (Fintype.card V - #(a.field)) * Q G ≤ _
  have H := Nat.mul_le_mul_right (Q G) (a.card_field_loss_le D hd)
  nlinarith only [H, ha, Nat.zero_le (misses G a.dir * Q G)]

end
end Erdos713.LatinExtract
