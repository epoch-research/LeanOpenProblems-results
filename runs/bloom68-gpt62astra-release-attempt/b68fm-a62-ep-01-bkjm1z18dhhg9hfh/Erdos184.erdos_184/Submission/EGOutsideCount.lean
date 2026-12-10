import Submission.EGOutsidePack

/-!
# Counting exterior jobs and saturated vertices

Take the first edge of every booked word. These form a sublist of all the
booked edges and so are globally distinct, even across different batches.
There are no edges of the original graph inside `W`, so each chosen edge is
represented by one of the incidences counted by the given cut size.
-/

namespace EG.Exterior

open Finset
open EG.Inner (available)

private def charge (l : Leg) : Edge := s(l.a, nextVertex l)

private theorem charges_sublist (ls : List Leg) : (ls.map charge).Sublist (ls.flatMap Leg.edges) := by
  induction ls with
  | nil => exact .slnil
  | cons l ls ih => exact (List.singleton_sublist.mpr (first_edge l)).append ih

theorem Ledger.boundary {V P W : Finset ℕ} {J R : Edges} {d k D : ℕ} {bs : Batches}
    (h : Ledger (V \ P) W J d k D bs R) (hv : Valid (V \ P) J) (hww : restrict J W = ∅) :
    bs.flatten.length ≤ cutSize J W (V \ W) := by
  classical
  let pairs := W.sigma (α := fun _ => ℕ) fun a => neigh J a (V \ W)
  let C : Edges := pairs.image fun p => s(p.1,p.2)
  have hsub : (bs.flatten.map charge).toFinset ⊆ C := by
    intro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨ls, hls, hl⟩ := List.mem_flatten.mp hl
    have p := (h.uniform ls hls).1.paths l hl
    have heJ := p.edges _ (first_edge l)
    have hout : nextVertex l ∉ W := fun hw => notMem_empty _ (hww ▸ mk_mem_restrict.mpr ⟨heJ, p.start, hw⟩)
    have hin := (mem_sdiff.mp (hv _ _ heJ).2.1).1
    exact mem_image.mpr ⟨⟨l.a, nextVertex l⟩, mem_sigma.mpr ⟨p.start,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hin, hout⟩, heJ⟩⟩, rfl⟩
  have hn : (bs.flatten.flatMap Leg.edges).Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le h.used_le J.nodup)
  have hc := card_le_card hsub
  rw [List.toFinset_card_of_nodup (hn.sublist (charges_sublist _)), List.length_map] at hc
  exact hc.trans (card_image_le.trans (card_sigma ..).le)

theorem uniform_length {bs : Batches} {k : ℕ} (h : ∀ ls ∈ bs, ls.length = k) :
    bs.flatten.length = bs.length*k := by
  induction bs with
  | nil => simp
  | cons ls bs ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp h
    simp [hl, ih ht, Nat.succ_mul, Nat.add_comm]

private theorem ends_length (ls : List Leg) : (ls.flatMap Leg.ends).length = 2*ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [Leg.ends, ih, Nat.mul_succ]

/-- The complement of the available vertices costs at least `D` ends each. -/
theorem saturated_mass (S : Finset ℕ) (bs : Batches) (D : ℕ) :
    (S \ available S bs D).card * D ≤ 2*bs.flatten.length := by
  classical
  let Z := S \ available S bs D
  let m : Multiset ℕ := ↑(jobEnds bs)
  calc
    _ = ∑ _x ∈ Z, D := by simp [Z]
    _ ≤ ∑ x ∈ Z, m.count x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hxS, hout⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun hlt => hout (mem_filter.mpr ⟨hxS, (by simpa only [m, Multiset.coe_count] using hlt)⟩)
    _ ≤ ∑ x ∈ Z ∪ m.toFinset, m.count x := sum_le_sum_of_subset subset_union_left
    _ = m.card := Multiset.sum_count_eq_card fun _ hx => mem_union_right _ (Multiset.mem_toFinset.mpr hx)
    _ = _ := ends_length _

end EG.Exterior
