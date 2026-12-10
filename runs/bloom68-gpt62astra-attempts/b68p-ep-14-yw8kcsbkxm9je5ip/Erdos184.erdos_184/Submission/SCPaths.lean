import Submission.Core

/-!
# Closing paths with three reserved hubs

The body edges avoid all three hubs. Each leaf has at most two ends to handle.
While processing a list of paths we maintain, at each leaf, that the number
of unavailable hubs plus the number of unprocessed ends is at most two.
-/

namespace EG184.SmallCover

private def bodies (D : List Word) : Edges := (D.flatMap wordEdges).toFinset

private lemma bodies_cons (w : Word) (D : List Word) :
    bodies (w :: D) = edgeSet w ∪ bodies D := List.toFinset_append

private def load (D : List Word) (v : ℕ) : ℕ := (D.flatMap Lovasz.endpoints).count v

private lemma load_cons (w : Word) (D : List Word) (v : ℕ) :
    load (w :: D) v = (Lovasz.endpoints w).count v + load D v := by simp [load]

private def hits (S : Finset ℕ) (D : List Word) := ∑ v ∈ S, load D v

private lemma hits_cons (S : Finset ℕ) (w : Word) (D : List Word) :
    hits S (w :: D) = (∑ v ∈ S, (Lovasz.endpoints w).count v) + hits S D := by
  simp [hits, load_cons, Finset.sum_add_distrib]

private lemma ends_mem_word {w : Word} (hn : 2 ≤ w.length) {x : ℕ}
    (hx : x ∈ Lovasz.endpoints w) : x ∈ w := by
  cases w with
  | nil => simp at hn
  | cons a t =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp h
      simpa only [List.getLastD_cons] using (List.getLastD_mem_cons (l := t) (a := a))

private lemma edges_tail_subset (a : ℕ) (w : Word) : edgeSet w ⊆ edgeSet (a :: w) := by
  cases w with
  | nil => simp [edgeSet, Lovasz.edges]
  | cons b t => exact fun _ he => List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))

/-- In each successive *pair* of letters at least one belongs to the cover. -/
private lemma length_le_twice_cover (S : Finset ℕ) (w : Word) (hc : Covers S (edgeSet w)) :
    w.length ≤ 2 * (w.filter (· ∈ S)).length + 1 := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t ih _ =>
    obtain ⟨v,hv,hab⟩ := hc s(a,b) (List.mem_toFinset.mpr List.mem_cons_self)
    have hor : a ∈ S ∨ b ∈ S := (Sym2.mem_iff.mp hab).elim (fun e => .inl (e ▸ hv)) (fun e => .inr (e ▸ hv))
    have ht := ih (fun e he => hc e (edges_tail_subset a _ (edges_tail_subset b _ he)))
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp_all [List.filter_cons] <;> omega

private lemma cost_path_le {S : Finset ℕ} {w : Word} (hn : w.Nodup) (hc : Covers S (edgeSet w)) :
    cost (edgeSet w) ≤ 2 * S.card + 1 := by
  have hsub : (w.filter (· ∈ S)).toFinset ⊆ S := by simp [Finset.subset_iff]
  have hlen := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.Nodup.filter _ hn)] at hlen
  have he : (wordEdges w).length ≤ w.length := by simp [Lovasz.edges, List.length_zipWith]
  exact (cost_le_card _).trans ((List.toFinset_card_le _).trans (he.trans
    ((length_le_twice_cover S w hc).trans (by omega))))

private def closingEdges (w : Word) (h : ℕ) : Edges := {s(w.headD 0,h), s(w.getLastD 0,h)}

private lemma mem_closing {b k h : ℕ} (w : Word) (hbh : b ≠ h) :
    s(b,k) ∈ closingEdges w h ↔ b ∈ Lovasz.endpoints w ∧ k = h := by
  simp only [closingEdges, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
    hbh, false_and, or_false, Lovasz.endpoints, List.mem_cons, List.not_mem_nil, or_and_right]

private lemma edgeSet_cons_cons (x y : ℕ) (t : Word) :
    edgeSet (x :: y :: t) = insert s(x,y) (edgeSet (y :: t)) := List.toFinset_cons

private lemma edgeSet_snoc (x : ℕ) (t : Word) (h : ℕ) :
    edgeSet ((x :: t) ++ [h]) = insert s(t.getLastD x,h) (edgeSet (x :: t)) := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    simp only [List.cons_append, edgeSet_cons_cons, List.getLastD_cons]
    rw [show edgeSet (y :: (t ++ [h])) = _ from ih y]
    exact Finset.insert_comm ..

private lemma cost_close {w : Word} {h : ℕ} (hl : 2 ≤ w.length) (hn : w.Nodup) (hh : h ∉ w) :
    cost (edgeSet w ∪ closingEdges w h) ≤ 1 := by
  have hc : Closed ((h :: w) ++ [h]) := ⟨h, w, rfl, by simpa using hl, List.nodup_cons.mpr ⟨hh,hn⟩⟩
  have he : edgeSet ((h :: w) ++ [h]) = edgeSet w ∪ closingEdges w h := by
    cases w with
    | nil => simp at hl
    | cons a t =>
      simp only [List.cons_append, edgeSet_cons_cons]
      rw [show edgeSet (a :: (t ++ [h])) = _ from edgeSet_snoc a t h, Sym2.eq_swap (a := h) (b := a)]
      ext e
      simp only [closingEdges, List.headD_cons, List.getLastD_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
  rw [← he]; exact cost_cycle hc

/-- Palette already used (equivalently, missing from the remaining reserve). -/
private def missing (H : Finset ℕ) (R : Edges) (b : ℕ) : Finset ℕ := H.filter (s(b,·) ∉ R)

private lemma missing_step (H : Finset ℕ) (R : Edges) (w : Word) {b h : ℕ} (hbh : b ≠ h) :
    (missing H (R \ closingEdges w h) b).card ≤
      (missing H R b).card + (Lovasz.endpoints w).count b := by
  have key {k : ℕ} (hk : k ∈ missing H (R \ closingEdges w h) b) :
      k ∈ missing H R b ∨ (b ∈ Lovasz.endpoints w ∧ k = h) := by
    obtain ⟨hkH,hm⟩ := Finset.mem_filter.mp hk
    by_cases hr : s(b,k) ∈ R
    · exact .inr ((mem_closing w hbh).mp (by by_contra hn; exact hm (Finset.mem_sdiff.mpr ⟨hr,hn⟩)))
    · exact .inl (Finset.mem_filter.mpr ⟨hkH,hr⟩)
  by_cases he : b ∈ Lovasz.endpoints w
  · have hsub : missing H (R \ closingEdges w h) b ⊆ insert h (missing H R b) := fun k hk =>
      (key hk).elim (Finset.mem_insert_of_mem ·) (fun hc => Finset.mem_insert.mpr (.inl hc.2))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
    have := List.count_pos_iff.mpr he
    omega
  · have hsub : missing H (R \ closingEdges w h) b ⊆ missing H R b := fun _ hk =>
      (key hk).elim id (fun hc => (he hc.1).elim)
    exact (Finset.card_le_card hsub).trans (Nat.le_add_right ..)

/-- Process paths against a mutable pool `R` of unused reserve edges. The
invariant `hi` implies that, at an end about to be processed, at most one hub
is unavailable. Two such ends cannot rule out all three choices. -/
private lemma process {B S H : Finset ℕ} (hBS : Disjoint B S) (hHS : H ⊆ S) (hH : H.card = 3)
    (D : List Word) (R : Edges) (hp : ∀ w ∈ D, Lovasz.IsPathWord (B ∪ (S \ H)) w)
    (hc : Covers S (bodies D)) (hn : (D.flatMap wordEdges).Nodup) (hd : Disjoint (bodies D) R)
    (hi : ∀ b ∈ B, (missing H R b).card + load D b ≤ 2) :
    cost (bodies D ∪ R) ≤ R.card + (2 * S.card + 1) * hits S D := by
  induction D generalizing R with
  | nil => simpa [bodies, hits, load] using cost_le_card R
  | cons w D ih =>
    have hw := hp w List.mem_cons_self
    rw [bodies_cons] at hc hd ⊢
    obtain ⟨hwR,hDR⟩ := Finset.disjoint_union_left.mp hd
    rw [List.flatMap_cons, List.nodup_append] at hn
    have hwD : Disjoint (edgeSet w) (bodies D) :=
      List.disjoint_toFinset_iff_disjoint.mpr (List.disjoint_iff_ne.mpr hn.2.2)
    have tail (R' : Edges) (hR' : R' ⊆ R)
        (hi' : ∀ b ∈ B, (missing H R' b).card + load D b ≤ 2) :
        cost (bodies D ∪ R') ≤ R'.card + (2 * S.card + 1) * hits S D :=
      ih R' (fun p h => hp p (List.mem_cons_of_mem _ h)) (fun e he => hc e (Finset.mem_union_right _ he))
        hn.2.1 (hDR.mono_right hR') hi'
    by_cases hbad : ∃ v ∈ S, v ∈ Lovasz.endpoints w
    · -- Dismantle this path, charging its length to a cover-end occurrence.
      obtain ⟨v,hvS,hve⟩ := hbad
      have hcharge : 1 ≤ ∑ v ∈ S, (Lovasz.endpoints w).count v :=
        (List.count_pos_iff.mpr hve).trans_le (Finset.single_le_sum (f := fun z => (Lovasz.endpoints w).count z) (fun _ _ => Nat.zero_le _) hvS)
      have ht := tail R Finset.Subset.rfl (fun b hb => by have := hi b hb; rw [load_cons] at this; omega)
      have hwc := cost_path_le hw.2.1 (fun e he => hc e (Finset.mem_union_left _ he))
      rw [Finset.union_assoc, hits_cons, Nat.mul_add]
      have hu := (cost_union (Finset.disjoint_union_right.mpr ⟨hwD,hwR⟩)).trans (Nat.add_le_add hwc ht)
      have hm := Nat.mul_le_mul_left (2 * S.card + 1) hcharge
      omega
    · have hB {b : ℕ} (he : b ∈ Lovasz.endpoints w) : b ∈ B :=
        (Finset.mem_union.mp (hw.2.2 b (ends_mem_word hw.1 he))).elim id
          (fun hs => (hbad ⟨b,(Finset.mem_sdiff.mp hs).1,he⟩).elim)
      have one {b : ℕ} (he : b ∈ Lovasz.endpoints w) : (missing H R b).card ≤ 1 := by
        have := hi b (hB he); rw [load_cons] at this
        have := List.count_pos_iff.mpr he; omega
      let x := w.headD 0
      let y := w.getLastD 0
      have hx : x ∈ Lovasz.endpoints w := List.mem_cons_self
      have hy : y ∈ Lovasz.endpoints w := by simp [y, Lovasz.endpoints]
      have hf : (missing H R x ∪ missing H R y).card < H.card := by
        have := Finset.card_union_le (missing H R x) (missing H R y)
        have := one hx; have := one hy; omega
      obtain ⟨h,hh,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hf
      have hxR : s(x,h) ∈ R := by
        by_contra hn; exact hm (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh,hn⟩))
      have hyR : s(y,h) ∈ R := by
        by_contra hn; exact hm (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh,hn⟩))
      let K := closingEdges w h
      have hK : K ⊆ R := Finset.insert_subset_iff.mpr ⟨hxR, Finset.singleton_subset_iff.mpr hyR⟩
      have ht := tail (R \ K) Finset.sdiff_subset (fun b hb => by
        have hbh : b ≠ h := fun e => Finset.disjoint_left.mp hBS hb (e ▸ hHS hh)
        have hstep := missing_step H R w hbh
        have hbudget := hi b hb
        rw [load_cons] at hbudget
        dsimp only [K]; omega)
      have havoid : h ∉ w := fun hm => (Finset.mem_union.mp (hw.2.2 h hm)).elim
        (fun hb => Finset.disjoint_left.mp hBS hb (hHS hh)) (fun hs => (Finset.mem_sdiff.mp hs).2 hh)
      have heq : (edgeSet w ∪ bodies D) ∪ R = (edgeSet w ∪ K) ∪ (bodies D ∪ (R \ K)) := by
        calc
          _ = (edgeSet w ∪ bodies D) ∪ (K ∪ (R \ K)) := by rw [Finset.union_sdiff_of_subset hK]
          _ = _ := by ac_rfl
      have hdis : Disjoint (edgeSet w ∪ K) (bodies D ∪ (R \ K)) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hwD,hwR.mono_right Finset.sdiff_subset⟩,
           Finset.disjoint_union_right.mpr ⟨hDR.symm.mono_left hK,Finset.disjoint_sdiff⟩⟩
      have hcost := (cost_union hdis).trans (Nat.add_le_add (cost_close hw.1 hw.2.1 havoid) ht)
      have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hK (show K.Nonempty from ⟨s(x,h),Finset.mem_insert_self ..⟩))
      rw [heq, hits_cons, Nat.mul_add]; omega

/-- The budget for one class of leaves. `F` is the body, supported off the
three designated hubs `H`, and the complete rectangle `B × H` is reserved. -/
theorem three_hub_bound {B S H : Finset ℕ} {F : Edges} (hBS : Disjoint B S)
    (hHS : H ⊆ S) (hH : H.card = 3) (hs : Supported (B ∪ (S \ H)) F)
    (hl : Loopless F) (hc : Covers S F) :
    cost (F ∪ Finset.image₂ Sym2.mk B H) ≤ 3 * B.card + (2 * S.card + 1) * (2 * S.card) := by
  let T := B ∪ (S \ H)
  let R := Finset.image₂ Sym2.mk B H
  obtain ⟨D,hp,hedges,hends,_⟩ := Lovasz.path_partition_with_endpoint_bound T F hs hl
  have he : bodies D = F := by
    simpa only [bodies, List.toFinset_coe, Finset.val_toFinset]
      using congrArg Multiset.toFinset hedges
  have hn : (D.flatMap wordEdges).Nodup := Multiset.coe_nodup.mp (hedges ▸ F.nodup)
  have hload (b : ℕ) : load D b ≤ 2 := by
    have hle := Multiset.count_le_of_le b hends
    rw [Multiset.coe_count, Multiset.count_add] at hle
    have := Multiset.nodup_iff_count_le_one.mp T.nodup b
    have := Multiset.nodup_iff_count_le_one.mp (T.filter (fun x => Even (Lovasz.degree F x))).nodup b
    dsimp [load]; omega
  have hd : Disjoint F R := by
    apply Finset.disjoint_left.mpr
    intro e he hm
    obtain ⟨b,_,h,hh,rfl⟩ := Finset.mem_image₂.mp hm
    exact (Finset.mem_union.mp (hs _ he h (Sym2.mem_mk_right ..))).elim
      (fun hb => Finset.disjoint_left.mp hBS hb (hHS hh)) (fun ht => (Finset.mem_sdiff.mp ht).2 hh)
  have hi (b : ℕ) (hb : b ∈ B) : (missing H R b).card + load D b ≤ 2 := by
    have hempty : missing H R b = ∅ := Finset.filter_eq_empty_iff.mpr fun h hh hno =>
      hno (Finset.mem_image₂_of_mem hb hh)
    simpa only [hempty, Finset.card_empty, zero_add] using hload b
  have hcost := process hBS hHS hH D R hp (he ▸ hc) hn (he ▸ hd) hi
  rw [he] at hcost
  have hcount : hits S D ≤ 2 * S.card := calc
    _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ => hload v
    _ = _ := by simp [Nat.mul_comm]
  have hr : R.card ≤ 3 * B.card := by
    simpa only [R, hH, Nat.mul_comm 3] using Finset.card_image₂_le Sym2.mk B H
  exact hcost.trans (Nat.add_le_add hr (Nat.mul_le_mul_left _ hcount))

end EG184.SmallCover
