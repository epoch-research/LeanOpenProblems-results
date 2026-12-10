import Submission.EG.PathPartitionInsert

/-! Enumerate a multiset packing with natural indices, translate multiplicities
into `Load`, and discard singleton vertex lists. -/

namespace EG.PathPacking

theorem enum_bag (D : Bag) : ∃ (I : Finset ℕ) (p : ℕ → List ℕ), D = I.val.map p := by
  induction D using Multiset.induction with
  | empty => exact ⟨∅,fun _ => [],by simp⟩
  | cons l D ih =>
    obtain ⟨I,p,rfl⟩ := ih
    let k := I.sup id + 1
    have hk : k ∉ I := fun h => by
      have hh : I.sup id + 1 ≤ I.sup id := Finset.le_sup (f := id) h
      omega
    let q := fun i => if i = k then l else p i
    have he : I.val.map q = I.val.map p := Multiset.map_congr rfl fun i hi => by
      have hne : i ≠ k := fun e => hk (e ▸ hi)
      simp [q,hne]
    exact ⟨insert k I,q,by rw [Finset.insert_val_of_notMem hk,Multiset.map_cons,he]; simp [q]⟩

theorem singleton_of_equal {V : Vs} {p : List ℕ} (hg : Good V p) (h : p.headD 0 = p.getLastD 0) :
    ∃ z, p = [z] := by
  apply (hg.2.1.head_eq_getLast_iff hg.1).mp
  simpa [List.head?_eq_some_head hg.1, List.getLast?_eq_some_getLast hg.1] using h

theorem ends_mem {V : Vs} {D : Bag} (hg : Valid V D) {z : ℕ} (hz : z ∈ ends D) : z ∈ V := by
  obtain ⟨p,hp,hz⟩ := Multiset.mem_bind.mp hz
  obtain ⟨q,hpq,hq,-,-⟩ := orient hz
  have hgood := (hg p hp).perm hpq
  obtain ⟨a,b,rfl⟩ := List.exists_cons_of_ne_nil hgood.1
  exact hq ▸ hgood.2.2 _ List.mem_cons_self

theorem ends_card (D : Bag) : (ends D).card = D.card + D.card := by
  induction D using Multiset.induction with
  | empty => simp [ends]
  | cons l D ih => simp only [ends,Multiset.cons_bind,tips,Multiset.card_add,
      Multiset.card_singleton,Multiset.card_cons] at *; omega

theorem pack_card {V : Vs} {D : Bag} (hg : Valid V D) (hb : ∀ z ∈ V, (ends D).count z ≤ 2) :
    D.card ≤ V.card := by
  have hle : ends D ≤ V.val + V.val := by
    apply Multiset.le_iff_count.mpr
    intro z
    rw [Multiset.count_add]
    by_cases hz : z ∈ V
    · have hpos := Multiset.count_pos.mpr (show z ∈ V.val from hz)
      have := hb z hz
      omega
    · rw [Multiset.count_eq_zero.mpr (fun ha => hz (ends_mem hg ha))]; omega
  have := Multiset.card_le_card hle
  rw [ends_card, Multiset.card_add] at this
  change _ ≤ V.val.card
  omega

/-- Removing the vacuous paths can only decrease each load. -/
theorem index_pack {V : Vs} {E : Ed} {D : Bag} (hg : Valid V D) (he : edges D = E.val)
    (hb : ∀ z ∈ V, (ends D).count z ≤ 2) : PathPartition V E := by
  classical
  obtain ⟨I,p,hD⟩ := enum_bag D
  let x := fun i => (p i).headD 0
  let y := fun i => (p i).getLastD 0
  let J := I.filter (fun i => x i ≠ y i)
  have hgI {i} (hi : i ∈ I) : Good V (p i) := hg _ (hD ▸ Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  have heI : (I.val.bind fun i => links (p i)) = E.val := by
    simpa only [hD,edges,Multiset.bind_map] using he
  have hmem {i e} (hi : i ∈ I) (hm : e ∈ pedges (p i)) : e ∈ E := by
    rw [← links_support,Multiset.mem_toFinset] at hm
    exact (show e ∈ E.val from heI ▸ Multiset.mem_bind.mpr ⟨i,hi,hm⟩)
  have htI : ends D = I.val.map x + I.val.map y := by
    rw [hD, ends, Multiset.bind_map]
    simp only [tips, Multiset.bind_add, Multiset.bind_singleton]; rfl
  have loadI (z : ℕ) : Load I x y z = (ends D).count z := by
    rw [htI, Multiset.count_add, Multiset.count_map, Multiset.count_map]
    simp [Load, Finset.card, Finset.filter_val, eq_comm]
  have hJI : J ⊆ I := Finset.filter_subset ..
  refine ⟨J,x,y,p,?_,?_,?_,?_,?_⟩
  · intro i hi
    have g := hgI (hJI hi)
    exact ⟨⟨by simp [x,List.head?_eq_some_head g.1],by simp [y,List.getLast?_eq_some_getLast g.1],
      g.2.1,fun _ hz => g.2.2 _ (List.mem_toFinset.mp hz),fun _ h => hmem (hJI hi) h⟩,(Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj hij
    have hd := (Multiset.nodup_bind.mp (heI ▸ E.nodup)).2.forall (a := i) (hJI hi) (b := j) (hJI hj) hij
    exact Finset.disjoint_left.mpr fun e ei ej => Multiset.disjoint_left.mp hd
      (by simpa [← links_support] using ei) (by simpa [← links_support] using ej)
  · ext e
    refine Finset.mem_biUnion.trans ⟨fun ⟨i,hi,hm⟩ => hmem (hJI hi) hm,fun hm => ?_⟩
    have hm' : e ∈ I.val.bind (fun i => links (p i)) := heI ▸ hm
    obtain ⟨i,hi,hei⟩ := Multiset.mem_bind.mp hm'
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,by simpa [← links_support] using hei⟩
    intro xy
    obtain ⟨z,hh⟩ := singleton_of_equal (hgI hi) xy
    simp [hh,links] at hei
  · have hcard : I.card = D.card := by simp [hD]
    exact (Finset.card_le_card hJI).trans (hcard ▸ pack_card hg hb)
  · intro z
    calc
      Load J x y z ≤ Load I x y z := Nat.add_le_add
        (Finset.card_le_card (Finset.filter_subset_filter _ hJI))
        (Finset.card_le_card (Finset.filter_subset_filter _ hJI))
      _ = _ := loadI z
      _ ≤ 2 := by
        by_cases hz : z ∈ V
        · exact hb _ hz
        · simp [Multiset.count_eq_zero.mpr (fun ha => hz (ends_mem hg ha))]

end EG.PathPacking
