import Submission.ParkActive

/-! # Near/far parking with two levels of lag

`H j` is indexed by *arrival*. Its near part is thinned in the union of the
current and preceding marked blocks. Its far part is charged at *effective*
index `j-2`, and has only the arriving block as its mouth. -/
namespace EG184.Parking

open Finset Thin

variable {l b : ℕ}

/-- The preceding block, empty at the first index. -/
private def prev (m : Marks l) (i : Fin l) : Block :=
  (univ.filter fun j : Fin l => j.val+1 = i.val).biUnion m.U

private lemma mem_prev {m : Marks l} {i : Fin l} {v : ℕ} :
    v ∈ prev m i ↔ ∃ j : Fin l, j.val+1 = i.val ∧ v ∈ m.U j := by simp [prev]

private def nearV (m : Marks l) (i : Fin l) : Block := m.U i ∪ prev m i

private lemma near_sub_Z (m : Marks l) (i : Fin l) : nearV m i ⊆ m.Z i := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact mem_Z.mpr ⟨i, le_rfl, h⟩
  · obtain ⟨j, hji, h⟩ := mem_prev.mp h
    exact mem_Z.mpr ⟨j, (by change j.val ≤ i.val; omega), h⟩

private lemma sum_orders {U : Fin l → Block} {A : Block} (h : Set.univ.PairwiseDisjoint U)
    (hsub : ∀ i, U i ⊆ A) : ∑ i, (U i).card ≤ A.card := by
  rw [← card_biUnion (s := univ) (by simpa only [coe_univ] using h)]
  exact card_le_card (biUnion_subset.mpr fun i _ => hsub i)

/-- Two separate disjoint families suffice: all current blocks, and all
predecessors. In particular the first block is not charged a fictitious predecessor. -/
private lemma near_orders {m : Marks l} {A : Block} (hd : Set.univ.PairwiseDisjoint m.U)
    (hU : ∀ i, m.U i ⊆ A) : ∑ i, (nearV m i).card ≤ 2*A.card := by
  have hprev : Set.univ.PairwiseDisjoint (prev m) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨u, hui, hvu⟩ := mem_prev.mp hi
    obtain ⟨w, hwj, hvw⟩ := mem_prev.mp hj
    have huw : u ≠ w := by rintro rfl; exact hij (Fin.ext (hui.symm.trans hwj))
    exact disjoint_left.mp (hd (Set.mem_univ _) (Set.mem_univ _) huw) hvu hvw
  have hpA (i : Fin l) : prev m i ⊆ A := by
    intro v hv; obtain ⟨j, _, hvj⟩ := mem_prev.mp hv; exact hU j hvj
  calc
    _ ≤ ∑ i, ((m.U i).card + (prev m i).card) := sum_le_sum fun i _ => card_union_le ..
    _ = (∑ i, (m.U i).card) + ∑ i, (prev m i).card := sum_add_distrib
    _ ≤ A.card + A.card := Nat.add_le_add (sum_orders hd hU) (sum_orders hprev hpA)
    _ = _ := (two_mul _).symm

/-- Read the family two positions later, padding by the empty set at the end. -/
private def later {α : Type*} (f : Fin l → Finset α) (i : Fin l) : Finset α :=
  if h : i.val+2 < l then f ⟨i.val+2, h⟩ else ∅

private lemma mem_later {α : Type*} {f : Fin l → Finset α} {i : Fin l} {x : α} :
    x ∈ later f i ↔ ∃ j : Fin l, i.val+2 = j.val ∧ x ∈ f j := by
  constructor
  · intro h; unfold later at h; split at h
    next hl => exact ⟨⟨_,hl⟩, rfl, h⟩
    next => exact False.elim (notMem_empty _ h)
  · rintro ⟨j, hij, hx⟩
    have hl : i.val+2 < l := hij.trans_lt j.isLt
    rw [later, dif_pos hl, (Fin.ext hij : (⟨i.val+2,hl⟩ : Fin l) = j)]
    exact hx

private lemma later_dis {α : Type*} {f : Fin l → Finset α} (hd : Set.univ.PairwiseDisjoint f) :
    Set.univ.PairwiseDisjoint (later f) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨u, hiu, hxu⟩ := mem_later.mp hi
  obtain ⟨v, hjv, hxv⟩ := mem_later.mp hj
  have huv : u ≠ v := by rintro rfl; exact hij (Fin.ext (Nat.add_right_cancel (hiu.trans hjv.symm)))
  exact disjoint_left.mp (hd (Set.mem_univ _) (Set.mem_univ _) huv) hxu hxv

private lemma two_power (s : Scales l b) {i j : Fin l} (h : i.val+2 = j.val) :
    (s.p j)^1000000 = s.p i := by
  let k : Fin l := ⟨i.val+1, by have := j.isLt; omega⟩
  exact ((s.next i k rfl).trans (next_power s (i := k) (j := j) h)).symm

/-- Every non-near edge has a well-defined effective index. In particular
there are no such edges at either of the first two arrivals. -/
private lemma far_geometry {s : Scales l b} {m : Marks l} {E : ES} {A : Block} {H : Fin l → ES}
    (raw : RawOK s m E A H) {j : Fin l} {e : Sym2 ℕ} (he : e ∈ H j \ inside (H j) (nearV m j)) :
    ∃ i : Fin l, i.val+2 = j.val ∧ ∃ v ∈ m.Z i, ∃ u ∈ m.U j, e = s(v,u) := by
  obtain ⟨heH, hn⟩ := mem_sdiff.mp he
  obtain ⟨u, hu, v, hv, rfl⟩ := raw.ends j e heH
  have hvN : v ∉ nearV m j := fun h => hn (mem_inside_pair.mpr ⟨heH, mem_union_left _ hu, h⟩)
  obtain ⟨k, hkj, hvk⟩ := mem_Z.mp hv
  have hn0 : k.val ≠ j.val := fun h => hvN (mem_union_left _ ((Fin.ext h : k = j) ▸ hvk))
  have hn1 : k.val+1 ≠ j.val := fun h => hvN (mem_union_right _ (mem_prev.mpr ⟨k,h,hvk⟩))
  change k.val ≤ j.val at hkj
  let i : Fin l := ⟨j.val-2, (Nat.sub_le ..).trans_lt j.isLt⟩
  refine ⟨i, (by dsimp [i]; omega), v, mem_Z.mpr ⟨k, ?_, hvk⟩, u, hu, Sym2.eq_swap⟩
  change k.val ≤ j.val-2; omega

/-- Thin only the near parts, leave the far parts unchanged, and reindex the
latter. Reindexing preserves the *union* of residuals, not just its cardinality. -/
private theorem jobs {s : Scales l b} {m : Marks l} {E : ES} {A : Block} {H : Fin l → ES}
    {C : ℕ} (hb : 64 ≤ b) (thin : ThinAt C) (hs : Simple E) (hm : MarkOK s m E A)
    (raw : RawOK s m E A H) : ∃ a, ParkOK s m a E A C (2+b^1000+2*C) := by
  classical
  let N (j : Fin l) := inside (H j) (nearV m j)
  let F (j : Fin l) := H j \ N j
  have hN (j : Fin l) : N j ⊆ H j := inside_sub ..
  have hH (j : Fin l) : H j ⊆ E := fun e he =>
    (mem_sdiff.mp (raw.strip.1 (mem_biUnion.mpr ⟨j, mem_univ _, he⟩))).1
  have hZA (j : Fin l) : m.Z j ⊆ A := biUnion_subset.mpr fun k _ => hm.subU k
  choose R hthin hsize using fun j : Fin l => thin (N j) (nearV m j) A.card (s.p j)
    (hs.mono ((hN j).trans (hH j))) (verts_inside ..) (card_le_card ((near_sub_Z m j).trans (hZA j)))
    ((by omega : 2 ≤ b).trans (s.low j)) ((card_le_card (hN j)).trans (raw.size j))
  let a : Park l := {layer := fun (i, far) => if far then later F i else R i, mouth := later m.U}
  have hAll : a.all = univ.biUnion (fun j => F j ∪ R j) := by
    ext e; constructor
    · intro he; obtain ⟨⟨i, far⟩, _, he⟩ := mem_biUnion.mp he
      cases far with
      | false => exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ he⟩
      | true =>
        change e ∈ later F i at he
        obtain ⟨j, _, hej⟩ := mem_later.mp he
        exact mem_biUnion.mpr ⟨j, mem_univ _, mem_union_left _ hej⟩
    · intro he; obtain ⟨j, _, hej⟩ := mem_biUnion.mp he
      rcases mem_union.mp hej with hf | hr
      · obtain ⟨i, hij, _⟩ := far_geometry raw hf
        exact mem_biUnion.mpr ⟨(i,true), mem_univ _, mem_later.mpr ⟨j, hij, hf⟩⟩
      · exact mem_biUnion.mpr ⟨(j,false), mem_univ _, hr⟩
  have hRH (i : Fin l) : R i ⊆ H i := (hthin i).1.trans (hN i)
  have near_far (i j : Fin l) : Disjoint (R i) (later F j) := by
    apply disjoint_left.mpr; intro e he he'
    obtain ⟨u, _, heu⟩ := mem_later.mp he'
    obtain ⟨hu, hn⟩ := mem_sdiff.mp heu
    by_cases h : i = u
    · subst u; exact hn ((hthin i).1 he)
    · exact disjoint_left.mp (raw.dis (Set.mem_univ _) (Set.mem_univ _) h) (hRH i he) hu
  refine ⟨a, ?_, ?_, hsize, ?_, ?_, ?_, ?_, later_dis hm.disU, ?_⟩
  · have strips (j : Fin l) : Strip (H j) (F j ∪ R j) (C*(nearV m j).card) := by
      have h := strip_frame (hthin j) (show Disjoint (F j) (N j) from sdiff_disjoint)
      rwa [show F j ∪ N j = H j from sdiff_union_of_subset (hN j)] at h
    have allstrips := strip_union_family (J := univ) (by simpa only [coe_univ] using raw.dis)
      (fun i _ => strips i)
    have bill : ∑ i, C*(nearV m i).card ≤ (2*C)*A.card := calc
      _ = C*(∑ i, (nearV m i).card) := (Finset.mul_sum ..).symm
      _ ≤ C*(2*A.card) := Nat.mul_le_mul_left C (near_orders hm.disU hm.subU)
      _ = _ := by ac_rfl
    rw [hAll]
    exact strip_le (raw.strip.trans allstrips) ((Nat.add_le_add_left bill _).trans_eq (Nat.add_mul ..).symm)
  · have hNd := raw.dis.mono hRH
    have hFd := later_dis (f := F) (raw.dis.mono (fun _ => sdiff_subset))
    rintro ⟨i, ti⟩ _ ⟨j, tj⟩ _ hne
    cases ti <;> cases tj
    · exact hNd (Set.mem_univ _) (Set.mem_univ _) (fun h => hne (by rw [h]))
    · exact near_far i j
    · exact (near_far j i).symm
    · exact hFd (Set.mem_univ _) (Set.mem_univ _) (fun h => hne (by rw [h]))
  · intro i
    change (later F i).card ≤ _
    unfold later; split
    next hl =>
      let j : Fin l := ⟨i.val+2, hl⟩
      calc
        _ ≤ (H j).card := card_le_card sdiff_subset
        _ ≤ A.card*(s.p j)^1000000 := raw.size j
        _ = _ := by rw [two_power s (i := i) (j := j) rfl]
    next => simp
  · intro i
    exact (verts_mono (hthin i).1).trans ((verts_inside ..).trans (near_sub_Z m i))
  · intro i e he
    change e ∈ later F i at he
    obtain ⟨j, hij, hej⟩ := mem_later.mp he
    obtain ⟨k, hkj, v, hv, u, hu, heq⟩ := far_geometry raw hej
    have hki : k = i := Fin.ext (Nat.add_right_cancel (hkj.trans hij.symm))
    exact ⟨v, hki ▸ hv, u, mem_later.mpr ⟨j, hij, hu⟩, heq⟩
  · intro i x hx
    obtain ⟨j, _, hxj⟩ := mem_later.mp hx
    exact hm.subU j hxj
  · intro i; apply disjoint_left.mpr; intro x hx hx'
    obtain ⟨k, hki, hxk⟩ := mem_Z.mp hx
    obtain ⟨j, hij, hxj⟩ := mem_later.mp hx'
    have hne : k ≠ j := by rintro rfl; change k.val ≤ i.val at hki; omega
    exact disjoint_left.mp (hm.disU (Set.mem_univ _) (Set.mem_univ _) hne) hxk hxj

end EG184.Parking

namespace EG184

/-- Exact integer-scale parking, conditional only on the three stated inputs. -/
theorem makePark_of_inputs : ScaleSep → RichSparse → CheapCycles → MakePark := by
  intro sep sparse cheap b C hb thin
  refine ⟨2+b^1000+2*C, ?_⟩
  intro l s m E A hl hinit hs hA hm
  obtain ⟨H, raw⟩ := Parking.raw_of_inputs sep sparse cheap s m E A hb hl hinit hs hA hm
  exact Parking.jobs hb thin hs hm raw

end EG184
