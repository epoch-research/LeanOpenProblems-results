import Submission.IncBoundPacking
import Submission.IncBoundSheets
import Submission.IncBoundShadow

/-! Build the physical supply pool from the actual row incidences and verify that
all but at most one edge per row belong to it. -/
namespace EG.IncTools
open Finset
variable {V : Type*} [DecidableEq V]

/-- Original edges specified by neighbourhood lists on a row set. -/
def rowGraph (S : Finset V) (N : V → Finset V) : Ed V :=
  S.biUnion (fun w => (N w).image (fun y => s(w,y)))

theorem rowGraph_card (S : Finset V) (N : V → Finset V) (K : ℕ) (hd : ∀ w ∈ S, (N w).card ≤ K) :
    (rowGraph S N).card ≤ S.card*K := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun w hw => card_image_le.trans (hd w hw))).trans_eq (by simp)

private theorem split_occ {W A : Type*} [DecidableEq A] (U : Finset W) (L M : W → Finset A) (i : A)
    (hd : ∀ w ∈ U, Disjoint (L w) (M w)) : occ U (fun w => L w ∪ M w) i = occ U L i + occ U M i := by
  classical
  simp only [occ,mem_union,filter_or]; apply card_union_of_disjoint
  rw [Finset.disjoint_left]; intro w ha hb
  exact Finset.disjoint_left.mp (hd w (mem_filter.mp ha).1) (mem_filter.mp ha).2 (mem_filter.mp hb).2

/-- Pay the entire row graph in terms of the number of ordered target-pair types.
No bound on degree at a target and no cap on multiplicity of a type. -/
theorem pay_rows (S R : Finset V) (N : V → Finset V) (K : ℕ) (hK : 2 ≤ K) (hsep : Disjoint S R)
    (hR : ∀ w ∈ S, N w ⊆ R) (hdeg : ∀ w ∈ S, (N w).card ≤ K) :
    Pay (rowGraph S N) (6*(S.card+K^3*(shadow S N).card)) := by
  classical
  choose bs tail hlist htail using fun w => pair_list (N w).toList
  let L := fun w => (bs w).toFinset
  let M := fun w => (shifted w (bs w)).toFinset
  let D := fun w => L w ∪ M w
  let Q := shadow S N
  have hn (w : V) : (ends (bs w)).Nodup := (List.nodup_append.mp (hlist w ▸ (N w).nodup_toList)).1
  have htN (w y : V) (hy : y ∈ ends (bs w)) : y ∈ N w :=
    Finset.mem_toList.mp (hlist w ▸ List.mem_append_left (tail w) hy)
  have hlen (w : V) : (D w).card ≤ (N w).card := by
    rw [show (D w).card = (ends (bs w)).length from card_keys w (bs w) (hn w)]
    have h := congrArg List.length (hlist w)
    simp only [List.length_append,length_toList] at h; omega
  have hDtip {w : V} {i : V × V} (hi : i ∈ D w) {y : V} (hy : y ∈ tips i) : y ∈ N w := by
    apply htN
    rcases mem_union.mp hi with hi | hi
    · exact mem_ends.mpr ⟨i,hi,hy⟩
    · exact (ends_shifted w (bs w)).mem_iff.mp (mem_ends.mpr ⟨i,hi,hy⟩)
  have hDQ (w : V) (hw : w ∈ S) : D w ⊆ Q := by
    rintro ⟨a,b⟩ hi
    exact mem_shadow.mpr ⟨w,hw,hDtip hi (by simp [tips]),hDtip hi (by simp [tips])⟩
  obtain ⟨U,hU,hbalance⟩ := choose_templates S Q L K (by omega)
    (fun w hw => (card_le_card (show L w ⊆ D w from subset_union_left)).trans ((hlen w).trans (hdeg w hw)))
  let P := fun i => ((S \ U).filter (fun w => i ∈ L w)) ∪ (U.filter (fun w => i ∈ M w))
  let Z := fun w => if w ∈ U then shifted w (bs w) else bs w
  have hZ (w : V) : (ends (Z w)).Perm (ends (bs w)) := by dsimp [Z]; split; exact ends_shifted ..; rfl
  have hZsub (w : V) : (Z w).toFinset ⊆ D w := by dsimp [Z]; split; exact subset_union_right; exact subset_union_left
  have hmem (w : V) (i : V × V) : w ∈ P i ↔ w ∈ S ∧ i ∈ (Z w).toFinset := by
    by_cases hw : w ∈ U
    · simp [P,L,M,Z,hw,hU hw]
    · simp [P,L,M,Z,hw]
  have hPT {w : V} {i : V × V} (hw : w ∈ P i) {y : V} (hy : y ∈ tips i) : y ∈ R :=
    hR w ((hmem w i).mp hw).1 (hDtip (hZsub _ ((hmem w i).mp hw).2) hy)
  have hbal' : K*errorSum Q P U D ≤ S.card+K^3*Q.card := by
    convert hbalance using 2
    apply sum_congr rfl; intro i hi
    have hpc : (P i).card = occ (S \ U) L i + occ U M i :=
      card_union_of_disjoint (sdiff_disjoint.mono (filter_subset ..) (filter_subset ..))
    have hdc := split_occ U L M i (fun w _ => key_disjoint w (bs w) (hn w))
    change occ U D i = _ at hdc
    rw [hpc,hdc]; push_cast; congr 1; ring
  let H := turnPool turnEdges Q P
  have hH : H ⊆ rowGraph S N := by
    intro e he; obtain ⟨i,hi,he⟩ := mem_biUnion.mp he; obtain ⟨w,hw,he⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨w,((hmem w i).mp hw).1,mem_image.mpr
      ⟨y,hDtip (hZsub _ ((hmem w i).mp hw).2) hy,rfl⟩⟩
  have hp : Pay H (U.card + 2*(K*(K*Q.card)+(K+1)*errorSum Q P U D)) := by
    apply pack_templates Q D turnEdges K U P (fun w hw => hDQ w (hU hw))
      (fun w hw => (hlen w).trans (hdeg w (hU hw))) (fun i _ v _ => turnEdges_card i v)
    · intro i hi v hv j hj u hu hdiff
      rw [Finset.disjoint_left]; intro e hei hej
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hei
      obtain ⟨z,hz,heq⟩ := mem_image.mp hej
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨heq,_⟩
      · have hij := turn_unique ((hZ u).nodup_iff.mpr (hn u)) ((hmem u i).mp hv).2 ((hmem u j).mp hu).2 hy hz
        exact hdiff.elim (fun h => h hij) (fun h => h rfl)
      · exact Finset.disjoint_left.mp hsep ((hmem u j).mp hu).1 (heq ▸ hPT hv hy)
    · intro w hw f hf hfi
      exact close_sheet w (bs w) S R hsep (hn w) (fun y hy => hR w (hU hw) (htN w y hy)) f
        (fun i hi => ((hmem _ i).mp (hf i hi)).1) hfi
  have hrest : rowGraph S N \ H ⊆ S.biUnion (fun w => (tail w).toFinset.image (fun y => s(w,y))) := by
    intro e he; obtain ⟨he,hnH⟩ := mem_sdiff.mp he
    obtain ⟨w,hw,he⟩ := mem_biUnion.mp he; obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    have ht : y ∈ ends (bs w) ++ tail w := hlist w ▸ Finset.mem_toList.mpr hy
    rcases List.mem_append.mp ht with ht | ht
    · exfalso; obtain ⟨i,hi,hy⟩ := mem_ends.mp ((hZ w).mem_iff.mpr ht)
      exact hnH (mem_biUnion.mpr ⟨i,hDQ w hw (hZsub w hi),mem_biUnion.mpr
        ⟨w,(hmem w i).mpr ⟨hw,hi⟩,mem_image.mpr ⟨y,hy,rfl⟩⟩⟩)
    · exact mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨y,List.mem_toFinset.mpr ht,rfl⟩⟩
  have hc : (rowGraph S N \ H).card ≤ S.card := by
    apply ((card_le_card hrest).trans card_biUnion_le).trans
    exact (sum_le_sum (fun w _ => card_image_le.trans ((List.toFinset_card_le (tail w)).trans (htail w)))).trans_eq (by simp)
  apply (Pay.union_sdiff hH hp (Pay.singles _)).mono
  have hq : K*(K*Q.card) ≤ K^3*Q.card := by
    have h1 : K^2 ≤ K^3 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (le_of_eq (by ring : K*(K*Q.card) = K^2*Q.card)).trans (Nat.mul_le_mul_right _ h1)
  have hd : (K+1)*errorSum Q P U D ≤ 2*(S.card+K^3*Q.card) := by
    have h := Nat.mul_le_mul_right (errorSum Q P U D) (by omega : K+1 ≤ 2*K)
    rw [Nat.mul_assoc] at h; exact h.trans (Nat.mul_le_mul_left _ hbal')
  change _ ≤ 6*(S.card+K^3*Q.card)
  have := card_le_card hU; omega

end EG.IncTools
