import Submission.EG.LongActive
import Submission.EG.LongAmortize
import Submission.EG.LongBatch

/-! Iterating the batch step with an endpoint cap. The family itself determines
which edges are spent, pinned, and active. In particular no recursive call
can activate a previously frozen edge. -/
namespace EG.Long

structure State (N L P : ℕ) (K : ℝ) (E : Edges ℕ) (X Z U : Finset ℕ) (col : ℕ → Fin 3)
    (B : Finset Batch) : Prop where
  good : Batches B U col
  sub : batchEdges B ⊆ E
  count : (batchEdges B).card = batchCalls B * L
  width : ∀ b ∈ B, b.paths.length * (L+1) ≤ N
  load : ∀ x, batchLoad B x ≤ P
  account : (B.card : ℝ) + 16*K*Real.log (((live E X Z P B).card : ℝ)+1) ≤
    16*K*Real.log ((E.card : ℝ)+1)

variable {N L k P : ℕ} {K : ℝ} {E : Edges ℕ} {X Z U : Finset ℕ} {col : ℕ → Fin 3}
variable {B : Finset Batch} {b : Batch}

private lemma initial (hK : 0 ≤ K) : State N L P K E X Z U col ∅ := by
  refine ⟨⟨by simp,by simp⟩,by simp [batchEdges],by simp [batchEdges,batchCalls],by simp,
    by simp [batchLoad],?_⟩
  simp only [Finset.card_empty,Nat.cast_zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 16*K by positivity)
  apply Real.log_le_log (by positivity); gcongr
  exact live_sub

private lemma advance (hK : 0 < K) (s : State N L P K E X Z U col B)
    (st : BatchStep (live E X Z P B) (X \ sat X P B) U col N L K b)
    (hpos : 0 < (live E X Z P B).card) :
    State N L P K E X Z U col (insert b B) ∧
      (live E X Z P (insert b B)).card < (live E X Z P B).card := by
  let V := live E X Z P B
  let W := live E X Z P (insert b B)
  have hg : (V.card : ℝ) ≤ 8*K*(b.edges.card : ℝ) := st.gain
  have hcard : 0 < b.edges.card := by
    by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, Nat.cast_zero, mul_zero, Nat.cast_nonpos] at hg
    exact (not_le.mpr hpos) hg.le
  have hdis : Disjoint b.edges (batchEdges B) := Finset.sdiff_disjoint.mono_left (st.sub.trans live_unspent)
  have hnew : b ∉ B := by
    intro hb; obtain ⟨e,he⟩ := Finset.card_pos.mp hcard
    exact Finset.disjoint_left.mp hdis he (Finset.mem_biUnion.mpr ⟨b,hb,he⟩)
  have hdel : W.card + b.edges.card ≤ V.card :=
    (Nat.add_le_add_right (Finset.card_le_card (live_insert b)) _).trans_eq
      (Finset.card_sdiff_add_card_eq_card st.sub)
  have hlt : W.card < V.card := by omega
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩, hlt⟩
  · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact st.valid
    · exact s.good.valid _ ha
  · rw [Finset.coe_insert]; exact s.good.dj.insert (fun j hj _ =>
      hdis.mono_right (Finset.subset_biUnion_of_mem Batch.edges hj))
  · rw [batchEdges_insert]; exact Finset.union_subset (st.sub.trans live_sub) s.sub
  · rw [batchEdges_insert, Finset.card_union_of_disjoint hdis, st.count,s.count]
    simp only [batchCalls, Finset.sum_insert hnew, Nat.add_mul]
  · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact st.width
    · exact s.width _ ha
  · intro x; rw [batchLoad, Finset.sum_insert hnew]
    change b.load x + batchLoad B x ≤ P
    by_cases hx : x ∈ X \ sat X P B
    · obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      have hw : batchLoad B x < P := lt_of_not_ge fun hw => hn (Finset.mem_filter.mpr ⟨hx,hw⟩)
      have := st.load_le x; omega
    · simpa [st.off x hx] using s.load x
  · have hp := pay_step (e := (V.card : ℝ)) (r := (W.card : ℝ)) (by exact_mod_cast hpos)
        (Nat.cast_nonneg _) hK hg (by exact_mod_cast hdel)
    rw [Finset.card_insert_of_notMem hnew, Nat.cast_add, Nat.cast_one]
    change _ + 16*K*Real.log ((W.card : ℝ)+1) ≤ _
    have h0 : (B.card : ℝ) + 16*K*Real.log ((V.card : ℝ)+1) ≤ _ := s.account
    linarith only [h0,hp]

private theorem run (hk : 0 < k) (hK : 0 < K) {i : Fin 3} (hcol : ∀ x ∈ X, col x ≠ i)
    (hX : X ⊆ U) (hUZ : Disjoint U Z) (hN : (X ∪ Z).card ≤ N)
    (hb : Between E X Z) (hd : MaxDeg E (X ∪ Z) (2*K)) {B : Finset Batch} (s : State N (2*k) P K E X Z U col B) :
    ∃ C, State N (2*k) P K E X Z U col C ∧ (live E X Z P C).card ≤ 2*(N*(2*k)) := by
  by_cases hsmall : (live E X Z P B).card ≤ 2*(N*(2*k))
  · exact ⟨B,s,hsmall⟩
  · have hside : X \ sat X P B ⊆ X := Finset.sdiff_subset
    have hsideZ := Finset.union_subset_union_left (t := Z) hside
    obtain ⟨b,st⟩ := exists_batch hk hK.le (fun x hx => hcol x (hside hx)) (hside.trans hX) hUZ
      ((Finset.card_le_card hsideZ).trans hN) (live_between hb (hUZ.mono_left hX))
      (degree_mono hd live_sub hsideZ) (lt_of_not_ge hsmall)
    obtain ⟨s',hlt⟩ := advance hK s st (by omega)
    exact run hk hK hcol hX hUZ hN hb hd s'
termination_by (live E X Z P B).card

theorem exists_state (P : ℕ) (hk : 0 < k) (hK : 0 < K) {i : Fin 3} (hcol : ∀ x ∈ X, col x ≠ i)
    (hX : X ⊆ U) (hUZ : Disjoint U Z) (hN : (X ∪ Z).card ≤ N)
    (hb : Between E X Z) (hd : MaxDeg E (X ∪ Z) (2*K)) :
    ∃ B, State N (2*k) P K E X Z U col B ∧ (live E X Z P B).card ≤ 2*(N*(2*k)) :=
  run hk hK hcol hX hUZ hN hb hd (initial hK.le)

end EG.Long
