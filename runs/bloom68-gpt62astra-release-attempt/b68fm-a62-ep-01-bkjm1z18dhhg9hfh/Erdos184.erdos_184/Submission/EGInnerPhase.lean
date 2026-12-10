import Submission.EGInnerBatch

/-!
# One greedy phase, with an inherited endpoint load

The edge account is an exact multiset equality. The initial batches affect
eligibility but are not charged to this phase. A vertex used by a new batch
has strictly positive room, and disjointness means it is charged at most once.
-/

namespace EG.Inner

open Finset

def available (U : Finset ℕ) (bs : Batches) (D : ℕ) : Finset ℕ :=
  U.filter (fun x => (jobEnds bs).count x < D)

theorem edges_append (bs cs : Batches) : jobEdges (bs ++ cs) = jobEdges bs + jobEdges cs := by
  simp [jobEdges]

theorem ends_append (bs cs : Batches) : jobEnds (bs ++ cs) = jobEnds bs ++ jobEnds cs := by
  simp [jobEnds]

private theorem extend_cap {U : Finset ℕ} {F : Edges} {base : Batches} {ls : List Leg} {D d : ℕ}
    (h : Packed (available U base D) F d ls) (cap : ∀ x, (jobEnds base).count x ≤ D) :
    ∀ x, (jobEnds (ls :: base)).count x ≤ D := by
  intro x
  have hcnt : (jobEnds (ls :: base)).count x = (ls.flatMap Leg.ends).count x + (jobEnds base).count x := by
    simp [jobEnds]
  rw [hcnt]
  have hs := batch_ends_sublist ls
  by_cases hx : x ∈ ls.flatMap Leg.ends
  · have hf := (mem_filter.mp (h.inside (hs.subset hx))).2
    have h1 := List.nodup_iff_count_le_one.mp (h.words.sublist hs) x
    omega
  · simpa [List.count_eq_zero_of_not_mem hx] using cap x

structure Phase (U : Finset ℕ) (F : Edges) (base : Batches) (d k D : ℕ)
    (bs : Batches) (R : Edges) (B : Finset ℕ) : Prop where
  uniform : ∀ ls ∈ bs, Packed U F d ls ∧ ls.length = k
  split : R.val + jobEdges bs = F.val
  paid : bs.length * (k*d) ≤ F.card
  cap : ∀ x, (jobEnds (bs ++ base)).count x ≤ D
  block_sub : B ⊆ U
  block_size : B.card ≤ k * (d+1)
  stop : ¬∃ l, PathIn (available U (bs ++ base) D \ B) R d l

/-- Repeat while a full batch fits. Strict descent is by inclusion of the
edge sets, since the stock taken by each full batch has positive size. -/
theorem run_phase (U : Finset ℕ) (F : Edges) (base : Batches) (d k D : ℕ)
    (hd : 0 < d) (hk : 0 < k) (hbase : ∀ x, (jobEnds base).count x ≤ D) :
    ∃ bs R B, Phase U F base d k D bs R B := by
  classical
  induction F using Finset.strongInduction generalizing base with
  | _ F ih =>
    rcases pack_or_block (available U base D) F d k with ⟨ls, hp, hlen⟩ | ⟨B, hb, hsize, hstop⟩
    · obtain ⟨C, hC, hval, hc⟩ := hp.stock
      have hn : C.Nonempty := card_pos.mp (by rw [hc, hlen]; positivity)
      obtain ⟨bs, R, B, res⟩ := ih (F \ C) (sdiff_ssubset hC hn) (ls :: base) (extend_cap hp hbase)
      refine ⟨bs ++ [ls], R, B, ⟨?_, ?_, ?_, ?_, res.block_sub, res.block_size, ?_⟩⟩
      · intro m hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨hp', hn'⟩ := res.uniform m hm
          exact ⟨hp'.mono le_rfl sdiff_subset, hn'⟩
        · obtain rfl := List.mem_singleton.mp hm
          exact ⟨hp.mono (filter_subset ..) le_rfl, hlen⟩
      · calc
          R.val + jobEdges (bs ++ [ls]) = (R.val + jobEdges bs) + C.val := by simp [jobEdges, hval, add_assoc]
          _ = F.val := by rw [res.split, sdiff_val, Multiset.sub_add_cancel (val_le_iff.mpr hC)]
      · calc
          _ = bs.length * (k*d) + C.card := by simp [hc, hlen, Nat.succ_mul]
          _ ≤ (F \ C).card + C.card := Nat.add_le_add_right res.paid _
          _ = F.card := card_sdiff_add_card_eq_card hC
      · simpa only [List.append_assoc, List.singleton_append] using res.cap
      · simpa only [List.append_assoc, List.singleton_append] using res.stop
    · exact ⟨[], F, B, ⟨by simp, by simp [jobEdges], by simp, by simpa using hbase,
        hb.trans (filter_subset ..), hsize, by simpa using hstop⟩⟩

theorem Phase.used_le {U : Finset ℕ} {F R : Edges} {base bs : Batches} {d k D : ℕ} {B : Finset ℕ}
    (h : Phase U F base d k D bs R B) : jobEdges bs ≤ F.val :=
  h.split ▸ le_add_self

theorem Phase.rest_sub {U : Finset ℕ} {F R : Edges} {base bs : Batches} {d k D : ℕ} {B : Finset ℕ}
    (h : Phase U F base d k D bs R B) : R ⊆ F :=
  val_le_iff.mp (h.split ▸ le_self_add)

theorem Phase.rest_mem {U : Finset ℕ} {F R : Edges} {base bs : Batches} {d k D : ℕ} {B : Finset ℕ}
    (h : Phase U F base d k D bs R B) {e : Edge} (he : e ∈ F) (hu : e ∉ jobEdges bs) : e ∈ R :=
  (Multiset.mem_add.mp (show e ∈ R.val + jobEdges bs by rwa [h.split])).resolve_right hu

end EG.Inner
