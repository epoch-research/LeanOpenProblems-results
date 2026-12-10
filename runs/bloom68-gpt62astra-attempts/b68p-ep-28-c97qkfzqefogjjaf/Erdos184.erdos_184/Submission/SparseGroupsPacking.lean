import Submission.SparseGroupsOrient

/-! # Packing the oriented chunks

Retain just the nonempty outputs. The payload and the terminals are
subpermutations, while the deficit of the payload length is at most the
number of input chunks. Since the input is an edge partition, this last
inequality counts actual missing edges.
-/

namespace EG.Route.SparseGroups

variable {V : Type*} {P : Finset (Finset V)}

private structure Schedule (P : Finset (Finset V)) (cs bs : Jobs V) : Prop where
  count : bs.length ≤ cs.length
  source : ∀ b ∈ bs, b ≠ [] ∧ ∃ c ∈ cs, Oriented P c b
  edges : (payload bs).Subperm (payload cs)
  ends : (terminals bs).Subperm (terminals cs)
  loss : (payload cs).length ≤ (payload bs).length + cs.length

private theorem schedule (cs : Jobs V) (h : ∀ c ∈ cs, Pattern P c) :
    ∃ bs : Jobs V, Schedule P cs bs := by
  induction cs with
  | nil => exact ⟨[], le_rfl, by simp, .refl _, .refl _, by simp [payload]⟩
  | cons c cs ih =>
    obtain ⟨b, hb⟩ := orient_chunk (h c (.head _))
    obtain ⟨bs, hs⟩ := ih (fun t ht => h t (.tail _ ht))
    have src (t) (ht : t ∈ bs) : t ≠ [] ∧ ∃ r ∈ c :: cs, Oriented P r t := by
      obtain ⟨hne, r, hr, ho⟩ := hs.source t ht
      exact ⟨hne, r, .tail _ hr, ho⟩
    have he := hb.edges.append hs.edges
    have ht := hb.ends.append hs.ends
    have hl : (payload (c :: cs)).length ≤ (payload (b :: bs)).length + (c :: cs).length := by
      change ((c.flatMap Rod.edgeList) ++ payload cs).length ≤
        ((b.flatMap Rod.edgeList) ++ payload bs).length + (c :: cs).length
      simp only [List.length_append, List.length_cons]
      have := hb.loss
      have := hs.loss
      omega
    by_cases hnil : b = []
    · subst b
      exact ⟨bs, hs.count.trans (Nat.le_succ _), src, he, ht, hl⟩
    · refine ⟨b :: bs, Nat.succ_le_succ hs.count, ?_, he, ht, hl⟩
      intro t hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ⟨hnil, c, .head _, hb⟩
      · exact src t hm

private theorem nodup_of_subperm {α : Type*} {l r : List α} (h : l.Subperm r) (hn : r.Nodup) : l.Nodup := by
  obtain ⟨_, hp, hs⟩ := h
  exact hp.nodup (hs.nodup hn)

private theorem payload_flatten (bs : Jobs V) : payload bs = bs.flatten.flatMap Rod.edgeList := by
  simp only [payload, List.flatten_eq_flatMap, List.flatMap_assoc, id_eq]

variable [DecidableEq V] {W : Finset V} {F : ES V} {ps : List (Rod V)} {d g : ℕ}

/-- Packing with integral accounting, independent of the choices of scales. -/
theorem pack_chunks (h : ShortRods W F P ps d) {cs : Jobs V} (part : cs.flatten.Perm ps)
    (rows : ∀ b ∈ cs, (b.flatMap Rod.word).Nodup ∧ Pattern P b ∧ b.length ≤ g) :
    ∃ F' ⊆ F, ∃ bs : Jobs V, Packing W F' (Same P) bs ∧ bs.length ≤ cs.length ∧
      bs.flatten.length ≤ F.card ∧ (∀ b ∈ bs, b.length ≤ g) ∧
      (∀ v, (terminals bs).count v ≤ d) ∧ (F \ F').card ≤ cs.length := by
  obtain ⟨bs, sched⟩ := schedule cs (fun c hc => (rows c hc).2.1)
  have old : (payload cs).Perm F.toList := by
    rw [payload_flatten]
    exact (List.Perm.flatMap_right _ part).trans h.partition
  have ends : (terminals cs).Perm (ps.flatMap Rod.ends) := by
    simpa only [terminals, List.flatten_eq_flatMap, List.flatMap_assoc, id_eq] using
      List.Perm.flatMap_right Rod.ends part
  have he := sched.edges.trans old.subperm
  have hn := nodup_of_subperm he F.nodup_toList
  let F' := (payload bs).toFinset
  have sub : F' ⊆ F := fun _ hm => Finset.mem_toList.mp (he.subset (List.mem_toFinset.mp hm))
  refine ⟨F', sub, bs, ⟨fun b hb => (sched.source b hb).1, ?_, ?_, ?_, (List.toFinset_toList hn).symm⟩,
    sched.count, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨_, c, hc, ho⟩ := sched.source b hb
    exact nodup_of_subperm ho.vertices (rows c hc).1
  · intro b hb p hp v hv
    obtain ⟨_, c, hc, ho⟩ := sched.source b hb
    obtain ⟨q, hq, hvq⟩ := List.mem_flatMap.mp (ho.vertices.subset (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
    exact h.supported q (part.subset (List.mem_flatten.mpr ⟨c, hc, hq⟩)) v hvq
  · intro b hb
    obtain ⟨_, c, _, ho⟩ := sched.source b hb
    exact ho.aligned
  · calc
      bs.flatten.length ≤ (bs.flatten.flatMap Rod.edgeList).length := rods_length _
      _ = (payload bs).length := by rw [payload_flatten]
      _ ≤ F.toList.length := he.length_le
      _ = F.card := F.length_toList
  · intro b hb
    obtain ⟨_, c, hc, ho⟩ := sched.source b hb
    exact ho.length_le.trans (rows c hc).2.2
  · intro v
    exact ((sched.ends.trans ends.subperm).count_le v).trans (h.load v)
  · rw [Finset.card_sdiff_of_subset sub, show F'.card = (payload bs).length from List.toFinset_card_of_nodup hn]
    have hl := sched.loss
    rw [old.length_eq, Finset.length_toList] at hl
    omega

end EG.Route.SparseGroups
