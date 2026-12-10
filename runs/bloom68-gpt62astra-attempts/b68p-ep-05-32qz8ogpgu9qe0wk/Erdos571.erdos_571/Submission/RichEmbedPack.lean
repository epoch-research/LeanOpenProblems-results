import Submission.PathBase

/-! Greedy packing of lists. Each round forbids the base vertices and every previous list. -/
namespace Ex571.RichEmbed
open Finset

variable {V I : Type}

/-- New vertices introduced by a single choice. -/
structure Piece (F : Finset V) (d : ℕ) (q : List V) : Prop where
  len : q.length = d
  nodup : q.Nodup
  avoid : ∀ v ∈ q, v ∉ F

structure Packing (E : Finset I) (F : Finset V) (d : ℕ) (f : I → List V) : Prop where
  piece : ∀ i ∈ E, Piece F d (f i)
  disj : ∀ i ∈ E, ∀ b ∈ E, i ≠ b → (f i).Disjoint (f b)

noncomputable def used (F : Finset V) (E : Finset I) (f : I → List V) : Finset V := by
  classical exact F ∪ E.biUnion fun i => (f i).toFinset

variable {F : Finset V} {E : Finset I} {f g : I → List V} {d n : ℕ}

private theorem base_sub_used : F ⊆ used F E f := by
  classical exact subset_union_left

private theorem mem_used {i : I} (hi : i ∈ E) {v : V} (hv : v ∈ f i) : v ∈ used F E f := by
  classical exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hv⟩)

theorem Packing.card_used (H : Packing E F d f) : (used F E f).card ≤ F.card + E.card*d := by
  classical
  exact (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _
    fun i hi => (List.toFinset_card_le (f i)).trans (H.piece i hi).len.le) _)

/-- A private list can be chosen for every index if there is a choice at every index
against an arbitrary forbidden set of the indicated size. -/
theorem pack (E : Finset I) (F : Finset V) (d : ℕ) (P : I → List V → Prop)
    (pick : ∀ i ∈ E, ∀ U : Finset V, U.card ≤ F.card + E.card*d → ∃ q, Piece U d q ∧ P i q) :
    ∃ f : I → List V, Packing E F d f ∧ ∀ i ∈ E, P i (f i) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => [], ⟨by simp, by simp⟩, by simp⟩
  | @insert a T ha ih =>
    have hsub := subset_insert a T
    have hroom := Nat.add_le_add_left (Nat.mul_le_mul_right d (card_le_card hsub)) F.card
    obtain ⟨f, H, hf⟩ := ih fun b hb U hc => pick b (hsub hb) U (hc.trans hroom)
    obtain ⟨q, hq, hP⟩ := pick a (mem_insert_self ..) (used F T f) (H.card_used.trans hroom)
    let g := Function.update f a q
    have ga : g a = q := Function.update_self ..
    have gb {b : I} (hb : b ∈ T) : g b = f b :=
      Function.update_of_ne (ne_of_mem_of_not_mem hb ha) ..
    have sep {b : I} (hb : b ∈ T) : q.Disjoint (f b) :=
      fun _ hx hy => hq.avoid _ hx (mem_used hb hy)
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · rw [ga]
        exact ⟨hq.len, hq.nodup, fun v hv hF => hq.avoid v hv (base_sub_used hF)⟩
      · rw [gb hb]; exact H.piece b hb
    · intro b hb c hc hbc
      rcases mem_insert.mp hb with rfl | hbT
      · have hc' := (mem_insert.mp hc).resolve_left hbc.symm
        rw [ga, gb hc']; exact sep hc'
      · rcases mem_insert.mp hc with rfl | hcT
        · rw [gb hbT, ga]; exact (sep hbT).symm
        · rw [gb hbT, gb hcT]; exact H.disj b hbT c hcT hbc
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · rwa [ga]
      · rw [gb hb]; exact hf b hb

/-- If the second packing avoids the entire first one, corresponding lists can be joined. -/
theorem Packing.append (H : Packing E F d f) (K : Packing E (used F E f) n g) :
    Packing E F (d+n) (fun i => f i ++ g i) := by
  have sep {i b : I} (hi : i ∈ E) (hb : b ∈ E) : (f i).Disjoint (g b) :=
    fun _ hx hy => (K.piece b hb).avoid _ hy (mem_used hi hx)
  constructor
  · intro i hi
    have p := H.piece i hi
    have q := K.piece i hi
    refine ⟨by simp [p.len, q.len], p.nodup.append q.nodup (sep hi hi), ?_⟩
    intro v hv hF
    rcases List.mem_append.mp hv with hv | hv
    · exact p.avoid v hv hF
    · exact q.avoid v hv (base_sub_used hF)
  · intro i hi b hb hib v hv hw
    rcases List.mem_append.mp hv with hv | hv <;> rcases List.mem_append.mp hw with hw | hw
    · exact H.disj i hi b hb hib hv hw
    · exact sep hi hb hv hw
    · exact sep hb hi hw hv
    · exact K.disj i hi b hb hib hv hw

end Ex571.RichEmbed
