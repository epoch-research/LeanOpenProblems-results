import Submission.Interfaces
import Submission.PPCycles

/-! Extract the nontrivial paths from a balanced family. -/
namespace EG184
namespace PP

variable {V : Finset ℕ}

/-- Forget multiplicities and discard paths having no edges. -/
def pathSet (M : Family V) : Finset (List ℕ) :=
  (M.map Piece.word).toFinset.filter (fun l => 2 ≤ l.length)

theorem mem_pathSet {M : Family V} {l : List ℕ} : l ∈ pathSet M ↔
    (∃ p ∈ M, p.word = l) ∧ 2 ≤ l.length := by
  simp [pathSet, Multiset.mem_map]

private theorem two_le_of_mem_links {e : Sym2 ℕ} {l : List ℕ} (h : e ∈ links l) :
    2 ≤ l.length := by
  cases l with
  | nil => simp at h
  | cons a l => cases l with
    | nil => simp at h
    | cons => simp

theorem covered (M : Family V) : (pathSet M).biUnion pe = (used M).toFinset := by
  ext e
  constructor
  · intro he
    obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := (mem_pathSet.mp hl).1
    exact Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr
      ⟨p, hp, Multiset.mem_toFinset.mp (links_toFinset p.word ▸ he)⟩)
  · intro he
    obtain ⟨p, hp, he⟩ := Multiset.mem_bind.mp (Multiset.mem_toFinset.mp he)
    exact Finset.mem_biUnion.mpr ⟨p.word,
      mem_pathSet.mpr ⟨⟨p, hp, rfl⟩, two_le_of_mem_links he⟩, Multiset.mem_toFinset.mpr he⟩

theorem paths_disjoint {M : Family V} (hn : (used M).Nodup) :
    (pathSet M : Set (List ℕ)).PairwiseDisjoint pe := by
  intro a ha b hb hne
  obtain ⟨p, hp, rfl⟩ := (mem_pathSet.mp ha).1
  obtain ⟨q, hq, rfl⟩ := (mem_pathSet.mp hb).1
  apply Multiset.disjoint_toFinset.mpr
  exact (Multiset.nodup_bind.mp hn).2.forall hp hq (fun h => hne (congrArg Piece.word h))

theorem pathSet_card (M : Family V) : (pathSet M).card ≤ M.card := by
  exact (Finset.card_filter_le ..).trans <| (M.map Piece.word).toFinset_card_le.trans_eq
    (Multiset.card_map ..)

/-- Even before discarding trivial words, forgetting multiplicities only decreases
endpoint loads. Count starts and stops separately on the original family. -/
theorem endpoint_load (M : Family V) (x : ℕ) :
    ((M.map Piece.word).toFinset.filter (Ends x)).card ≤ (starts M).count x + (stops M).count x := by
  induction M using Multiset.induction_on with
  | empty => simp [starts, stops]
  | cons p M ih =>
    have hh : Ends x p.word ↔ x = p.start ∨ x = p.stop := by simp [Ends, p.first, p.last, eq_comm]
    have hcard := Finset.card_insert_le p.word ((M.map Piece.word).toFinset.filter (Ends x))
    rw [Multiset.map_cons, Multiset.toFinset_cons, Finset.filter_insert]
    simp only [hh, starts_cons, stops_cons, Multiset.count_cons]
    split_ifs <;> omega

end PP

open PP in
theorem pathBound : PathBound := by
  intro V E hE
  obtain ⟨M, hf, hs, hd, hsub, hextra⟩ := balancedPacking V E hE
  refine ⟨pathSet M, ?_, covered M ▸ hsub, paths_disjoint hd, ?_, ?_, covered M ▸ hextra⟩
  · intro l hl
    obtain ⟨⟨p, _, rfl⟩, hlen⟩ := mem_pathSet.mp hl
    exact ⟨p.nodup, hlen, fun _ hm => p.verts _ (List.mem_toFinset.mp hm)⟩
  · apply (pathSet_card M).trans
    have h := congrArg Multiset.card hf
    simpa [starts, tokens, two_mul] using h.le
  · intro x
    have h := endpoint_load M x
    rw [hf, hs, tokens, Multiset.count_add] at h
    have hx := Multiset.nodup_iff_count_le_one.mp V.nodup x
    exact (Finset.card_le_card (Finset.filter_subset_filter (Ends x) (Finset.filter_subset ..))).trans
      (by omega)

end EG184
