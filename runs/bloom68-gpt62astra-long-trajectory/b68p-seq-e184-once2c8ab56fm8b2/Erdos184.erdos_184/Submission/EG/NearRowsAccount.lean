import Submission.EG.NearRowsBridge
import Submission.EG.PathPrep

/-! Edge and endpoint accounting for an interleaving of original paths and
bridges. At a fixed vertex the distinct incident bridge keys all come from a
single image of the reserve set, regardless of the orientation of each bridge. -/

namespace EG.NearRows

theorem mem_parts {P : List (List ℕ)} {e : Edge} :
    e ∈ (P.map edgesOf).foldr (· ∪ ·) ∅ ↔ ∃ p ∈ P, e ∈ edgesOf p := by
  induction P with
  | nil => simp
  | cons p P ih => simp [ih]

private theorem edges_word (b : Edge) : edgesOf (word b) = {key b} := by
  simp [word, edgesOf, key]

private theorem bridges_disjoint {bs : List Edge} (hd : (bs.map key).Nodup) :
    ((bs.map word).map edgesOf).Pairwise Disjoint := by
  have hs : ((bs.map key).map fun k => ({k} : Edges)).Pairwise Disjoint :=
    List.Pairwise.map _ (fun _ _ hne => Finset.disjoint_singleton.mpr hne) hd
  simpa only [List.map_map, Function.comp_def, edges_word] using hs

theorem account_edges {rs : List Row} {P : List (List ℕ)} {bs : List Edge} {D R : Finset ℕ} {E A : Edges}
    (hperm : rs.flatten.Perm (P ++ bs.map word)) (hdr : Disjoint D R) (ha : A ⊆ inside D E)
    (hpart : (P.map edgesOf).Pairwise Disjoint) (hcov : (P.map edgesOf).foldr (· ∪ ·) ∅ = A)
    (hd : (bs.map key).Nodup) (hg : ∀ b ∈ bs, BridgeOK R E b) :
    A ⊆ unitEdges rs ∧ (rs.flatten.map edgesOf).Pairwise Disjoint ∧ unitEdges rs ⊆ A ∪ inside R E := by
  have hA (e : Edge) : e ∈ A ↔ ∃ p ∈ P, e ∈ edgesOf p := by rw [← hcov]; exact mem_parts
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, h⟩ := (hA e).mp he
    exact mem_parts.mpr ⟨p, hperm.mem_iff.mpr (List.mem_append_left _ hp), h⟩
  · apply ((hperm.map edgesOf).pairwise_iff (fun h => Disjoint.symm h)).mpr
    rw [List.map_append, List.pairwise_append]
    refine ⟨hpart, bridges_disjoint hd, ?_⟩
    intro X hX Y hY
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hY
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    rw [edges_word, Finset.disjoint_singleton_right]
    intro h
    exact Finset.disjoint_left.mp hdr (Finset.mem_filter.mp (ha ((hA _).mpr ⟨p, hp, h⟩))).2.1
      (Finset.mem_filter.mp (hg _ hb).mem).2.1
  · intro e he
    obtain ⟨p, hp, h⟩ := (mem_parts (P := rs.flatten)).mp he
    rcases List.mem_append.mp (hperm.mem_iff.mp hp) with hP | hB
    · exact Finset.mem_union_left _ ((hA e).mpr ⟨p, hP, h⟩)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      rw [edges_word, Finset.mem_singleton] at h
      exact Finset.mem_union_right _ (h ▸ (hg b hb).mem)

private def touches (v : ℕ) (b : Edge) : Bool := decide (b.1 = v ∨ b.2 = v)

private theorem count_ports {bs : List Edge} (hne : ∀ b ∈ bs, b.1 ≠ b.2) (v : ℕ) :
    (bs.flatMap word).count v = (bs.filter (touches v)).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have ht := ih fun c hc => hne c (List.mem_cons_of_mem b hc)
    have hn := hne b List.mem_cons_self
    change (b.1 :: b.2 :: bs.flatMap word).count v = _
    by_cases hx : b.1 = v
    · have hy : b.2 ≠ v := fun he => hn (hx.trans he.symm)
      simp [touches, hx, hy, ht]
    · by_cases hy : b.2 = v <;> simp [touches, hx, hy, ht]

/-- The load from bridges is at most the number of available neighboring ports. -/
private theorem bridge_load {bs : List Edge} {R : Finset ℕ} {E : Edges}
    (hd : (bs.map key).Nodup) (hg : ∀ b ∈ bs, BridgeOK R E b) (v : ℕ) :
    (bs.flatMap word).count v ≤ R.card := by
  let F := bs.filter (touches v)
  have hnd : (F.map key).Nodup := (List.filter_sublist.map key).nodup hd
  have hsub : (F.map key).toFinset ⊆ R.image (edge v) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨hbs, hv⟩ := List.mem_filter.mp hb
    have h := hg b hbs
    rcases (of_decide_eq_true hv : b.1 = v ∨ b.2 = v) with h₁ | h₂
    · exact Finset.mem_image.mpr ⟨b.2, h.right, by rw [key, h₁]⟩
    · exact Finset.mem_image.mpr ⟨b.1, h.left, by rw [key, h₂, edge_comm]⟩
  calc
    (bs.flatMap word).count v = F.length := count_ports (fun b hb => (hg b hb).ne) v
    _ = (F.map key).toFinset.card := by rw [List.toFinset_card_of_nodup hnd, List.length_map]
    _ ≤ (R.image (edge v)).card := Finset.card_le_card hsub
    _ ≤ R.card := Finset.card_image_le

theorem account_load {rs : List Row} {P : List (List ℕ)} {bs : List Edge} {R : Finset ℕ} {E : Edges}
    (hperm : rs.flatten.Perm (P ++ bs.map word)) (hd : (bs.map key).Nodup)
    (hg : ∀ b ∈ bs, BridgeOK R E b) (v : ℕ) : rowLoad rs v ≤ pathEndpointCount P v + R.card := by
  rw [rowLoad, (hperm.flatMap_right endsList).count_eq v, List.flatMap_append, List.count_append, List.flatMap_map]
  exact Nat.add_le_add_left (bridge_load hd hg v) _

end EG.NearRows
