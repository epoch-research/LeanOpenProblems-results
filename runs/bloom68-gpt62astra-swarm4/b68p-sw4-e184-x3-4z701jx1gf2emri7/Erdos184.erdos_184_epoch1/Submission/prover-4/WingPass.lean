import Submission.PortAPI
import Submission.WingPacking
import Submission.WingFrame

/-! Sparse external-link compression on the wing of one core. -/
namespace E184
namespace Wing

private theorem mem_union_map {α : Type*} {g : α → Edges} {s : List α} {e : Edge} :
    e ∈ Union (s.map g) ↔ ∃ p ∈ s, e ∈ g p := by simp

/-- Grouping the excursions changes neither the edge cover nor edge uniqueness. -/
private theorem batch_tiles {l d : Nodes} {E : Edges} (P : Pairing l d E)
    {bs : List (List Exc)} (perm : bs.flatten.Perm P.S.toList) :
    Tiles (bs.map (fun b => Union (b.map Exc.edges))) (E \ P.odd) := by
  have mem {p : Exc} : p ∈ bs.flatten ↔ p ∈ P.S := perm.mem_iff.trans Finset.mem_toList
  have hn : bs.flatten.Nodup := perm.nodup_iff.mpr P.S.nodup_toList
  constructor
  · apply List.pairwise_map.mpr
    apply (List.pairwise_flatten.mp hn).2.imp_of_mem
    intro b t hb ht h
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨p, hp, hep⟩ := mem_union_map.mp he
    obtain ⟨q, hq, heq⟩ := mem_union_map.mp hf
    exact h p hp q hq (P.owner (mem.mp (List.mem_flatten.mpr ⟨b,hb,hp⟩))
      (mem.mp (List.mem_flatten.mpr ⟨t,ht,hq⟩)) hep heq)
  · rw [← P.cover]
    ext e
    simp only [mem_union_map, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, p, hp, he⟩
      exact ⟨p, mem.mp (List.mem_flatten.mpr ⟨b,hb,hp⟩), he⟩
    · rintro ⟨p, hp, he⟩
      obtain ⟨b, hb, hpb⟩ := List.mem_flatten.mp (mem.mpr hp)
      exact ⟨b, hb, p, hpb, he⟩

private theorem tips_count (a : ℕ) (ps : List Exc) (hn : ∀ p ∈ ps, p.x ≠ p.z) :
    (ps.flatMap Exc.tips).count a = ps.countP (fun p => decide (a ∈ p.ends)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hne := hn p (by simp)
    have h := ih (fun q hq => hn q (by simp [hq]))
    simp only [List.flatMap_cons, List.count_append, h, List.countP_cons, decide_eq_true_eq]
    by_cases hx : p.x = a <;> by_cases hz : p.z = a
    · exact (hne (hx.trans hz.symm)).elim
    all_goals simp [Exc.tips, hx, hz, eq_comm (a := a), Nat.add_comm]

private theorem batch_load {l d : Nodes} {E : Edges} (P : Pairing l d E)
    {bs : List (List Exc)} (perm : bs.flatten.Perm P.S.toList) (c : Nodes) (z : ℕ) :
    FramesLoad (bs.map (frame c)) z = (P.atEnd z).card := by
  have tips : (((bs.map (frame c)).flatMap Frame.holes).flatMap Hole.tips).Perm
      (P.S.toList.flatMap Exc.tips) := by
    rw [List.flatMap_map, List.flatMap_assoc]
    apply (List.Perm.flatMap_left bs (fun b _ => frame_tips c b)).trans
    have h := List.Perm.flatMap_right Exc.tips perm
    simpa only [← List.flatMap_id, List.flatMap_assoc, id_eq] using h
  have h := P.S.nodup_toList.card_eq_countP (P := fun p => z ∈ p.ends)
  rw [Finset.toList_toFinset] at h
  exact (tips.count_eq z).trans ((tips_count z _ (fun p hp =>
    (P.legal p (Finset.mem_toList.mp hp)).ne)).trans h.symm)

/-- Assemble a blueprint from the chosen pairing. -/
theorem Pairing.blueprint {l d : Nodes} {E : Edges} (P : Pairing l d E) {V c : Nodes} {τ L : ℕ}
    (hl : l ⊆ c) (hd : d ⊆ V) (hcd : Disjoint c d) (hL : 1 ≤ L)
    (deg : ∀ a ∈ l, (nbrs V E a).card ≤ τ) :
    Nonempty (Blueprint (E \ P.odd) (fun j => j.dom = c ∧ j.allow = c)
      (8*(τ+c.card+1) + 2*(E.card/L)) E.card τ (3*L) L) := by
  classical
  let k := 2 * τ + c.card / 2 + 1
  obtain ⟨bs, perm, good, price⟩ := batches P.S (fun p q => ¬ Disjoint p.verts q.verts)
    (fun _ _ hn h => hn h.symm) k L hL (fun p hp => Nat.lt_succ_of_le (P.conflicts hl hd hcd deg hp))
  have legal {b : List Exc} (hb : b ∈ bs) {p : Exc} (hp : p ∈ b) : Legal l d E p :=
    P.legal p (Finset.mem_toList.mp (perm.subset (List.mem_flatten.mpr ⟨b,hb,hp⟩)))
  have fact {b : List Exc} (hb : b ∈ bs) :
      (frame c b).Valid ∧ (frame c b).fixed = Union (b.map Exc.edges) :=
    batch_frame (good b hb).1 (fun _ hp => (legal hb hp).nodup (hcd.mono_left hl))
      (fun _ hp _ he => hl ((legal hb hp).end_mem he)) ((good b hb).2.2.imp not_not.mp)
  refine ⟨{ fs := bs.map (frame c)
            valid := ?_, tiles := ?_, good := ?_, price := ?_, mass := ?_, load := ?_,
            anchors := ?_, block := ?_ }⟩
  · intro f hf
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact (fact hb).1
  · simp only [List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := fun b => Union (b.map Exc.edges)) (fun _ hb => (fact hb).2)]
    exact batch_tiles P perm
  · intro f hf j hj
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
    exact frame_good hj
  · simp only [List.length_map]
    have := Nat.div_le_div_right (c := L) P.card_le
    dsimp only [k] at price
    omega
  · have h := perm.length_eq
    rw [Finset.length_toList] at h
    simpa only [List.flatMap_map, List.length_flatMap, frame_holes_length, ← List.length_flatten, h]
      using (show bs.flatten.length ≤ E.card from h ▸ P.card_le)
  · intro z
    rw [batch_load P perm]
    exact P.end_bound hd deg z
  · intro f hf j _
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact (Finset.card_le_card Finset.inter_subset_right).trans ((frame c b).body.toFinset_card_le.trans (by
      rw [frame_body_length]; exact Nat.mul_le_mul_left 3 (good b hb).2.1))
  · intro f hf
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    simpa using (good b hb).2.1

end Wing

/-- Pair neighboring light vertices at each outsider, batch vertex-disjoint
excursions, and open the cyclic gaps inside the core. -/
theorem wingPass : WingPass := by
  intro V c l d E τ L _ hl _ hd hcd _ hL deg
  obtain ⟨P⟩ := Wing.pairing l d E
  exact ⟨P.odd, P.odd_sub, P.singles, P.blueprint hl hd hcd hL deg⟩

end E184
