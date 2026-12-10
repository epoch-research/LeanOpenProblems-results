import Submission.PathDecompTransfer

/-!
# A linear budget of path starts

Follow unused edges with an extra (mobile) path start, keeping one reserve at
every vertex. If the mobile start is stranded, that vertex is incident to no
unused edge. Cross it off the list of live vertices and spend one new path to
restart. Thus at most one extra path is paid for by each vertex, including
the terminal vertex of the last run.
-/

open SimpleGraph

universe u
namespace Weighted184.PathDecomp
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

open Classical in
private theorem finish (E : Finset (Sym2 V)) (S : Finset V) (x : V) (D : Multiset (Strand G))
    (hx : x ∈ S) (live : ∀ y z, s(y,z) ∈ E → y ∈ S)
    (full : inventory D + E.val = G.edgeFinset.val)
    (mobile : x ::ₘ (Finset.univ : Finset V).val ≤ starts D) :
    ∃ T : Multiset (Strand G), inventory T = G.edgeFinset.val ∧ T.card + 1 ≤ D.card + S.card := by
  classical
  by_cases hE : E.Nonempty
  · by_cases move : ∃ y, s(y,x) ∈ E
    · obtain ⟨y, hy⟩ := move
      have hg : s(y,x) ∈ G.edgeFinset.val := by rw [← full]; exact Multiset.mem_add.mpr (.inr hy)
      have hn : (inventory D + E.val).Nodup := full ▸ G.edgeFinset.nodup
      have hadj : G.Adj y x := mem_edgeFinset.mp hg
      obtain ⟨T, hT, hm, hc⟩ := transfer D hadj
        (Multiset.nodup_add.mp hn).1 mobile
      have heq : s(y,x) ::ₘ (E.erase s(y,x)).val = E.val := Multiset.cons_erase hy
      have hf : inventory T + (E.erase s(y,x)).val = G.edgeFinset.val := by
        rw [hT, Multiset.cons_add, ← Multiset.add_cons, heq, full]
      obtain ⟨Q, hQ, hle⟩ := finish (E.erase s(y,x)) S y T (live y x hy)
        (fun a b hab => live a b (Finset.mem_of_mem_erase hab)) hf hm
      exact ⟨Q, hQ, by rwa [hc] at hle⟩
    · obtain ⟨y, z, hyz⟩ := Sym2.exists.mp hE
      have avoid (a b : V) (hab : s(a,b) ∈ E) : a ≠ x := by
        rintro rfl
        exact move ⟨b, Sym2.eq_swap (a := a) (b := b) ▸ hab⟩
      have live' (a b : V) (hab : s(a,b) ∈ E) : a ∈ S.erase x :=
        Finset.mem_erase.mpr ⟨avoid a b hab, live a b hab⟩
      let T := Strand.idle G y ::ₘ D
      have hm : y ::ₘ (Finset.univ : Finset V).val ≤ starts T := by
        simp only [T, starts_cons, Strand.idle_start]
        apply Multiset.cons_le_cons _
        exact (Multiset.le_cons_self _ x).trans mobile
      obtain ⟨Q, hQ, hle⟩ := finish E (S.erase x) y T (live' y z hyz) live'
        (by simpa [T] using full) hm
      refine ⟨Q, hQ, ?_⟩
      have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
      simp only [T, Multiset.card_cons, Finset.card_erase_of_mem hx] at hle
      omega
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hE
    refine ⟨D, by simpa [hzero] using full, ?_⟩
    have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
    omega
termination_by E.card + S.card
decreasing_by
  · simp [Finset.card_erase_of_mem hy, Nat.sub_lt (Finset.card_pos.mpr ⟨_, hy⟩) Nat.zero_lt_one]
  · simp [Finset.card_erase_of_mem hx, Nat.sub_lt (Finset.card_pos.mpr ⟨_, hx⟩) Nat.zero_lt_one]

open Classical in
/-- A path-only partition, with at most two strands per vertex on average.
The inventory counts edges with multiplicity. -/
theorem exists_inventory (G : SimpleGraph V) :
    ∃ D : Multiset (Strand G), inventory D = G.edgeFinset.val ∧ D.card ≤ 2 * Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let _ := h
    exact ⟨0, by simp [inventory, Finset.eq_empty_of_isEmpty G.edgeFinset], by simp⟩
  | inr h =>
    obtain ⟨x⟩ := h
    let A := (Finset.univ : Finset V).val.map (Strand.idle G)
    have ha : inventory A = 0 := by simp [A, inventory, Multiset.bind_map]
    have hr : starts A = Finset.univ.val := by simp [A, starts, Multiset.map_map, Function.comp_def]
    obtain ⟨T, hT, ht⟩ := finish G.edgeFinset Finset.univ x (Strand.idle G x ::ₘ A)
      (Finset.mem_univ x) (fun y _ _ => Finset.mem_univ y) (by simp [ha]) (by simp [hr])
    refine ⟨T, hT, ?_⟩
    simp only [A, Multiset.card_cons, Multiset.card_map, Finset.card_val, Finset.card_univ] at ht
    omega

end Weighted184.PathDecomp
