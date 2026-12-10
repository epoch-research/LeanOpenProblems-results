import Submission.SepDefs

/-! # Iterating medium-weight chunks -/

namespace EG184.Sep

variable {V : Type*}

private theorem border_sub [DecidableEq V] {G : SimpleGraph V} {s A : Finset V} : border G s A ⊆ s := by
  classical
  intro z hz
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1

private theorem border_of_adj [DecidableEq V] {G : SimpleGraph V} {s A : Finset V} {z y : V}
    (hz : z ∈ s) (hzA : z ∉ A) (hy : y ∈ A) (hzy : G.Adj z y) : z ∈ border G s A := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, hzA⟩, y, hy, hzy⟩

/-- Cover all internal edges by bags of bounded size, paying for the overlap
only once per full chunk. -/
theorem exists_bag_cover [Fintype V] [DecidableEq V] (G : SimpleGraph V) {L : ℕ} (hc : ChunkProp G L) (s : Finset V)
    (r : ℕ) (hr : 0 < r) : ∃ D : List (Finset V),
      (∀ b ∈ D, b ⊆ s ∧ b.card ≤ 2*r+L+2) ∧
      (D.map Finset.card).sum ≤ s.card + (L+2)*(s.card/r) ∧
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → ∃ b ∈ D, x ∈ b ∧ y ∈ b := by
  classical
  by_cases hs : r ≤ s.card
  · obtain ⟨A, hAs, hlow, hhigh, hborder⟩ := hc s Finset.univ r hr (by simpa using hs)
    simp only [Finset.inter_univ] at hlow hhigh
    let B := border G s A
    have hBcard : B.card ≤ L+2 := hborder
    have hAsum := Finset.card_sdiff_add_card_eq_card hAs
    have hdiv : (s \ A).card / r + 1 ≤ s.card / r := by
      rw [← Nat.add_div_right _ hr]
      exact Nat.div_le_div_right (by omega)
    obtain ⟨D, hbags, hsum, hcov⟩ := exists_bag_cover G hc (s \ A) r hr
    have hab := Finset.card_union_le A B
    have hnear {x y : V} (hx : x ∈ A) (hy : y ∈ s) (hxy : G.Adj x y) : y ∈ A ∪ B := by
      by_cases hya : y ∈ A
      · exact Finset.mem_union_left _ hya
      · exact Finset.mem_union_right _ (border_of_adj hy hya hx hxy.symm)
    refine ⟨(A ∪ B) :: D, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨Finset.union_subset hAs border_sub, by omega⟩
      · exact ⟨(hbags b hb).1.trans Finset.sdiff_subset, (hbags b hb).2⟩
    · simp only [List.map_cons, List.sum_cons]
      have hfee := Nat.mul_le_mul_left (L+2) hdiv
      rw [Nat.mul_add, Nat.mul_one] at hfee
      omega
    · intro x hx y hy hxy
      by_cases hxa : x ∈ A
      · exact ⟨A ∪ B, List.mem_cons_self, Finset.mem_union_left _ hxa, hnear hxa hy hxy⟩
      by_cases hya : y ∈ A
      · exact ⟨A ∪ B, List.mem_cons_self, hnear hya hx hxy.symm, Finset.mem_union_left _ hya⟩
      obtain ⟨b, hb, hxb, hyb⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx, hxa⟩) y
        (Finset.mem_sdiff.mpr ⟨hy, hya⟩) hxy
      exact ⟨b, List.mem_cons_of_mem _ hb, hxb, hyb⟩
  · refine ⟨[s], ?_, ?_, ?_⟩
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨Finset.Subset.rfl, by omega⟩
    · simp
    · intro x hx y hy _
      exact ⟨s, List.mem_singleton_self _, hx, hy⟩
termination_by s.card
decreasing_by
  simp_all only [Finset.inter_univ]
  omega

private theorem exists_palette (C : Finset V) {n : ℕ} (hn : 0 < n) (hC : C.card ≤ n) :
    ∃ f : V → Fin n, Set.InjOn f (C : Set V) := by
  classical
  let e : C ↪ Fin n := C.equivFin.toEmbedding.trans (Fin.castLEEmb hC)
  let f (x : V) := if hx : x ∈ C then e ⟨x, hx⟩ else ⟨0, hn⟩
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  change x ∈ C at hx
  change y ∈ C at hy
  have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by simpa only [f, dif_pos hx, dif_pos hy] using hxy
  exact congrArg Subtype.val (e.injective he)

/-- Delete chunk borders at a cost proportional to the number of marked vertices.
On the surviving graph each neighborhood sees distinct colors on its marked vertices. -/
theorem exists_alias [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : ℕ} (hc : ChunkProp G L) (s w : Finset V)
    (r : ℕ) (hr : 0 < r) : ∃ X ⊆ s, X.card*r ≤ (L+2)*(s ∩ w).card ∧
      ∃ col : V → Fin (2*r), ∀ u ∈ s \ X,
        Set.InjOn col {x : V | x ∈ s \ X ∧ x ∈ w ∧ G.Adj u x} := by
  classical
  have hm : 0 < 2*r := by omega
  by_cases hs : (s ∩ w).card ≤ 2*r
  · obtain ⟨f, hf⟩ := exists_palette (s ∩ w) hm hs
    refine ⟨∅, Finset.empty_subset _, by simp, f, ?_⟩
    intro u hu x hx y hy hxy
    exact hf (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx.1).1, hx.2.1⟩)
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy.1).1, hy.2.1⟩) hxy
  · obtain ⟨A, hAs, hlow, hhigh, hborder⟩ := hc s w r hr (by omega)
    let B := border G s A
    let T := (s \ A) \ B
    have hT {x : V} : x ∈ T ↔ (x ∈ s ∧ x ∉ A) ∧ x ∉ B := by simp only [T, Finset.mem_sdiff]
    have hTs : T ⊆ s := fun _ hx => (hT.mp hx).1.1
    have hAw : A ∩ w ⊆ s ∩ w := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hAs (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    have hTw : T ∩ w ⊆ (s ∩ w) \ (A ∩ w) := by
      intro x hx
      obtain ⟨hxT, hxw⟩ := Finset.mem_inter.mp hx
      obtain ⟨⟨hxs, hxA⟩, _⟩ := hT.mp hxT
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxs, hxw⟩,
        fun h => hxA (Finset.mem_inter.mp h).1⟩
    have hmass : r + (T ∩ w).card ≤ (s ∩ w).card := by
      have h₁ := Finset.card_le_card hTw
      have h₂ := Finset.card_sdiff_add_card_eq_card hAw
      omega
    obtain ⟨Y, hYT, hdel, f, hf⟩ := exists_alias hc T w r hr
    obtain ⟨g, hg⟩ := exists_palette (A ∩ w) hm hhigh
    let X := B ∪ Y
    have hcost : X.card*r ≤ (L+2)*(s ∩ w).card := calc
      X.card*r ≤ (B.card+Y.card)*r := Nat.mul_le_mul_right r (Finset.card_union_le _ _)
      _ = B.card*r + Y.card*r := Nat.add_mul _ _ _
      _ ≤ (L+2)*r + (L+2)*(T ∩ w).card := Nat.add_le_add (Nat.mul_le_mul_right r hborder) hdel
      _ = (L+2)*(r + (T ∩ w).card) := (Nat.mul_add _ _ _).symm
      _ ≤ (L+2)*(s ∩ w).card := Nat.mul_le_mul_left _ hmass
    have hout {z : V} (hz : z ∈ s \ X) (hzA : z ∉ A) : z ∈ T \ Y := by
      obtain ⟨hzs, hnot⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hT.mpr ⟨⟨hzs, hzA⟩, fun h => hnot (Finset.mem_union_left _ h)⟩,
        fun h => hnot (Finset.mem_union_right _ h)⟩
    -- Among survivors, a neighbor of a vertex in A must also be in A.
    have hside {z a : V} (hz : z ∈ s \ X) (ha : a ∈ A) (hza : G.Adj z a) : z ∈ A := by
      by_contra hn
      obtain ⟨hzs, hnot⟩ := Finset.mem_sdiff.mp hz
      exact hnot (Finset.mem_union_left _ (border_of_adj hzs hn ha hza))
    let col (z : V) := if z ∈ A then g z else f z
    refine ⟨X, Finset.union_subset border_sub (hYT.trans hTs), hcost, col, ?_⟩
    intro u hu x hx y hy hxy
    obtain ⟨hx, hxw, hux⟩ := hx
    obtain ⟨hy, hyw, huy⟩ := hy
    by_cases huA : u ∈ A
    · have hxa := hside hx huA hux.symm
      have hya := hside hy huA huy.symm
      apply hg (Finset.mem_inter.mpr ⟨hxa, hxw⟩) (Finset.mem_inter.mpr ⟨hya, hyw⟩)
      simpa only [col, if_pos hxa, if_pos hya] using hxy
    · have hxa : x ∉ A := fun h => huA (hside hu h hux)
      have hya : y ∉ A := fun h => huA (hside hu h huy)
      apply hf u (hout hu huA) ⟨hout hx hxa, hxw, hux⟩ ⟨hout hy hya, hyw, huy⟩
      simpa only [col, if_neg hxa, if_neg hya] using hxy
termination_by (s ∩ w).card
decreasing_by
  change (T ∩ w).card < (s ∩ w).card
  omega

end EG184.Sep
