import Submission.WingPacking

/-! Bounded matching batches for the cut between two light sets. -/
namespace E184.Pair

/-- Count original edges incident with `z`, including the case `z` is outside both light sets. -/
theorem incidence_bound {V l r : Nodes} {E : Edges} {τ : ℕ} (hg : IsGraph V E)
    (cut_eq : E = cut E l r) (deg : ∀ z ∈ l ∪ r, (nbrs V E z).card ≤ τ) (z : ℕ) :
    (E.filter (fun e => z ∈ e)).card ≤ τ := by
  classical
  by_cases hz : z ∈ l ∪ r
  · have sub : E.filter (fun e => z ∈ e) ⊆ (nbrs V E z).image (fun t => s(z,t)) := by
      intro e he
      obtain ⟨he, hz'⟩ := Finset.mem_filter.mp he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hz'
      exact Finset.mem_image_of_mem _ (mem_nbrs.mpr ⟨(hg he).2.1, he⟩)
    exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans (deg z hz)
  · have hem : E.filter (fun e => z ∈ e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he, hze⟩ := Finset.mem_filter.mp he
      obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_cut.mp (cut_eq ▸ he)
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact hz (Finset.mem_union_left _ ha)
      · exact hz (Finset.mem_union_right _ hb)
    simp [hem]

/-- The conflict neighborhood is contained in the union of the two endpoint stars.
Use the greedy palette on edges, cutting each color into blocks of capacity `2*L`. -/
theorem matchings (E : Edges) (τ L : ℕ) (hL : 0 < L)
    (star : ∀ z : ℕ, (E.filter (fun e => z ∈ e)).card ≤ τ) :
    ∃ bs : List (List Edge), bs.flatten.Perm E.toList ∧
      (∀ b ∈ bs, b.length ≤ 2*L ∧ b.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)) ∧
      bs.length ≤ 2*τ+1 + E.card/L := by
  classical
  let R := fun p q : Edge => ¬ Disjoint p.toFinset q.toFinset
  have bound (p : Edge) : (E.filter (R p)).card < 2*τ+1 := by
    induction p using Sym2.inductionOn with
    | _ x y =>
      have sub : E.filter (R s(x,y)) ⊆ E.filter (fun e => x ∈ e) ∪ E.filter (fun e => y ∈ e) := by
        intro q hq
        obtain ⟨hmem, hi⟩ := Finset.mem_filter.mp hq
        obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hi
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, Sym2.mem_toFinset.mp hz'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, Sym2.mem_toFinset.mp hz'⟩)
      have h := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      have := star x
      have := star y
      omega
  obtain ⟨bs, perm, good, size⟩ := Wing.batches E R (fun _ _ hn h => hn h.symm)
    (2*τ+1) (2*L) (by omega) (fun p _ => bound p)
  refine ⟨bs, perm, fun b hb => ⟨(good b hb).2.1, (good b hb).2.2.imp not_not.mp⟩, ?_⟩
  exact size.trans (Nat.add_le_add_left (Nat.div_le_div_left (by omega) hL) _)

end E184.Pair
