import Submission.ThickGridAPI
import Submission.DenseCapacities

/-! # Flushing the thick exterior

The main edges are all thick-cell edges except the chosen reserves. The cross
solver closes those main edges while controlling the internal degree. Any
exterior edge left behind is either thin or belongs to a reserve.
-/

namespace E184.Thick

open DenseCapacities

-- Allow definitional comparison of the natural powers in the routing budgets.
set_option exponentiation.threshold 1040

/-- Charge both the thin cells and all the trimmed reserves to the exterior budget. -/
private theorem exterior_budget {b w k j : ℕ} (hb : 4096 ≤ b) (hw : w ≤ b ^ 1001)
    (hk : k ≤ b ^ 3) (hj : j ≤ k ^ 2) :
    k ^ 2 * (w * b ^ 30) + j * (500 * w) ≤ b ^ 1040 := by
  have hthin : k ^ 2 * (w * b ^ 30) ≤ b ^ 1037 := calc
    _ ≤ b ^ 6 * (b ^ 1001 * b ^ 30) :=
      Nat.mul_le_mul (pairs_of_classes hk le_rfl) (Nat.mul_le_mul_right _ hw)
    _ = b ^ 1037 := by rw [← pow_add, ← pow_add]
  have htrim : 500 * w ≤ w * b ^ 30 := by
    rw [Nat.mul_comm 500 w]
    exact Nat.mul_le_mul_left _ ((show 500 ≤ b by omega).trans (Nat.le_self_pow (by decide) b))
  calc
    _ ≤ b ^ 1037 + b ^ 1037 := Nat.add_le_add hthin ((Nat.mul_le_mul hj htrim).trans hthin)
    _ = 2 * b ^ 1037 := (two_mul _).symm
    _ ≤ b * b ^ 1037 := Nat.mul_le_mul_right _ (by omega)
    _ = b ^ 1038 := (pow_succ' b 1037).symm
    _ ≤ b ^ 1040 := Nat.pow_le_pow_right ((by decide : 0 < 4096).trans_le hb) (by decide)

open scoped Classical in
/-- Flush the main edges of a grid, using the routes for the *chosen* coloring
and its corresponding reserves. Only the thin cells and reserves need be
charged to the residual exterior. -/
theorem flush_of_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Nodes} {g I : Edges} {v : ι → Nodes} {owner : ℕ → ι} {b : ℕ}
    (grid : Grid v owner g I (W.card * b ^ 30)) (hg : IsGraph W g) (hI : I ⊆ g)
    (hv : ∀ i, v i ⊆ W) (hin : ∀ x ∈ W, x ∈ v (owner x))
    (en : ι → Edges) (he : ∀ i, en i ⊆ I) (P : PathSolver)
    (χ : ℕ → Fin 3) (U : Fin grid.size → Edges)
    (hU : ∀ j, U j ⊆ grid.cell j ∧ (U j).card = 500 * W.card ∧
      (∀ z ∈ W, (nbrs W (U j) z).card ≤ b ^ 975) ∧
      ∀ c : Fin 3, 6 * W.card ≤ ((U j).filter (fun q => ∀ z ∈ q, χ z = c)).card)
    (routes : ∀ i c, Routes (v i) (en i) (col (v i) χ c) (b ^ 984)
      (W.card / (b ^ 990 + 1) + 6))
    (hb : 4096 ≤ b) (_hlo : b ^ 1000 ≤ W.card) (hhi : W.card ≤ b ^ 1001)
    (hk : Fintype.card ι ≤ b ^ 3) :
    Flush W g I (6 * W.card) (b ^ 984) (b ^ 1040) := by
  classical
  let C : Edges := Finset.univ.biUnion grid.cell
  let R : Edges := Finset.univ.biUnion U
  let E : Edges := C \ R
  have hC : C ⊆ g \ I := Finset.biUnion_subset.mpr fun j _ => grid.sub j
  have hR : R ⊆ C := Finset.biUnion_mono fun j _ => (hU j).1
  have hE : E ⊆ C := Finset.sdiff_subset
  have hCg : C ⊆ g := hC.trans Finset.sdiff_subset
  have hCI : Disjoint C I := Finset.disjoint_of_subset_left hC Finset.sdiff_disjoint
  have hEI : Disjoint E I := hCI.mono_left hE
  have hIR : Disjoint I R := (hCI.mono_left hR).symm
  have block ⦃i j : ι⦄ (hij : grid.K.Adj i j) :
      ∃ k, ∀ q ∈ U k, ∃ u ∈ v i, ∃ z ∈ v j, q = s(u,z) := by
    obtain ⟨k, h⟩ := grid.block hij
    exact ⟨k, fun q hq => h q ((hU k).1 hq)⟩
  have hJ : Fintype.card (Fin grid.size) ≤ b ^ 6 := by
    simpa only [Fintype.card_fin] using pairs_of_classes hk grid.size_le
  have hd : Fintype.card ι * (D b W.card + 1) ≤ b ^ 16 :=
    (Nat.mul_le_mul_left _ (Nat.le_succ (D b W.card + 1))).trans
      ((Nat.le_succ _).trans (composed_length hb hk hhi))
  have degree := (dense_degree_lt hb (pair_degree hJ)).le
  have main := solve_cross_main P W E I R χ v en owner grid.K U (sat := b ^ 981)
    (fun _ _ h => hg (hCg (hE h))) (fun _ _ h => hg (hI h)) (fun _ _ h => hg (hCg (hR h)))
    hEI Finset.sdiff_disjoint hIR hv hin he (fun _ _ h => grid.adj (hE h)) block routes
    (fun j => Finset.subset_biUnion_of_mem U (Finset.mem_univ j))
    (fun i j hij => (grid.separate hij).mono (hU i).1 (hU j).1)
    (fun j => (hU j).2.2.1) (fun j => (hU j).2.2.2)
    (Nat.pow_pos ((by decide : 0 < 4096).trans_le hb)) (dense_space hb hhi hd le_rfl) degree
  obtain ⟨ii, rr, hii, hrr, hdeg, hparts⟩ := main
  let out : Edges := (E ∪ ii) ∪ rr
  have hout : out ⊆ g := Finset.union_subset
    (Finset.union_subset (hE.trans hCg) (hii.trans hI)) (hrr.trans (hR.trans hCg))
  have internal : out ∩ I = ii := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨ho, hi⟩ := Finset.mem_inter.mp hq
      rcases Finset.mem_union.mp ho with hm | hr
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact False.elim (Finset.disjoint_left.mp hEI hm hi)
        · exact hm
      · exact False.elim (Finset.disjoint_left.mp hIR hi (hrr hr))
    · intro q hq
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hq), hii hq⟩
  have hEout : E ⊆ out := (Finset.subset_union_left (s₂ := ii)).trans Finset.subset_union_left
  have hres : (g \ I) \ out ⊆ ((g \ I) \ C) ∪ R := by
    intro q hq
    obtain ⟨hext, hnot⟩ := Finset.mem_sdiff.mp hq
    by_cases hr : q ∈ R
    · exact Finset.mem_union_right _ hr
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hext,
        fun hc => hnot (hEout (Finset.mem_sdiff.mpr ⟨hc, hr⟩))⟩)
  have hRcard : R.card ≤ grid.size * (500 * W.card) := by
    simpa only [R, Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ U (500 * W.card) (fun j _ => (hU j).2.1.le)
  refine ⟨out, hout, hparts, ?_, ?_⟩
  · rw [internal]
    exact fun z hz => (hdeg z hz).trans degree
  · calc
      _ ≤ (((g \ I) \ C) ∪ R).card := Finset.card_le_card hres
      _ ≤ ((g \ I) \ C).card + R.card := Finset.card_union_le ..
      _ ≤ (Fintype.card ι) ^ 2 * (W.card * b ^ 30) + grid.size * (500 * W.card) :=
        Nat.add_le_add grid.thin hRcard
      _ ≤ b ^ 1040 := exterior_budget hb hhi hk grid.size_le

end E184.Thick
