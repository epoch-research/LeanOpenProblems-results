import Submission.DenseSelector
import Submission.DenseCapacities
import Submission.ThickAPI

/-! # Dense routing and edge reserves at the scale used by the thick flush -/

namespace E184.Thick

open DenseCapacities

open scoped Classical in
/-- Choose one helper coloring for all clusters and thick edge sets. The selector gives
`7 * W.card` reserve edges per color in each set; the thick flush needs only `6 * W.card`. -/
theorem choose_dense_fixed {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (W : Nodes) (v : ι → Nodes) (en : ι → Edges) (M : τ → Edges) (b h : ℕ)
    (hb : 4096 ≤ b) (hlo : b ^ 1000 ≤ W.card) (hhi : W.card ≤ b ^ 1001) (hh : b ^ 997 ≤ h)
    (hk : Fintype.card ι ≤ b ^ 3) (hj : Fintype.card τ ≤ b ^ 6)
    (hv : ∀ i, v i ⊆ W) (hg : ∀ i, IsGraph (v i) (en i)) (hexp : ∀ i, Expand (v i) (en i) h)
    (hn : ∀ i, 2 ≤ (v i).card) (hM : ∀ j, IsGraph W (M j))
    (hthick : ∀ j, W.card * b ^ 30 < (M j).card) :
    ∃ (χ : ℕ → Fin 3) (U : τ → Edges),
      (∀ j, U j ⊆ M j ∧ (U j).card = 500 * W.card ∧
        (∀ x ∈ W, (nbrs W (U j) x).card ≤ b ^ 975) ∧
        ∀ c, 6 * W.card ≤ ((U j).filter (fun q => ∀ x ∈ q, χ x = c)).card) ∧
      ∀ i c, Routes (v i) (en i) (col (v i) χ c) (b ^ 984) (W.card / (b ^ 990 + 1) + 6) := by
  obtain ⟨h4, hm, hH, _⟩ := basic_bounds hb hh
  obtain ⟨χ, U, hU, hroutes⟩ := choose_dense_routes W v en M
    (w := W.card) (m := m b) (H := H b) (t := t b) (l := l b)
    (need := need W.card) (trim := trim W.card) le_rfl hv hg hexp hn hM
    h4 hm (rank_budget hb hhi hh) (dense_tolerance hb) hH
    (fun j => (pair_reserve hb hlo hhi).trans (hthick j)) (matching_budget hb hlo)
    (dense_probability hb hhi hk hj)
  refine ⟨χ, U, ?_, hroutes⟩
  intro j
  obtain ⟨hsub, hcard, hdeg, hmono⟩ := hU j
  refine ⟨hsub, hcard, hdeg, fun c => ?_⟩
  calc
    6 * W.card ≤ need W.card := Nat.mul_le_mul_right _ (by decide : 6 ≤ 7)
    _ ≤ _ := by simpa only [monochromeEdges, Sym2.mem_toFinset] using hmono c

end E184.Thick
