import Submission.CFSReservoir
import Submission.CFSClosure21
import Submission.CFSPacking
import Submission.SparseCutPartition21

/-!
# Local CFS approximation on an actual expander

This module composes the constructed robust reservoir with the unconditional
balanced-path closure theorem.  No sampling, routing, or packing oracle remains
in the local approximation: the only graph hypothesis is cut expansion.
-/

namespace CFSLocalApproximation24

open SimpleGraph

universe u

variable {V : Type u} [Fintype V]

open Classical in
/-- The two robust-router interfaces refer to exactly the same physical paths
and deleted edges.  In particular, reservoir-internal deletion and the fact
that every path edge touches the reservoir are preserved. -/
theorem router_of_robustReservoir {G : SimpleGraph V} {U : Finset V} {L B : ℕ}
    (h : CFS.RobustReservoir G U L 4 B) :
    CFSClosure21.Router (G := G) U L B := by
  classical
  intro x y hx hy hxy W E hWU hW hEG hEU hE
  have hEU' : CFS.InternalEdges E U := by
    intro e he v hv
    exact hEU e he (by simpa using hv)
  obtain ⟨p, hp, htwo, hlen, hsupp, havoid, htouch⟩ :=
    h W E hWU hW hEG hEU' hE x y hx hy hxy
  have hint : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ U := by
    intro z hz hzx hzy
    exact ((hsupp z hz).resolve_left hzx |>.resolve_left hzy).1
  have ht : ∀ a b, s(a, b) ∈ p.edges → a ∈ U ∨ b ∈ U := by
    intro a b hab
    obtain ⟨v, hv, hvU⟩ := htouch _ hab
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inl hvU
    · exact Or.inr hvU
  refine ⟨CFSClosure21.UPath.ofWalk p hp hlen hx hy hxy hint ht, ?_, ?_⟩
  · intro z hz hzx hzy
    exact ((hsupp z hz).resolve_left hzx |>.resolve_left hzy).2
  · apply Finset.disjoint_left.mpr
    intro e hep heE
    exact havoid e (CFSClosure21.mem_pathEdges p e |>.mp hep) heE

open Classical in
/-- An actual expanding graph has a cycle packing of at most its order,
leaving at most `2*n^2/m` original edges.  The integer residual inequality is
kept as well, so callers need not reproduce any division arithmetic. -/
theorem exists_packing_of_cutExpansion (G : SimpleGraph V) (m : ℕ)
    (hm : 4 ≤ m) (hn : Fintype.card V ≤ m ^ 9)
    (hexp : CFS.CutExpansion G (8 * m ^ 8)) :
    ∃ P : CFSApproximation.Packing G,
      P.pieces.card ≤ Fintype.card V ∧
      m * P.residual.edgeFinset.card ≤ 2 * Fintype.card V ^ 2 ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        2 * (Fintype.card V : ℝ) ^ 2 / (m : ℝ) := by
  classical
  obtain ⟨U, hU, hrobust⟩ := CFS.exists_robust_reservoir G m hm hn hexp
  obtain ⟨R, D, hRG, hgood, hpair, hdisj, hcover, hD, _, hR⟩ :=
    CFSClosure21.exists_cycle_packing_of_router G U (m ^ 2 + 2)
      (router_of_robustReservoir hrobust)
  let P : CFSApproximation.Packing G :=
    { residual := R
      residual_le := hRG
      pieces := D
      good := by
        intro H hH
        obtain ⟨hconn, hreg⟩ := hgood H hH
        refine Or.inl ⟨hconn, ?_⟩
        intro v
        have hv := hreg v
        simp only [← SimpleGraph.card_neighborSet_eq_degree,
          Set.fintypeCard_eq_ncard] at hv ⊢
        exact hv
      pairwise := hpair
      disjoint := hdisj
      cover := hcover }
  have hnat : m * R.edgeFinset.card ≤ 2 * Fintype.card V ^ 2 := by
    calc
      m * R.edgeFinset.card ≤ m * (U.card * Fintype.card V) :=
        Nat.mul_le_mul_left m hR
      _ = (m * U.card) * Fintype.card V := by ring
      _ ≤ (2 * Fintype.card V) * Fintype.card V :=
        Nat.mul_le_mul_right _ hU
      _ = 2 * Fintype.card V ^ 2 := by ring
  refine ⟨P, hD, hnat, ?_⟩
  change (R.edgeFinset.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 / (m : ℝ)
  apply (le_div_iff₀ (show (0 : ℝ) < m by exact_mod_cast (by omega : 0 < m))).mpr
  have hr : (m : ℝ) * R.edgeFinset.card ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hnat
  simpa only [mul_comm] using hr

open Classical in
/-- The sparse-cut partition's real-valued expansion on the full vertex set
implies precisely the natural-valued cut expansion used by the reservoir. -/
theorem cutExpansion_of_expands_univ (G : SimpleGraph V) {s : ℕ}
    (h : SparseCutPartition21.Expands G (s : ℝ) Finset.univ) :
    CFS.CutExpansion G s := by
  classical
  intro X hX
  have hh := h X (Finset.subset_univ _) (by simpa using hX)
  have hs : Finset.univ \ X = Xᶜ := by ext x; simp
  rw [hs] at hh
  exact_mod_cast hh

open Classical in
/-- The graph-facing local hypothesis required by the outer sparse-cut gluing
step, using one common integer parameter across all induced blocks. -/
theorem exists_packing_of_expands (G : SimpleGraph V) (m : ℕ)
    (hm : 4 ≤ m) (hn : Fintype.card V ≤ m ^ 9)
    (hexp : SparseCutPartition21.Expands G (8 * (m : ℝ) ^ 8) Finset.univ) :
    ∃ P : CFSApproximation.Packing G,
      (P.pieces.card : ℝ) ≤ (Fintype.card V : ℝ) ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        2 * (Fintype.card V : ℝ) ^ 2 / (m : ℝ) := by
  classical
  have hexp' : CFS.CutExpansion G (8 * m ^ 8) :=
    cutExpansion_of_expands_univ G (by simpa only [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] using hexp)
  obtain ⟨P, hP, _, hR⟩ := exists_packing_of_cutExpansion G m hm hn hexp'
  exact ⟨P, by exact_mod_cast hP, hR⟩

end CFSLocalApproximation24
