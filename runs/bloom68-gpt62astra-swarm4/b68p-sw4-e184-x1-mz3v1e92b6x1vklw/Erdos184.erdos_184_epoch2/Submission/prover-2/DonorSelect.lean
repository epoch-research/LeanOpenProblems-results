import Submission.DonorMinority

/-! # Retirement donors by capped tables and deterministic selection

`exists_ports` is the graph-order interface. `exists_ports_of_size` also works with
an independent scale `n`: the proof only needs its explicit numerical inequalities.
-/

namespace Erdos184.DonorSelect
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Choose a large minority together with enough reserved edges of each non-diagonal
label pair. Only membership in the block of the *given* label is needed, so this
version does not require the blocks to cover `V` or even to be disjoint. -/
theorem exists_ports_of_size (G : SimpleGraph V) (D : I → Finset V) (label : V → I)
    (R sel : Finset V) {L n : ℕ} (hL : 10000 ≤ L)
    (helig : ∀ v ∈ sel, v ∈ D (label v) ∧ v ∉ R)
    (hlo : L^10000 ≤ n) (hhi : n ≤ L^10001) (hI : Fintype.card I ≤ L^4)
    (hsel : n ≤ 16 * sel.card) :
    ∃ A ⊆ sel, sel.card ≤ 32 * A.card ∧ Nonempty (Retire.Ports G D label A R (4*n) (L^7000)) := by
  classical
  let T (q : Sym2 I) := G.edgeFinset.filter fun e ↦ e.map label = q ∧ ¬q.IsDiag ∧
    ∀ x ∈ e, x ∈ D (label x) ∧ x ∉ R
  have memT {q : Sym2 I} {e : Sym2 V} : e ∈ T q ↔ e ∈ G.edgeSet ∧
      e.map label = q ∧ ¬q.IsDiag ∧ ∀ x ∈ e, x ∈ D (label x) ∧ x ∉ R := by
    simp only [T, mem_filter, SimpleGraph.mem_edgeFinset]
  let tab (q : Sym2 I) := capped (T q) (8*n) (L^5100)
  let F (q : Sym2 I) := (tab q).edges
  have hQ : Fintype.card (Sym2 I) ≤ L^8 := calc
    _ ≤ Fintype.card (I × I) := Fintype.card_le_of_surjective _ Sym2.mk_surjective
    _ = Fintype.card I * Fintype.card I := Fintype.card_prod ..
    _ ≤ L^4 * L^4 := Nat.mul_le_mul hI hI
    _ = L^8 := (pow_add L 4 4).symm
  obtain ⟨A,hA,hcard,hfresh,htouch⟩ :=
    select_tables sel F hL hlo hhi hQ hsel (fun q ↦ (tab q).size)
  let pool (q : Sym2 I) := F q \ touched (F q) A
  have hpool (q : Sym2 I) : pool q ⊆ F q := sdiff_subset
  refine ⟨A,hA,hcard,⟨{ pool := pool, cap := ?_, spec := ?_, load := ?_ }⟩⟩
  · intro q hq
    have hcons : (F q).card ≤ (pool q).card + (touched (F q) A).card := card_le_card_sdiff_add_card
    have hthin := htouch q
    by_cases hn : (F q).card < 8*n
    · -- Below the size cap, every demanded edge has unsaturated ends and was stored.
      have hsub : Retire.fiber G A label q ⊆ touched (F q) A := by
        intro e he
        simp only [Retire.fiber, mem_filter, SimpleGraph.mem_edgeFinset] at he
        obtain ⟨heg, hall, heq⟩ := he
        have heT : e ∈ T q := memT.mpr ⟨heg,heq,hq,fun x hx ↦ helig x (hA (hall x hx))⟩
        have heF : e ∈ F q := (tab q).covers e heT hn (fun x hx ↦ hfresh q x (hall x hx))
        have hx := Sym2.out_fst_mem e
        exact mem_touched.mpr ⟨_, hall _ hx, heF, hx⟩
      exact (min_le_right _ _).trans ((card_le_card hsub).trans (by omega))
    · -- Full tables retain at least 13/16 of 8*n, irrespective of fiber size.
      exact (min_le_left _ _).trans (by omega)
  · intro q e he
    obtain ⟨heF,hfree⟩ := mem_sdiff.mp he
    obtain ⟨heg,heq,_,hloc⟩ := memT.mp ((tab q).sub heF)
    exact ⟨heg,heq,fun x hx ↦ ⟨fun ha ↦ hfree (mem_touched.mpr ⟨x,ha,heF,hx⟩),
      (hloc x hx).2, (hloc x hx).1⟩⟩
  · intro x
    apply (degree_union_le pool x (h := L^5100) ?_).trans
    · calc
        Fintype.card (Sym2 I) * L^5100 ≤ L^8 * L^5100 := Nat.mul_le_mul_right _ hQ
        _ = L^(8+5100) := (pow_add L _ _).symm
        _ ≤ L^7000 := pow_le_pow_right₀ (by omega : 1 ≤ L) (by decide)
    · intro q
      exact (card_le_card (filter_subset_filter (fun e ↦ x ∈ e) (hpool q))).trans ((tab q).bound x)

/-- Capped-table donor selection on disjoint labeled blocks at graph order `Fintype.card V`. -/
theorem exists_ports (G : SimpleGraph V) (L : ℕ) (hL : 10000 ≤ L)
    (D : I → Finset V) (_hD : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (label : V → I) (_hlabel : ∀ i v, v ∈ D i → label v = i) (R sel : Finset V)
    (helig : ∀ v ∈ sel, v ∈ D (label v) ∧ v ∉ R)
    (hlo : L^10000 ≤ Fintype.card V) (hhi : Fintype.card V ≤ L^10001)
    (hI : Fintype.card I ≤ L^4) (hsel : Fintype.card V ≤ 16 * sel.card) :
    ∃ A ⊆ sel, sel.card ≤ 32 * A.card ∧
      Nonempty (Retire.Ports G D label A R (4 * Fintype.card V) (L^7000)) :=
  exists_ports_of_size G D label R sel hL helig hlo hhi hI hsel

end Erdos184.DonorSelect
