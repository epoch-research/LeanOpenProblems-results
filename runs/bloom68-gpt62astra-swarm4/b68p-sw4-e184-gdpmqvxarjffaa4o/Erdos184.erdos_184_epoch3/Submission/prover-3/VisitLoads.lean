import Submission.VisitDef

/-! # Terminal counts for visits along cluster words -/

namespace Erdos184

open Finset SimpleGraph

variable {V K : Type*} {G : SimpleGraph V} {cl : V → K} {col : V → Cell} {n : ℕ}
  {F : MonoFamily G col n} {W : FamilyWord F cl}

/-- Both terminals of a visit lie in the cluster named by its letter. -/
theorem visit_clusters (B : FamilyBridge F W) (p : Fin n × Bool → V)
    (hcl : ∀ z, cl (p z) = cl (EndPort F z)) (z : Visit W) :
    cl (entry B p z) = (W z.1).word z.2 ∧ cl (exitPt B p z) = (W z.1).word z.2 := by
  rcases z with ⟨i, r⟩
  constructor
  · induction r using Fin.cases with
    | zero =>
      rw [entry_first]
      exact (hcl (i, false)).trans (W i).left.symm
    | succ j => simpa only [entry_succ] using (B i j).cv
  · induction r using Fin.lastCases with
    | last =>
      rw [exit_last]
      exact (hcl (i, true)).trans (W i).right.symm
    | cast j => simpa only [exit_castSucc] using (B i j).cu

/-- Both terminals of a visit have the half opposite to that of the original path. -/
theorem visit_halves (B : FamilyBridge F W) (p : Fin n × Bool → V)
    (hcol : ∀ z, col (p z) = spokeCell (col (EndPort F z))) (z : Visit W) :
    (col (entry B p z)).1 = !(col (F.p z.1).src).1 ∧
      (col (exitPt B p z)).1 = !(col (F.p z.1).src).1 := by
  rcases z with ⟨i, r⟩
  constructor
  · induction r using Fin.cases with
    | zero => simpa [spokeCell, EndPort] using congrArg Prod.fst (hcol (i, false))
    | succ j => simpa only [entry_succ] using (B i j).hv
  · induction r using Fin.lastCases with
    | last =>
      rw [exit_last]
      exact (congrArg Prod.fst (hcol (i, true))).trans
        (congrArg (fun c : Cell ↦ !c.1) (F.mono i _ (F.p i).walk.end_mem_support))
    | cast j => simpa only [exit_castSucc] using (B i j).hu

/-- A single word visits at most `card K` clusters, since it has no repeated letters. -/
theorem visit_card_le [Fintype K] (W : FamilyWord F cl) :
    Fintype.card (Visit W) ≤ n * Fintype.card K := by
  calc
    Fintype.card (Visit W) = ∑ i, Fintype.card (Fin ((W i).len + 1)) := Fintype.card_sigma
    _ ≤ ∑ _i : Fin n, Fintype.card K :=
      sum_le_sum fun i _ ↦ Fintype.card_le_of_injective _ (W i).inj
    _ = n * Fintype.card K := by simp

open scoped Classical in
/-- Exact accounting at a vertex. The first entry and the last exit charge the two
proxy ports. All other terminals charge jumps; the two ends of a jump are distinct,
so a fixed vertex is counted at most once by that jump. -/
theorem visit_load_eq (B : FamilyBridge F W) (p : Fin n × Bool → V) (v : V) :
    (univ.filter fun z : Visit W ↦ entry B p z = v).card +
      (univ.filter fun z : Visit W ↦ exitPt B p z = v).card =
    (univ.filter fun z ↦ p z = v).card +
      (univ.filter fun ij : Jump W ↦ v ∈ (B ij.1 ij.2).edge).card := by
  classical
  let c (x : V) : ℕ := if x = v then 1 else 0
  have ends (i : Fin n) (j : Fin (W i).len) : c (B i j).v + c (B i j).u =
      if v ∈ (B i j).edge then 1 else 0 := by
    have hne := (B i j).adj.ne
    simp only [c, Bridge.edge, Sym2.mem_iff]
    grind
  have count (i : Fin n) :
      (∑ j, c (entry B p ⟨i, j⟩)) + (∑ j, c (exitPt B p ⟨i, j⟩)) =
        (∑ b, c (p (i, b))) + ∑ j, (if v ∈ (B i j).edge then 1 else 0) := by
    rw [Fin.sum_univ_succ (fun j ↦ c (entry B p ⟨i, j⟩)),
      Fin.sum_univ_castSucc (fun j ↦ c (exitPt B p ⟨i, j⟩)), Fintype.sum_bool]
    simp only [entry_first, entry_succ, exit_last, exit_castSucc, ← ends, sum_add_distrib]
    ac_rfl
  simpa only [card_filter, Fintype.sum_sigma, Fintype.sum_prod_type, sum_add_distrib, c]
    using (sum_congr rfl (fun i (_ : i ∈ univ) ↦ count i))

/-- A member of any of the supplied edge sets belongs to the combined supply. -/
theorem mem_allSupply_of_mem [Fintype K] {S : Bool → Sym2 K → Finset (Sym2 V)}
    {b : Bool} {k : Sym2 K} {e : Sym2 V} (he : e ∈ S b k) : e ∈ allSupply S := by
  classical
  exact mem_biUnion.mpr ⟨b, mem_univ _, mem_biUnion.mpr ⟨k, mem_univ _, he⟩⟩

open scoped Classical in
/-- Port capacity plus supply incidence capacity bounds the combined terminal load. -/
theorem visit_load_le [Fintype K] (B : FamilyBridge F W) (p : Fin n × Bool → V)
    (S : Bool → Sym2 K → Finset (Sym2 V)) {P L : ℕ}
    (hproxy : ∀ v, (univ.filter fun z ↦ p z = v).card ≤ P)
    (hmem : ∀ i j, (B i j).edge ∈ S (!(col (F.p i).src).1) ((W i).jump j))
    (hedgeInj : Function.Injective fun ij : Jump W ↦ (B ij.1 ij.2).edge)
    (hsup : ∀ v, ((allSupply S).filter fun e ↦ v ∈ e).card ≤ L) (v : V) :
    (univ.filter fun z : Visit W ↦ entry B p z = v).card +
      (univ.filter fun z : Visit W ↦ exitPt B p z = v).card ≤ P + L := by
  classical
  rw [visit_load_eq]
  refine add_le_add (hproxy v) (le_trans ?_ (hsup v))
  apply card_le_card_of_injOn (fun ij : Jump W ↦ (B ij.1 ij.2).edge) ?_ hedgeInj.injOn
  intro ij hij
  exact mem_filter.mpr ⟨mem_allSupply_of_mem (hmem ij.1 ij.2), (mem_filter.mp hij).2⟩

open scoped Classical in
/-- The entry and exit at every visit are valid same-cluster, opposite-half terminals.
There are at most `n * card K` such visits, with combined terminal load at most `P + L`. -/
theorem visit_bounds [Fintype K] (G : SimpleGraph V) (cl : V → K) (col : V → Cell)
    {n : ℕ} (F : MonoFamily G col n) (W : FamilyWord F cl) (B : FamilyBridge F W)
    (p : Fin n × Bool → V) (S : Bool → Sym2 K → Finset (Sym2 V)) {P L : ℕ}
    (hcl : ∀ z, cl (p z) = cl (EndPort F z))
    (hcol : ∀ z, col (p z) = spokeCell (col (EndPort F z)))
    (hproxy : ∀ v, (univ.filter fun z ↦ p z = v).card ≤ P)
    (hmem : ∀ i j, (B i j).edge ∈ S (!(col (F.p i).src).1) ((W i).jump j))
    (hedgeInj : Function.Injective fun ij : Jump W ↦ (B ij.1 ij.2).edge)
    (hsup : ∀ v, ((allSupply S).filter fun e ↦ v ∈ e).card ≤ L) :
    (∀ z : Visit W, cl (entry B p z) = (W z.1).word z.2 ∧
      cl (exitPt B p z) = (W z.1).word z.2) ∧
    (∀ z : Visit W, (col (entry B p z)).1 = !(col (F.p z.1).src).1 ∧
      (col (exitPt B p z)).1 = !(col (F.p z.1).src).1) ∧
    Fintype.card (Visit W) ≤ n * Fintype.card K ∧
    ∀ v, (univ.filter fun z : Visit W ↦ entry B p z = v).card +
      (univ.filter fun z : Visit W ↦ exitPt B p z = v).card ≤ P + L :=
  ⟨visit_clusters B p hcl, visit_halves B p hcol, visit_card_le W,
    visit_load_le B p S hproxy hmem hedgeInj hsup⟩

end Erdos184
