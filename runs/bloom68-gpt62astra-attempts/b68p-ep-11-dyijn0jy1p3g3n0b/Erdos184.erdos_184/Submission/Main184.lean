import Submission.EngineDefs
import Submission.Trim184
import Submission.Main184Allocate
import Submission.Main184Accounts

/-! # Preparing the main graph at scale `s ≥ 2`

Trim the main graph at the union of the cores and seal each retained path
using fresh channels. Only the selected footprints enter the edge ledger;
the trimmed, finished pieces are passed through unchanged.
-/

namespace EG184.Routing

universe u v

set_option exponentiation.threshold 1001 in
private theorem main_load_budget {s t : ℕ} (hs : 2 ≤ s) (ht : t ≤ s^2) :
    s^778 + 2 * s^778 * t^2 ≤ s^790 := by
  have hport : 2 * s^778 * t^2 ≤ s^783 := calc
    _ ≤ s^1 * s^778 * (s^2)^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by simpa using hs))
      (Nat.pow_le_pow_left ht 2)
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]
  calc
    _ ≤ s^783 + s^783 := Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by decide)) hport
    _ = 2 * s^783 := (two_mul _).symm
    _ ≤ s^1 * s^783 := Nat.mul_le_mul_right _ (by simpa using hs)
    _ = s^784 := (pow_add s 1 783).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- The trimmed main paths give ready jobs with the prescribed size and
terminal budgets. No assumptions on the internal pools `H` are needed. -/
theorem main_stage_of_large {s : ℕ} (hs : 2 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (B : Batch I V) (bad : Finset V) (lab : V → Label)
    (hlo : s^1000 ≤ U.card) (hhi : U.card ≤ s^1001) (hI : Fintype.card I ≤ s^2)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hCU : ∀ i, C i ⊆ U)
    (hE : proper E) (hEU : supported E U) (pack : Packed C E U B bad s) (ports : Ports B lab U.card) :
    MainStage U E C H B bad lab s := by
  classical
  let F := mainNet E C H B bad
  have inc : F ⊆ incident E (scope C) := Finset.sdiff_subset
  have sub : F ⊆ E := inc.trans (Finset.filter_subset ..)
  have touch (e : Sym2 V) (he : e ∈ F) : ∃ x ∈ e, x ∈ scope C := (Finset.mem_filter.mp (inc he)).2
  have hSU : scope C ⊆ U := Finset.biUnion_subset.mpr fun i _ ↦ hCU i
  obtain ⟨P, G, ledger, valid, nP, pathLoad, hg, ng⟩ := exists_trimmed_paths F U (scope C) lab s
    hs hlo hhi (fun e he ↦ hE e (sub he)) (fun e he ↦ hEU e (sub he)) hSU touch
  obtain ⟨J, A, acc⟩ := MainPaths.allocate hs hlo hI hd pack ports P valid nP
  obtain ⟨X, hXB, hX⟩ := MainPaths.collect hd pack A acc.packed
  refine ⟨J, G, X, hXB, ?_, acc.ready, acc.size.le.trans nP, ?_, hg, ng⟩
  · change labor J + wordSum G = F.val + X.val
    rw [acc.edges, hX, ← ledger]; ac_rfl
  · intro v
    have h := Multiset.count_le_of_le v acc.tips
    rw [Multiset.count_add] at h
    exact h.trans ((Nat.add_le_add (pathLoad v) (MainPaths.port_bound pack A acc.packed v)).trans
      (main_load_budget hs hI))

end EG184.Routing
