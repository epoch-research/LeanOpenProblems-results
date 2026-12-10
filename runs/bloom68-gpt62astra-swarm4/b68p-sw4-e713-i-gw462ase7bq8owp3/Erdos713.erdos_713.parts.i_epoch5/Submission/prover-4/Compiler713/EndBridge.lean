import Submission.Compiler713.RobustCapture
import Submission.Compiler713.FiniteCor
import Submission.ClusterUniform

/-! Uniform end data for the bare compiler. -/
open SimpleGraph E713.Cluster
namespace Compiler713.Bare
universe v

theorem end_data_uniform_of_degrees (D : ℝ) (hD : 0 < D) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      S.Free G → N ≤ Fintype.card V →
      (∀ u, (G.degree u : ℝ) ≤ D * Real.sqrt (nV V)) →
      (∀ u, 15 * nV V ≤ (G.degree u : ℝ)^2) →
      10^125 ≤ (2 : ℕ)^k → EndOrder (nV V) k →
      (1 - endTau) * nV V * Real.sqrt (28 * nV V) ≤ volume G →
      ∃ m : ℕ, EndData G (Robust G 57 K₀) m k := by
  classical
  let P {V : Type v} [Fintype V] (G : SimpleGraph V) : Prop :=
    S.Free G ∧ ∀ [DecidableRel G.Adj],
      (∀ u, (G.degree u : ℝ) ≤ D * Real.sqrt (nV V)) ∧ (∀ u, 15 * nV V ≤ (G.degree u : ℝ)^2)
  let rel {V : Type v} (G : SimpleGraph V) := Robust G 57 K₀
  have capt : HaveCapture @P @rel := by
    intro ε hε
    obtain ⟨L, N, H⟩ := robust_capture_all.{v} 57 K₀ D 1 ε hD (by norm_num) hε
    refine ⟨L, N, ?_⟩
    intro V _ G hg hn
    obtain ⟨J, hL, hJ, hf⟩ := H G hg.1 hn hg.2.1 (by norm_num; exact hg.2.2)
    refine ⟨J, ∅, hL, ?_, ?_, fun _ _ _ _ h => hJ h⟩
    · rw [failMass_eq_cast_sum_inter G]; exact hf
    · simpa using mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have tail : HaveTail @P := by
    intro ε hε
    obtain ⟨R, N, H⟩ := pinned_tail_uniform.{v} D ε hD hε
    refine ⟨R, N, ?_⟩
    intro V _ G hg hn
    rw [failMass_eq_cast_sum_inter G]
    exact H G hg.1 hn hg.2.1
  have high : HaveCap @P := cap_of_capture @P @rel D hD.le (fun _ _ h => h.2.1) tail capt (by
    intro V _ G hg F hF hpair
    by_contra! hc
    exact hg.1 (contains_of_fibre G F (E713.Cluster.common G F) hF.ge (by omega)
      (fun a ha c hc => (E713.Cluster.mem_common G F c).mp hc a ha)
      (fun _ ha _ hb hne => hpair ha hb hne)))
  obtain ⟨N, H⟩ := end_of_uniform @P @rel capt high
  refine ⟨N, ?_⟩
  intro V _ G dG k free hn upper lower hk hord peak
  apply H G k ?_ hn hk hord peak
  refine ⟨free, ?_⟩
  intro dG'
  cases Subsingleton.elim dG' dG
  exact ⟨upper, lower⟩

end Compiler713.Bare
