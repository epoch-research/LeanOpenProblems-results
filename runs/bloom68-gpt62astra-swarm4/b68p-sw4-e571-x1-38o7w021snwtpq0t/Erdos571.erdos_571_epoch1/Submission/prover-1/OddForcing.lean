import Submission.OddHostTower
import Submission.OddTables
import Submission.OddRoutes
import Submission.OddExact
import Submission.OddUnbuffer

/-! # Forcing the full anchored caterpillar in the odd-link, even-active case

This is the remaining parity branch: the least persistent path length can live on
just one of the two host shores. A paired transition, possibly buffered by a second
refinement, crosses the opposite spine node without needing richness on that shore. -/
namespace Erdos571.OddAcquire
open Filter SimpleGraph Finset

/-- Actual occurrence, in an original graph of the sequence, of the prescribed power.
No abundance on both shores and no preselected transition states are assumed. -/
theorem contains {n e m t j : ℕ} (he : n+1 ≤ e) (ht : 0<t) (S : HostSeq) (hb : S.Bounded)
    (hd : S.Dense) (hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop)
    (least : ∀ F : S.Ref, F.out.Active j ∧ ∀ l ∈ Ico 2 j, F.out.Inactive l)
    (hj : 2 ≤ j) (hjk : j ≤ m+1) (close : m+1 < 2*j) (hko : Odd (m+1)) (hje : Even j) :
    ∃ i, ((Pattern.ratCaterpillar he).anchored m).power t ⊑ S.G i := by
  obtain ⟨F,b,active⟩ := SP.exists_persistent_shore hd hb least
  have table (s : OddKernel.Split) (h : ℕ) (eq : j = s.extra+1+h) (hh : 0 < h) (T : F.out.Ref) :
      Nonempty (Tables T.out b s h j) := by
    obtain ⟨P,side⟩ := active T
    exact tables_of_clean P side ((F.comp T).val.bounded hb) ((F.comp T).val.tendsto_D hD) hj hje s h eq hh
  have lo : j < m+1 := by rcases hje with ⟨x,hx⟩; rcases hko with ⟨y,hy⟩; omega
  have chooseDy {kind s h r q} (eq : j = OddKernel.Split.extra s+1+h) (hh : 0 < h)
      (run : Routes kind s h j r q) (T : F.out.Ref) : Acquires kind T.out b j r q := by
    obtain ⟨tbl⟩ := table s h eq hh T
    exact acquires_of_tables tbl ((F.comp T).val.tendsto_D hD) run
  suffices ∃ i, ((Pattern.ratCaterpillar he).anchored m).power t ⊑ F.out.G i by
    obtain ⟨i,hi⟩ := this
    exact ⟨F.val.index i,hi.mono_right (F.val.le i)⟩
  apply contains_of_acquires he ht hjk F.out F.dense (F.val.tendsto_n hn) (F.val.tendsto_D hD) b
  all_goals
    by_cases short : m+1 ≤ 2*j-3
  · exact chooseDy (by simp [OddKernel.Split.extra]; omega) (by omega) (naked_routes (e-n) lo short)
  · have mid : (m+1)-j = j-1 := by rcases hko with ⟨y,ey⟩; omega
    rw [mid]
    exact chooseDy (by simp [OddKernel.Split.extra]; omega) (by omega) (critical_naked_routes (e-n) hj)
  · exact chooseDy (by simp [OddKernel.Split.extra]; omega) (by omega) (pair_routes (e-n) lo short)
  · have mid : (m+1)-j = j-1 := by rcases hko with ⟨y,ey⟩; omega
    rw [mid]
    intro T
    apply acquires_pair_of_buffer (by omega)
    · exact chooseDy (by simp [OddKernel.Split.extra]; omega) (by omega) (exact_routes hj) T
    · intro Z
      exact chooseDy (by simp [OddKernel.Split.extra]; omega) (by omega) (buffer_routes (e-n) hj) (T.comp Z)

end Erdos571.OddAcquire
