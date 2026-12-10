import Submission.ApexHeavyLaw
import Submission.ApexRaw
import Submission.ApexCleanStage

/-! # Uniformly abundant clean paths

Starting with all oriented simple paths, impose the endpoint-fiber bounds in
order of increasing segment length. All thresholds, including the eventual
degree threshold, precede the quantifier over host graphs.
-/

open SimpleGraph Fintype Finset

namespace Erdos571.ApexPaths

private def CleanAt {W : Type} (H : SimpleGraph W) (K m h : ℕ) : Prop :=
  ∃ F D₀ L : ℕ, 1 ≤ F ∧ 1 ≤ L ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D₀ ≤ d → H.Free G →
    (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → ∃ P : Finset (Seq V m),
      (∀ p ∈ P, MapPath G m p) ∧ GoodSegs P h F ∧ Fintype.card V * d^m ≤ L*P.card

private lemma clean_at_one {W : Type} (H : SimpleGraph W) (K m : ℕ) : CleanAt H K m 1 := by
  refine ⟨1, 2*m, 2^m, le_rfl, Nat.succ_le_of_lt (pow_pos (by decide) m), ?_⟩
  intro V _ _ G _ d hd _ hmin _
  classical
  refine ⟨_, ?_, ?_, mapPath_count_lower G m d hmin hd⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro l hl₁ hl₂ i hi x y
    obtain rfl : l = 1 := by omega
    exact endsCount_one_le _ _ _

private lemma clean_at_succ {W : Type} (H : SimpleGraph W) {j K m h : ℕ} (hK : 1 ≤ K)
    (heavy : HeavyLaw H j K) (hh : 1 ≤ h) (hj : h+1 ≤ j) (hm : h+1 ≤ m)
    (ih : CleanAt H K m h) : CleanAt H K m (h+1) := by
  obtain ⟨F, D, L, hF, hL, prev⟩ := ih
  obtain ⟨T, E, hFT, next⟩ := Clean.upgrade_stage (F := F) (L := L) H heavy (by omega) hj hm hK
  refine ⟨T, max D E, 2*L, hF.trans hFT, by omega, ?_⟩
  intro V _ _ G _ d hd hfree hmin hmax
  obtain ⟨P, hv, hg, hp⟩ := prev G d ((le_max_left _ _).trans hd) hfree hmin hmax
  exact next G d ((le_max_right _ _).trans hd) hfree hmax P hv (by simpa using hg) hp

/-- Under the heavy law, every sufficiently high degree-scale host avoiding
`H` admits a large family of length-`j+2` paths, clean at every segment length
from `1` through `j`. The constants are uniform over all hosts. -/
theorem exists_clean_paths {W : Type} (H : SimpleGraph W) (j K : ℕ) (hj : 1 ≤ j)
    (hK : 1 ≤ K) (heavy : HeavyLaw H j K) :
    ∃ F D₀ L : ℕ, 1 ≤ F ∧ 1 ≤ L ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D₀ ≤ d → H.Free G →
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → ∃ P : Finset (Seq V (j+2)),
        (∀ p ∈ P, MapPath G (j+2) p) ∧ GoodSegs P j F ∧
          Fintype.card V * d^(j+2) ≤ L*P.card := by
  suffices stages : ∀ h, 1 ≤ h → h ≤ j → CleanAt H K (j+2) h from stages j hj le_rfl
  intro h hh
  induction h, hh using Nat.le_induction with
  | base => exact fun _ ↦ clean_at_one H K (j+2)
  | succ h hh ih =>
    intro hj'
    exact clean_at_succ H hK heavy hh hj' (by omega) (ih (by omega))

end Erdos571.ApexPaths
