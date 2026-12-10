import Submission.Proof.F160BridgeInterfaces
import Submission.Proof.HighDegreeIsolation

/-! The only non-elementary existence assumption is the BYTE-IDENTICAL common
BoundedCleanNormalForm proposition. The explicit degree threshold is chosen
from t first, and the bounded hypothesis is then invoked with loss t/2. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open ActualContext TripleCore
namespace F160Bridge
noncomputable section

/-- Nonsharp isolation schedule: 4 times the proved 256*116^2 coefficient. -/
def degreeThreshold (t : ℝ) : ℝ := max 464 (13778944/t)

theorem degreeThreshold_pos (t : ℝ) : 0 < degreeThreshold t :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem degreeThreshold_cut {t : ℝ} (ht : 0 < t) :
    3444736 / degreeThreshold t ≤ t/4 :=
  HighDegree.degree_cut_window ht (le_max_right _ _)

/-- Density-free unrestricted approximation, CONDITIONAL on exactly the named
bounded normal form. Original high-degree vertices and all original isolates
remain on V. There is no density-window parameter depending on D. -/
theorem unrestricted_clean_form (hBF : BoundedCleanNormalForm)
    {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        N ≤ Fintype.card V → F160.graph.Free G →
        ∃ J B : SimpleGraph V, J ≤ G ∧ F160.graph.Free J ∧
          (G.edgeFinset.card : ℝ) - (J.edgeFinset.card : ℝ) ≤
            t * densityScale (Fintype.card V) ∧
          (∀ x, (J.degree x : ℝ) ≤ degreeThreshold t * Real.sqrt (Fintype.card V : ℝ)) ∧
          LocallyClustered J B ∧ RankBound J B 10 ∧ Density160.Clean J B ∧
          (ModelAudit.X J B : ℝ) ≤ t * (Fintype.card V : ℝ)^2 := by
  -- This choice, including its dependence on t, precedes hBF and the host.
  have hD : 0 < degreeThreshold t := degreeThreshold_pos t
  obtain ⟨N,hN,hbounded⟩ := hBF (degreeThreshold t) (t/2) t hD (by positivity) ht
  refine ⟨N,hN,?_⟩
  intro V inst G hNV hf
  have hn : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hNV
  let H := HighDegree.isolate G (HighDegree.highSet G (degreeThreshold t))
  obtain ⟨hHG,hfH,hdegreeH,_hisolated,hbillH⟩ :=
    HighDegree.isolate_high_degree G hf hD hn
  obtain ⟨J,B,hJH,hbillJ,hcl,hr,hclean,hX⟩ :=
    hbounded V H hNV hfH hdegreeH
  have hJG : J ≤ G := hJH.trans hHG
  have hS : 0 ≤ densityScale (Fintype.card V) := by rw [densityScale_eq]; positivity
  have hpaidH : (G.edgeFinset.card : ℝ) - H.edgeFinset.card ≤
      (t/4) * densityScale (Fintype.card V) := by
    calc
      _ ≤ (3444736 / degreeThreshold t) * (Fintype.card V : ℝ) *
          Real.sqrt (Fintype.card V : ℝ) := hbillH
      _ ≤ (t/4) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (degreeThreshold_cut ht) (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _)
      _ = _ := by rw [densityScale_eq]; ring
  have hpaidJ : (H.edgeFinset.card : ℝ) - J.edgeFinset.card ≤
      (t/2) * densityScale (Fintype.card V) := by
    simpa only [densityScale_eq, mul_assoc] using hbillJ
  refine ⟨J,B,hJG,HighDegree.free_mono hJG hf,?_,?_,hcl,hr,hclean,hX⟩
  · nlinarith only [hpaidH,hpaidJ,mul_nonneg ht.le hS]
  · intro x
    have hmono : (J.degree x : ℝ) ≤ H.degree x := by
      exact_mod_cast SimpleGraph.degree_le_of_le hJH (v := x)
    exact hmono.trans (hdegreeH x)

/-- A host-uniform finite cutoff for the final D/sqrt(n) correction. -/
theorem degree_ratio_cutoff {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → D / Real.sqrt (n : ℝ) ≤ t := by
  obtain ⟨N0,hN0⟩ := exists_nat_ge ((D/t)^2)
  refine ⟨max 1 N0, le_max_left _ _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hNn : (N0 : ℝ) ≤ n := by exact_mod_cast ((le_max_right 1 N0).trans hn)
  have hsq : (D/t)^2 ≤ (n : ℝ) := hN0.trans hNn
  have hratio : D/t ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) hn0.le).mpr hsq
  apply (div_le_iff₀ hs).mpr
  have h := (div_le_iff₀ ht).mp hratio
  nlinarith only [h]

end
end F160Bridge
