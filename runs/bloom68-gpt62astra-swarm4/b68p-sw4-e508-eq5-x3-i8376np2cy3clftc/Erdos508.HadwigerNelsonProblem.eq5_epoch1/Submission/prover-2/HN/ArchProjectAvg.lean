import Submission.HN.BochnerO0

open MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace HNFormal.O0

/-- Entry `j` of row `n` is the algebraic site with real displacement `(j+1)/n²`. -/
def triSite (x : K) (n : ℕ) (j : Fin n) : K := x + ((j.val+1 : ℕ) : K) / (n:K)^2

lemma triSite_eq_rat (x : K) (n : ℕ) (j : Fin n) :
    triSite x n j = x + (((((j.val+1 : ℕ):ℚ) / (n:ℚ)^2) : ℚ) : K) := by simp [triSite]

def triAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (f : K → E) (x : K) (n : ℕ) : E :=
  (n:ℝ)⁻¹ • ∑ j : Fin n, f (triSite x n j)

variable {k : ℕ} (ν : Measure (Coloring k)) [IsFiniteMeasure ν]

def avgReal (i : Fin k) (x : K) : ℕ → Lp ℝ 2 ν := triAvg (siteVector ℝ ν i) x

def avgSite (i : Fin k) (x : K) : ℕ → Lp ℂ 2 ν := triAvg (siteVector ℂ ν i) x

lemma siteCast (i : Fin k) (x : K) :
    (Complex.ofRealCLM.compLpL 2 ν) (siteVector ℝ ν i x) = siteVector ℂ ν i x := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := ν) (siteVector ℝ ν i x),
    siteVector_ae ℝ ν i x, siteVector_ae ℂ ν i x] with d hd hr hc
  rw [hd, hr, hc]; split <;> simp

lemma avgCast (i : Fin k) (x : K) (n : ℕ) :
    (Complex.ofRealCLM.compLpL 2 ν) (avgReal ν i x n) = avgSite ν i x n := by
  simp only [avgReal, avgSite, triAvg, map_smul, map_sum, siteCast]

end HNFormal.O0
