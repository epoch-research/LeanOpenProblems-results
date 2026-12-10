import Submission.HNRadial.LocalIntegral
import Submission.HNRadial.RadialLift
/-! Adapter for LocalIntegral.Λ (peer f-24). -/
noncomputable section
open MeasureTheory Set LocalIntegral
namespace HN508Lift

def pack (f : ℝ → ℝ) (h : Good f) : LocalFun := by
  refine ⟨f, ⟨?_,?_⟩⟩
  · simpa [EuclideanMean.Bound, Real.norm_eq_abs] using h.1
  · obtain ⟨R,hR⟩ := h.2
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    intro x hx; exact abs_le.mp (not_lt.mp (fun h => hx (hR x h)))

def lam (f : ℝ → ℝ) := open Classical in if h : Good f then Λ (pack f h) else 0
lemma lam_good {f : ℝ → ℝ} (h : Good f) : lam f = Λ (pack f h) := dif_pos h

def localInt : LocInt where
  val := lam
  add := fun f g hf hg => by
    rw [lam_good (hf.add hg),lam_good hf,lam_good hg]
    exact Λ.map_add (pack f hf) (pack g hg)
  mul := fun a f hf => by
    have ha : Good (fun t => a * f t) := hf.smul a
    rw [lam_good ha,lam_good hf]
    exact Λ.map_smul a (pack f hf)
  nonneg := fun _ hf hn => (lam_good hf).symm ▸ Λ_nonneg (f := pack _ hf) hn
  shift := fun s f hf => by rw [lam_good (hf.shift s),lam_good hf]; exact Λ_shift s (pack f hf)

theorem localInt_agrees : Agrees localInt := fun f hc hK => by
  change lam f = _
  rw [lam_good (Good.ofCompact hc hK)]
  exact Λ_eq_integral_of_continuous _ hc

#print axioms localInt_agrees
end HN508Lift
