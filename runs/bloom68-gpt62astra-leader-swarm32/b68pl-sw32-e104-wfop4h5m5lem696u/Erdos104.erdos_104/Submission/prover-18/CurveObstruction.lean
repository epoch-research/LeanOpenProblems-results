import Submission.FullToOrdered
import Submission.HighInput
import Submission.CurveHeightRules
import Submission.TriLaw

/-! # A uniform obstruction on sparse curve rows

All parameters are chosen before any curve geometry, including the height cap, site
and mark rosters, and the function field itself. No area estimate is requested at
a parameter depending on those rosters. -/
noncomputable section
namespace Erdos104.GaugeLayer.Diagram
open TauCeti Finset Erdos104.FunctionHeight
universe u v w

/-- A positive density denominator after the short-gauge cut (even for empty or
formally zero input parameters). -/
def triDensity (K L : ℕ) := 4*(K+1)*(L+1)^2

lemma retained_dense {n K L j b : ℕ} (hn : 0<n) (hj : n^2 ≤ L*j)
    (hb : j^2 ≤ 4*K*n^2*b) : n^2 ≤ triDensity K L*b := by
  have h : n^2*n^2 ≤ n^2*(triDensity K L*b) := by
    calc _ ≤ (L*j)^2 := by simpa only [sq] using Nat.mul_le_mul hj hj
         _ = L^2*j^2 := mul_pow ..
         _ ≤ L^2*(4*K*n^2*b) := Nat.mul_le_mul_left _ hb
         _ = n^2*(4*K*L^2*b) := by ring
         _ ≤ _ := by unfold triDensity; gcongr <;> omega
  exact Nat.le_of_mul_le_mul_left h (pow_pos hn _)

/-- Only one ordered and one terminal instance, applied with the numerical constants
from the D calculation. Sites and genuine circle labels need not be `Fin n`. -/
theorem cut_at {K L R m N T : ℕ} (terminal : Erdos104.TriLaw.{u,v,w} (triDensity K L) K R m N)
    (localBound : FiniteSortedQuota.{u,u,v,w} K (budgetD K L m*(54*27)) T) :
    let s := budgetD K L m*(K*T^2)
    ContactCut.{u,v,w} K L R (24*precisionIndex L m+1) (rawCap K s) (max N (s+1)) := by
  dsimp only
  intro F I E _ _ _ _ hF D H r hn hraw
  let s := budgetD K L m*(K*T^2)
  have hcut : s < Fintype.card I := (le_max_right N (s+1)).trans hn
  have hpos : 0 < Fintype.card I := (Nat.zero_le s).trans_lt hcut
  haveI : Nonempty I := Fintype.card_pos_iff.mp hpos
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨B,hBr,hB,γ,_,_,hg⟩ := D.gauges_of_sorted hF r.marks (D.full_to_ordered hF r.snap r.cap localBound)
    r.cap r.raw_z r.raw_w r.pos r.dense hcut (fun n t => (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (hraw n t))
  have hlow (e) (he : e∈B) (a b : Fin 3) : (m:ℤ)*height hF ((D.u e a/D.u e b)/
      ((γ (D.site e a):F)/(γ (D.site e b):F))) ≤ H := by
    have hh := hg e he a b
    simp only [gain,unitSpoke,Units.val_div_eq_div_val,Units.val_mk0,Nat.cast_add,Nat.cast_one] at hh
    linarith [height_nonneg hF ((D.u e a/D.u e b)/((γ (D.site e a):F)/(γ (D.site e b):F)))]
  exact ((le_max_left N (s+1)).trans hn).not_gt (terminal D B γ (height hF) H (rules hF) r.cap r.snap
    (retained_dense hpos r.dense hB) (fun e he => r.high e (hBr he)) (fun e he a b _ => hlow e he a b))

/-- Send the contact precision and capacity only once to the jet-field count. The
three integers are independent of the seed budget and every finite configuration. -/
theorem contact_cut (K L R : ℕ)
    (endRule : ∀ d, 0 < d → ∃ m : ℕ, 0 < m ∧ ∃ N, Erdos104.TriLaw.{u,v,w} d K R m N)
    (localRule : ∀ d, ∃ T, FiniteSortedQuota.{u,u,v,w} K d T) :
    ∃ q > 0, ∃ c > 0, ∃ N, ContactCut.{u,v,w} K L R q c N := by
  obtain ⟨m,_,N,hm⟩ := endRule (triDensity K L) (by unfold triDensity; positivity)
  obtain ⟨T,hT⟩ := localRule (budgetD K L m*(54*27))
  exact ⟨_,Nat.succ_pos _,_, by unfold rawCap; positivity,_,cut_at hm hT⟩

end Erdos104.GaugeLayer.Diagram
