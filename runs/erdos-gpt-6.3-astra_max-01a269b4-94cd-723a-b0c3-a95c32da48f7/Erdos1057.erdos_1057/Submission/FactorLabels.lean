import Submission.RoughMass
import Submission.LabelMoment
import Submission.LabelLoss
import Submission.ProductEstimate

/-! # A factorized weight for the bilinear reduction

The hypotheses here concern only support, pointwise bounds and harmonic
mass, not the distribution of either label in residue classes. The two
Type I estimates follow by the large sieve with a long-interval cutoff.
-/

namespace Erdos1057
open Finset Filter
open scoped Topology

/-- `P` bounds log losses. `C` and `k` are for the divisor majorant.
`Y` is the upper bound on the prime factors of the predecessor. -/
structure FactorLabels (D X Y P k : ℕ) (C : ℝ) where
  A : ℕ
  B : ℕ
  J : ℕ
  f : ℕ → ℂ
  u : ℕ → ℂ
  hD : 0 < D
  hDX : D ≤ X
  hA : D^4 ≤ A
  hB : D^4 ≤ B
  hAX : A ≤ X
  hBX : B ≤ X
  hJX : J ≤ X
  hAB : A*B ≤ X*P
  hc : 0 ≤ C
  hlog : 1 + Real.log X ≤ (P:ℝ)
  hbits : A ≤ 2^(P-1)
  hP : 10000 ≤ P
  hmoment : C^2 * (1+Real.log X)^(2^((k+1)*2)) ≤ (P:ℝ)
  hf : LabelBound A k C f
  hu : LabelBound J k C u
  hfMass : ∑ a ∈ Ico 1 (A+1), f a / (a:ℂ) = 1
  huMass : ∑ e ∈ Ico 1 (J+1), u e / (e:ℂ) = 1
  hfSupp : ∀ a ∈ Ico 1 (A+1), f a ≠ 0 → Rough (P^200) a ∧ X ≤ a*B ∧
    ∀ q : ℕ, q.Prime → q ∣ a → q ≤ Y
  huSupp : ∀ e ∈ Ico 1 (J+1), u e ≠ 0 → Rough (P^200) e ∧
    ∀ q : ℕ, q.Prime → q ∣ e → q ≤ Y
  hprod : ∀ a ∈ Ico 1 (A+1), f a ≠ 0 → ∀ e ∈ Ico 1 (J+1), u e ≠ 0 → X ≤ a*e*Y

namespace FactorLabels
variable {D X Y P k : ℕ} {C : ℝ} (v : FactorLabels D X Y P k C)

noncomputable def weight := shiftWeight v.A v.B v.f (divisorLabel v.J v.u)

private lemma log_le {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by positivity) (by exact_mod_cast h)

include v in
private lemma harmonicBound {M : ℕ} (hM : M ≤ X) {b : ℕ → ℂ} (h : LabelBound M (k+1) C b) :
    (∑ a ∈ Ico 1 (M+1), ‖b a‖^2 / a) ≤ (P:ℝ) := by
  refine h.harmonic.trans (le_trans ?_ v.hmoment)
  have hm := log_le hM
  gcongr

include v in
private lemma admissible {M d : ℕ} (hM : M ≤ X) (hd : 0 < d) (hD : d ≤ D) (b : ℕ → ℂ)
    (hb : LabelBound M k C b) (hr : ∀ a ∈ Ico 1 (M+1), b a ≠ 0 → Rough (P^200) a)
    (hm : ∑ a ∈ Ico 1 (M+1), b a / (a:ℂ) = 1) :
    ‖admissibleMass M d b - 1‖ ≤ 1 / (P:ℝ)^80 :=
  rough_admissible ((by decide : 10 ≤ 10000).trans v.hP) hd
    ((add_le_add le_rfl (log_le hM)).trans v.hlog)
    ((add_le_add le_rfl (log_le (hD.trans v.hDX))).trans v.hlog) b hr hm
    (v.harmonicBound hM (hb.loosen v.hc))

/-- Realize the parameters of the sieve from labels and a bound on the divisor function. -/
noncomputable def data (T : ℕ) (hT : ∀ d : ℕ, d ≤ D → d.divisors.card ≤ T) : LabelData D X where
  A := v.A
  B := v.B
  J := v.J
  k := P-1
  R := P^12
  T := T
  ε := 1/(P:ℝ)^60
  f := v.f
  u := v.u
  hD := v.hD
  hA := v.hA
  hB := v.hB
  hk := v.hbits
  hR := (show 2 ≤ P from (by decide : 2 ≤ 10000).trans v.hP).trans (Nat.le_self_pow (by decide) P)
  hf a ha h := (v.hfSupp a ha h).2.1
  hT d _ hd := Nat.cast_le.mpr (hT d hd)
  hmass d hd hD := close_mass ((by decide : 10 ≤ 10000).trans v.hP)
    (v.admissible v.hAX hd hD v.f v.hf (fun a ha h => (v.hfSupp a ha h).1) v.hfMass)
    (v.admissible v.hJX hd hD v.u v.hu (fun e he h => (v.huSupp e he h).1) v.huMass)

theorem data_loss (T : ℕ) (hT : ∀ d : ℕ, d ≤ D → d.divisors.card ≤ T)
    (hAJ : P^100 * (T*v.A*v.J + D) ≤ X) :
    10000 * (1 + Real.log X)^2 * (v.data T hT).loss ≤ (X:ℝ) := by
  have hP : 10000 ≤ P := v.hP
  have hp : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hf := labelNorm_bounds hp (v.harmonicBound v.hAX (v.hf.loosen v.hc))
  have hu := labelNorm_bounds hp (v.harmonicBound v.hJX (v.hu.loosen v.hc))
  have hg := labelNorm_bounds hp (v.harmonicBound v.hBX (v.hu.divisor v.hc v.B))
  refine label_loss (v.data T hT) v.hP v.hDX v.hlog ?_ rfl rfl v.hAB ?_ hf.1 hu.1 hf.2 hg.2
  · change P-1+1 ≤ P
    omega
  · change (P:ℝ)^100 * ((T:ℝ)*v.A*v.J + D) ≤ X
    exact_mod_cast hAJ

end FactorLabels
end Erdos1057
