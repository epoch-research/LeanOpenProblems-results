import Mathlib
namespace Erdos104.ClineFold
noncomputable section
open scoped ComplexConjugate
inductive Cline where
  | line (n : ℂ) (d : ℝ)
  | circle (o : ℂ) (rad : ℝ)
deriving DecidableEq
def Good : Cline → Prop
  | .line n _ => ‖n‖ = 1 ∧ (0 < n.re ∨ (n.re = 0 ∧ 0 < n.im))
  | .circle _ r => 0 < r
def On : Cline → ℂ → Prop
  | .line n d, z => (z * conj n).re = d
  | .circle o r, z => ‖z-o‖ = r
def offsetZ (t : ℂ) : Cline → ℂ
  | .line _ _ => t
  | .circle o r => o+(r+1)*t
def lineM (n : ℂ) : ℂ := -(n^2)⁻¹
def lineB (n : ℂ) (d : ℝ) : ℂ := 2*d/n
def offZ {K : Type*} [Field K] [Algebra ℂ K] (C : Cline) (t : K) : K :=
  match C with
  | .line _ _ => t
  | .circle o r => algebraMap ℂ K o + algebraMap ℂ K ((r:ℂ)+1)*t
def offW {K : Type*} [Field K] [Algebra ℂ K] (C : Cline) (sg : ℝ) (t : K) : K :=
  match C with
  | .line n d => algebraMap ℂ K (lineM n)*t + algebraMap ℂ K (lineB n (d+sg))
  | .circle o r => algebraMap ℂ K (conj o) + algebraMap ℂ K ((r:ℂ)+1)/t
def Separate : Cline → ℝ → Cline → Prop
  | .line n d, e, .line n' d' => n ≠ n' ∨ (d+e ≠ d'+1 ∧ d+e ≠ d'-1)
  | .circle o r, _, .circle o' s => o ≠ o' ∨ ((r+1)^2 ≠ (s+1)^2 ∧ (r+1)^2 ≠ (s-1)^2)
  | _, _, _ => True
def coeff {K : Type*} [CommRing K] [Algebra ℂ K] (C : Cline) (q r : K) : K × K × K :=
  match C with
  | .line n d => (algebraMap ℂ K (lineM n),
      algebraMap ℂ K (lineM n)*q + algebraMap ℂ K (lineB n d) - r, -1)
  | .circle o rad => (r-algebraMap ℂ K (conj o),
      (q-algebraMap ℂ K o)*(r-algebraMap ℂ K (conj o))+1-algebraMap ℂ K (rad:ℂ)^2,
       q-algebraMap ℂ K o)
def disc {K : Type*} [CommRing K] [Algebra ℂ K] (C : Cline) (q r : K) : K :=
  (coeff C q r).2.1^2 - 4*(coeff C q r).1*(coeff C q r).2.2
def ScalarGood (α β : ℂ) : Cline → Prop
  | .line n _ => α+β*lineM n ≠ 0
  | .circle _ _ => α ≠ 0 ∧ β ≠ 0
end
end Erdos104.ClineFold
