import Submission.SortedCore
import Submission.StrictAlternative

/-! Uniform upper bound on proper sorted diagrams, reduced to the fixed median and tagged marks. -/
namespace Erdos104.SortedStrict
open Finset GaugeLayer SortedCore StarLock PolarIntersection StrictSpokes
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
variable {F Γ I E : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [Fintype I] [Fintype E] (D : Diagram F I E) (v : Valuation F Γ)

lemma starCap {k : ℕ} (hc : D.PairCap k) (M : Finset E) (a b : Fin 3) (hab : a ≠ b) :
    StarLock.Cap M (role D a) (role D b) k := by
  intro i j
  convert pairCap D hc M a b hab (i,j) using 1
  congr 2; ext e; simp

/-- The strong median dichotomy on the original valued site labels. -/
theorem strict [IsAlgClosed F] {k J n h : ℕ} (hk : 0<k) (hJ : 0<J)
    (hn : StrictSpokes.nextSize k J ≤ n) (cut : h<n) (wi : Fintype.card I ≤ n)
    (hc : D.PairCap k) (hq : Function.Injective D.Z) (M : Finset E) (hd : n^2≤J*M.card)
    (hab : ∀e∈M, v (D.u e 0)<v (D.u e 1)) (hbc : ∀e∈M, v (D.u e 1)<v (D.u e 2)) :
    Alternative D v M n k (StrictSpokes.cost k J) h := by
  let p (i : I) := (D.z i,D.w i)
  let q (e : E) := (D.Z e,D.W e)
  apply StrictAlternative.main v M (role D 0) (role D 1) (role D 2) p p p q hk hJ hn hd
    (starCap D hc M 0 1 (by decide)) (starCap D hc M 2 1 (by decide))
    (starCap D hc M 0 2 (by decide)) wi wi wi _ _ h cut
  · intro e _ f _ hh; exact hq (congrArg Prod.fst hh)
  · intro e he; exact ⟨D.inc e 0,D.inc e 1,D.inc e 2,hab e he,hbc e he⟩

def m (k d : ℕ) := joint k d (StrictSpokes.cost k (2*d))

/-- Finite sorted quota at explicit uniform threshold. The only remaining estimates are for
*actual* fixed-median and additively tagged masks of this same parent. -/
theorem count [IsAlgClosed F] {k d N U : ℕ} (hk : 0<k) (hd : 0<d) (hc : D.PairCap k)
    (hq : Function.Injective D.Z) (hs : ∀e, D.Sorted v e 0 1 2)
    (hn : start k (m k d) N U (StrictSpokes.nextSize k (2*d)) ≤ Fintype.card I)
    (fix : fixQuota D v (fixedPrecision k (m k d)) N)
    (tag : U ≤ Fintype.card I → addQuota D (Additive Γˣ) (addPrecision k (m k d) N) (Fintype.card I)) :
    d*Fintype.card E ≤ (Fintype.card I)^2 := by
  apply sorted D v hk hc hs hn fix tag
  intro hsize h hh M hM hab hbc
  exact strict D v hk (Nat.mul_pos (by decide) hd) hsize hh (le_refl _) hc hq M hM hab hbc

end
end Erdos104.SortedStrict
