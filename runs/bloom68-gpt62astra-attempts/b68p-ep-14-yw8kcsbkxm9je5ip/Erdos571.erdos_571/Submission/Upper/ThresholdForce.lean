import Submission.Upper.ThresholdPaths
import Submission.Upper.ThresholdBins
import Submission.Upper.BatchSupply
import Submission.Upper.MarkDefs

/-! # From finite path and interval budgets to containment

The originals here are *all labelled injective copies* of the original
hub tree. Typing is done after charging the non-light originals. The
supply is at the reduced lower-degree scale `d`, while every extension
and local path estimate uses the upper-degree scale `D`.
-/

namespace Erdos571.Hub.Threshold
open Finset SimpleGraph Batch Alg

variable {h k t p : ℕ} (a : Hubs h → ℕ)

/-- Greedy tree supply net of the actual raw-path charge and the fixed
typing factor. The returned rows are the objects consumed by `Mark.Wins`. -/
theorem typed_light_supply (hk : 2 ≤ k) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s d D : ℕ) (lo : ∀ v, d + Fintype.card (Role a k) ≤ G.degree v) (hi : ∀ v, G.degree v ≤ D) :
    ∃ O : Finset (Interval.Row a k G), TypedOn O (fun f ↦ ⇑f) ∧
      (∀ f ∈ O, Light (template a k) G k s f) ∧ n*d^(Interval.b a k) ≤
      pathCharge (template a k) G k s (fun j ↦ D^(Interval.b a k-j)) +
      Fintype.card (Role a k)^Fintype.card (Role a k) * O.card := by
  classical
  let F := template a k
  have tree : F.IsTree := template_isTree hk
  let _ := tree.connected.nonempty
  let _ : Fintype (Interval.Row a k G) := Fintype.ofInjective (fun f : Interval.Row a k G ↦ ⇑f) DFunLike.coe_injective
  let raw := (univ : Finset (Interval.Row a k G))
  let val := fun f : Interval.Row a k G ↦ ⇑f
  let E (j : ℕ) := D^(Interval.b a k-j)
  have inj (f) (_ : f ∈ raw) : Function.Injective (val f) := f.injective
  have draw (f) (_ : f ∈ raw) : ∀ ⦃x y⦄, F.Adj x y → G.Adj (val f x) (val f y) :=
    fun _ _ e ↦ f.toHom.map_adj e
  have eq : Nat.card (Copy F G) = raw.card := Nat.card_eq_fintype_card.trans card_univ.symm
  have supply : n*d^(Interval.b a k) ≤ raw.card := by
    simpa only [Fintype.card_fin, Interval.full_card hk, Nat.add_one_sub_one] using
      (tree_supply tree d lo).trans_eq eq
  obtain ⟨O,_,typed,light,size⟩ := light_typed_input (G := G) raw val inj (allTests F k) k s
    (fun q ↦ E q.1) (fun _ hj hjk _ ↦ mem_allTests.mpr ⟨hj,hjk⟩) (fun q _ w ↦ by
      have bound := Read.trace_extensions tree.connected.preconnected raw val
        (fun _ _ _ _ he ↦ DFunLike.coe_injective he) D hi draw q.2 w
      simpa only [E, Interval.full_card hk, Nat.add_sub_add_right] using bound)
  exact ⟨O,typed,light,supply.trans (size.trans
    (Nat.add_le_add_right (traceCharge_le raw val k s E inj draw) _))⟩

/-- Host-independent coefficient and floor sufficient to force the power
in a host of order `n`. `K` bounds the ratio of `D` to the degree `d`
*after* reserving space for the template positions. -/
theorem contained_of_gap_wins (hk : 2 ≤ k) (ht : 0 < t)
    (gap : ∀ B : Interval h, Interval.b a k * B.Y a ≤ p*(k*B.Y a+B.u)) (wins : Mark.Wins a k t)
    {K : ℕ} (hK : 0 < K) :
    ∃ Q N : ℕ, ∀ (n d D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      0 < n → 0 < d → N ≤ D → (∀ v, d + Fintype.card (Role a k) ≤ G.degree v) →
      (∀ v, G.degree v ≤ D) → D ≤ K*d → (Q : ℝ)*(n : ℝ)^((p : ℝ)/Interval.b a k) ≤ d →
      cleanPower (template a k) t ⊑ G := by
  classical
  let b := Interval.b a k
  let r := Fintype.card (Role a k)
  obtain ⟨s,N,paths⟩ := pathCharge_fraction a hk ht (2*K^b)
  obtain ⟨c,force⟩ := wins s
  let A := 4*(r^r*c)
  refine ⟨A*K^b+1,N,?_⟩
  intro n d D G _ hn hd hN lo deg hi scale
  by_contra free
  obtain ⟨L,cap,fee⟩ := interval_budget a hk gap A hn hK hi scale
  obtain ⟨O,typed,light,supply⟩ := typed_light_supply a hk G s d D lo deg
  let mass := n*d^b
  let charge := pathCharge (template a k) G k s (fun j ↦ D^(b-j))
  have half : 2*charge ≤ mass := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hK b)
    calc K^b*(2*charge) = (2*K^b)*charge := by ac_rfl
         _ ≤ n*D^b := paths n D G hN deg free
         _ ≤ n*(K*d)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
         _ = K^b*mass := by rw [mul_pow]; dsimp [mass]; ac_rfl
  apply free (force n D L G O typed light deg cap ?_)
  by_contra! small
  have quarter : 4*(r^r * O.card) ≤ mass := calc
    _ ≤ 4*(r^r*(c*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ = A*L := by dsimp [A]; ac_rfl
    _ ≤ _ := fee
  have pos : 0 < mass := Nat.mul_pos hn (pow_pos hd _)
  change mass ≤ charge + r^r * O.card at supply
  omega

end Erdos571.Hub.Threshold
