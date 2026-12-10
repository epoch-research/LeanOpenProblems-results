import Submission.ESUniform
import Submission.ESDecomp

/-! Off-diagonal coupling for arbitrary capped vectors, obtained as a nonnegative
mixture of the couplings of constant-height layers. -/

namespace ES

section
variable {I K : Type} [Fintype I] [Fintype K] (m : ℚ) (u : I → ℚ) (v : K → ℚ)

/-- Mix a quantity over pairs of layers, with the same normalization for entries,
capacities, and the lower bound on mass. -/
private def pairAverage : (I → K → ℚ) →+ ℚ where
  toFun f := (∑ i, ∑ k, u i * v k * f i k) / m
  map_zero' := by simp
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib, add_div]

private theorem pairAverage_mono (hm : 0 ≤ m) (hu : ∀ i, 0 ≤ u i) (hv : ∀ k, 0 ≤ v k) :
    Monotone (pairAverage m u v) := by
  intro f g h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h i k) (mul_nonneg (hu i) (hv k))) hm

private theorem pairAverage_prod (a : I → ℚ) (b : K → ℚ) :
    pairAverage m u v (fun i k => a i * b k) = (∑ i, u i * a i) * (∑ k, v k * b k) / m := by
  change (∑ i, ∑ k, u i * v k * (a i * b k)) / m = _
  apply congrArg (· / m)
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    mul_mul_mul_comm (u i) (v k) (a i) (b k)

end

private theorem sum_image {I K X : Type} [Fintype X] (L : (I → K → ℚ) →+ ℚ) (f : X → I → K → ℚ) :
    (∑ x, L (f x)) = L (fun i k => ∑ x, f x i k) := by
  rw [← map_sum]
  apply congrArg L
  funext i k
  simp only [Finset.sum_apply]

/-- All three clauses of `Cap` are preserved by a monotone additive combination. -/
private theorem cap_image {I K X : Type} [Fintype X] (L : (I → K → ℚ) →+ ℚ) (hL : Monotone L)
    {c : I → K → ℚ} {f : I → K → X → ℚ} (hf : ∀ i k, Cap (c i k) (f i k)) :
    Cap (L c) (fun x => L (fun i k => f i k x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa only [map_zero] using hL (show 0 ≤ (fun i k => f i k x) from fun i k => (hf i k).1 x)
  · rw [sum_image]
    exact hL fun i k => (hf i k).2.1
  · intro x
    rw [sum_image, ← map_add]
    exact hL fun i k => (hf i k).2.2 x

private theorem layer_total {V : Type} [Fintype V] [DecidableEq V] {p : V → ℚ} {u : Finset V → ℚ}
    (h : ∀ x, p x = ∑ S : Finset V, if x ∈ S then u S else 0) :
    (∑ x, p x) = ∑ S, u S * S.card := by
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [nsmul_eq_mul, mul_comm]

/-- Glue two capped marginals by mixing the uniform cells of their layers. -/
theorem cellLaw (V : Type) [Fintype V] : CellLaw V := by
  classical
  intro m p q hp hq
  have hm₀ : 0 ≤ m := (Finset.sum_nonneg fun x _ => hp.1 x).trans hp.2.1
  rcases hm₀.eq_or_lt with hm | hm
  · subst m
    have hz {t : V → ℚ} (h : Cap 0 t) (x : V) : t x = 0 := by
      have hs : 0 ≤ ∑ y, t y := Finset.sum_nonneg fun y _ => h.1 y
      exact le_antisymm (by linarith only [hs, h.2.2 x]) (h.1 x)
    exact ⟨fun _ _ => 0, by simp [Cap, hz hp, hz hq]⟩
  · obtain ⟨u, hu, hpx, hpm⟩ := capDecomp m p hp
    obtain ⟨v, hv, hqy, hqm⟩ := capDecomp m q hq
    choose J hrow hcol hdiag hmass using uniformCell (V := V)
    let size (S : Finset V) : ℚ := S.card
    let cost (S : Finset V) : ℚ := size S + 1
    change m = ∑ S, u S * cost S at hpm
    change m = ∑ R, v R * cost R at hqm
    let L := pairAverage m u v
    have hL : Monotone L := pairAverage_mono m u v hm.le hu hv
    let j (x y : V) : ℚ := L (fun S R => J S R x y)
    refine ⟨j, ?_, ?_, ?_, ?_⟩
    · intro x
      have hc : L (fun S R => if x ∈ S then cost R else 0) = p x := by
        simpa [L, ite_mul, mul_ite, ← hpx x, ← hqm, hm.ne'] using
          pairAverage_prod m u v (fun S => if x ∈ S then 1 else 0) cost
      rw [← hc]
      exact cap_image L hL (fun S R => hrow S R x)
    · intro y
      have hc : L (fun S R => if y ∈ R then cost S else 0) = q y := by
        simpa [L, mul_ite, ← hpm, ← hqy y, hm.ne'] using
          pairAverage_prod m u v cost (fun R => if y ∈ R then 1 else 0)
      rw [← hc]
      exact cap_image L hL (fun S R => hcol S R y)
    · intro x
      simp only [j, hdiag]
      exact map_zero L
    · have hsp : (∑ S, u S * size S) = ∑ x, p x := (layer_total hpx).symm
      have hsq : (∑ R, v R * size R) = ∑ y, q y := (layer_total hqy).symm
      have e : (fun S R => size S * size R - 1) =
          (fun S R => size S * cost R) + (fun S R => cost S * size R) -
          (fun S R => cost S * cost R) := by
        funext S R
        simp only [Pi.sub_apply, Pi.add_apply, cost]
        ring
      calc
        _ = L (fun S R => size S * size R - 1) := by
          rw [e, map_sub, map_add]
          simp [L, pairAverage_prod, hsp, hsq, ← hpm, ← hqm, hm.ne']
        _ ≤ L (fun S R => ∑ x, ∑ y, J S R x y) := hL hmass
        _ = ∑ x, ∑ y, j x y := by simp only [j, sum_image]

end ES
