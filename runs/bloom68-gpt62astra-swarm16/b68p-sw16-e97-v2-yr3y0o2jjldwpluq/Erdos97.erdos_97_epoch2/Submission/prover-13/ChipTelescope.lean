import FormalConjecturesUtil

/-! Finite sums of edge votes in a one-surplus orientation. -/
namespace ChipTelescope
open Finset
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- Regrouping any weight sum by the recipient of each ballot. -/
theorem weighted (head : E → V) (base : V → ℕ) (c : V) (X : V → ℝ)
    (hc : ∀ v, (univ.filter (fun e ↦ head e = v)).card = base v + if v = c then 1 else 0) :
    (∑ e, X (head e)) = (∑ v, (base v : ℝ) * X v) + X c := by
  classical
  calc
    _ = ∑ v, ∑ e ∈ univ.filter (fun e ↦ head e = v), X (head e) :=
      (sum_fiberwise_of_maps_to (g := head) (by simp) (X ∘ head)).symm
    _ = ∑ v, ((base v : ℝ) * X v + if v = c then X v else 0) := by
      apply sum_congr rfl; intro v _
      calc
        _ = ∑ _e ∈ univ.filter (fun e ↦ head e = v), X v := by
          apply sum_congr rfl; intro e he; rw [(mem_filter.mp he).2]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hc v]; split <;> push_cast <;> ring
    _ = _ := by rw [sum_add_distrib]; simp

/-- Edge displacement integrated by all rightward ballots, in real coordinates. -/
theorem votes (src dst : E → V) (vote : E → Bool) (base : V → ℕ) (c : V) (X : V → ℝ)
    (hc : ∀ v, (univ.filter (fun e ↦ (if vote e then dst e else src e) = v)).card =
      base v + if v = c then 1 else 0) :
    (∑ e ∈ univ.filter (fun e ↦ vote e = true), (X (dst e) - X (src e))) =
      ((∑ v, (base v : ℝ) * X v) - ∑ e, X (src e)) + X c := by
  classical
  have h := weighted (fun e ↦ if vote e then dst e else src e) base c X hc
  have h' : (∑ e, X (if vote e then dst e else src e)) = (∑ e, X (src e)) +
      ∑ e ∈ univ.filter (fun e ↦ vote e = true), (X (dst e) - X (src e)) := by
    rw [sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro e _
    by_cases he : vote e = true <;> simp [he]
  rw [h'] at h; linarith

/-- The count of rightward votes, in terms of base recipients and the active side. -/
theorem count [DecidableEq E] (src dst : E → V) (vote : E → Bool) (base : V → ℕ) (c : V)
    (right : V → Prop) [DecidablePred right] (hs : ∀ e, ¬right (src e))
    (ht : ∀ e, right (dst e))
    (hc : ∀ v, (univ.filter (fun e ↦ (if vote e then dst e else src e) = v)).card =
      base v + if v = c then 1 else 0) :
    (univ.filter (fun e ↦ vote e = true)).card = (∑ v ∈ univ.filter right, base v) +
      if right c then 1 else 0 := by
  classical
  let X : V → ℝ := fun v ↦ if right v then 1 else 0
  have hv := votes src dst vote base c X hc
  simp [X,hs,ht] at hv
  rw [sum_filter] at *
  norm_cast at hv

/-- Direct orientation-finset variant. It includes the subtraction sign used for
an edge label `X (src e) - X (dst e)` of the deletion graph. -/
theorem diff [DecidableEq E] (src dst : E → V) (base : V → ℕ) (X : V → ℝ)
    (S T : Finset E) (c d : V)
    (hc : ∀ v, (univ.filter (fun e ↦ (if e ∈ S then dst e else src e) = v)).card =
      base v + if v = c then 1 else 0)
    (hd : ∀ v, (univ.filter (fun e ↦ (if e ∈ T then dst e else src e) = v)).card =
      base v + if v = d then 1 else 0) :
    (∑ e ∈ S, (X (src e) - X (dst e))) - (∑ e ∈ T, (X (src e) - X (dst e))) = X d - X c := by
  classical
  have h (U : Finset E) (k : V) (hk : ∀ v, (univ.filter (fun e ↦ (if e ∈ U then dst e else src e) = v)).card = base v + if v = k then 1 else 0) :
      (∑ e ∈ U, (X (dst e) - X (src e))) = ((∑ v, (base v:ℝ) * X v) - ∑ e, X (src e)) + X k := by
    simpa using votes src dst (fun e ↦ decide (e ∈ U)) base k X (by simpa using hk)
  have h₁ := h S c hc
  have h₂ := h T d hd
  simp only [sum_sub_distrib] at h₁ h₂ ⊢
  linarith
end ChipTelescope
