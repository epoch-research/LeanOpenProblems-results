import Submission.Erdos713.InitialCellCost
import Submission.Erdos713.RouteSelect
import Submission.Erdos713.PPath

/-! # Initial-endpoint loss on an actual ported path -/

namespace E713.InitialCell
open RunKernel Finset Matrix
open scoped Classical

variable {V Z : Type*} [Fintype V] [DecidableEq V] [DecidableEq Z]

/-- Pathwise one-port identity for the event tested against its own initial endpoint. -/
theorem initial_path_mark_collapse (C : K V (V × V × V)) (S : Mat V)
    (pin : V → V → Finset Z) (near : Z → Finset V) {k : ℕ} (j : Fin k) (a c : V) :
    RunKernel.event (weight (fun _ : Fin k => C) S a c)
      (fun r => ∃ w ∈ PPath.mr pin (r j), a ∈ near w) =
    ((mass C)^j.val * markedMatrix C (fun z => pin z.2.2 z.1 ∪ pin z.2.2 z.2.1) near a *
      (mass C)^(k-j.val-1) * S) a c := by
  let mr := fun z : V × V × V => pin z.2.2 z.1 ∪ pin z.2.2 z.2.1
  let f : K V (V × V × V) := fun _ _ z => if ∃ w ∈ mr z, a ∈ near w then 1 else 0
  have h := RunKernel.sum_one_port C f S j a c
  have he : mass (C*f) = markedMatrix C mr near a := by
    ext s b
    simp only [mass, markedMatrix, Pi.mul_apply, f, mul_ite, mul_one, mul_zero] <;>
      (apply sum_congr rfl; intro r _; split_ifs <;> rfl)
  rw [he] at h
  refine Eq.trans ?_ h
  unfold RunKernel.event
  apply sum_congr rfl
  intro r _
  dsimp [readPort, f, mr, PPath.mr]
  split_ifs <;> simp_all only [mul_one,mul_zero,ite_true,ite_false]

/-- Quantitative initial-endpoint bound on the actual run event, without requiring an
endpoint-independent choice of the one-port indicator. -/
theorem initial_path_loss (C : K V (V × V × V)) (S : Mat V)
    (pin : V → V → Finset Z) (near : Z → Finset V) {k : ℕ} (j : Fin k)
    {K₀ m d σ : ℝ} (hK : 0 ≤ K₀) (hm : 0 ≤ m) (hd : 0 ≤ d) (hσ : 0 ≤ σ)
    (hT : ∀ a s, 0 ≤ mass C a s) (hTrows : ∀ a, ∑ s, mass C a s ≤ 1)
    (hS : ∀ u x, 0 ≤ S u x) (hSrows : ∀ u, ∑ x, S u x ≤ 1) (hcap : ∀ s u, S s u ≤ σ)
    (hC : ∀ s b r, 0 ≤ C s b r)
    (hpin₁ : ∀ s u x, (∑ b, ∑ v, C s b (u,v,x)) ≤ K₀ * S s u * S u x)
    (hpin₂ : ∀ s v x, (∑ b, ∑ u, C s b (u,v,x)) ≤ K₀ * S s v * S v x)
    (hpin : ∀ x u, ((pin x u).card : ℝ) ≤ m) (hnear : ∀ w, ((near w).card : ℝ) ≤ d) :
    (∑ a, ∑ c, RunKernel.event (weight (fun _ : Fin k => C) S a c)
      (fun r => ∃ w ∈ PPath.mr pin (r j), a ∈ near w)) ≤ Fintype.card V * (2 * K₀ * m * d * σ) := by
  simp_rw [initial_path_mark_collapse]
  have h := initial_cell_cost (mass C) S C (fun z => pin z.2.2 z.1 ∪ pin z.2.2 z.2.1) pin near hK hm hd hσ hT hTrows hS hSrows hcap hC
    (fun _ _ _ _ hw => Finset.mem_union.mp hw) hpin₁ hpin₂ hpin hnear j.val (k-j.val-1)
  convert! h using 1 <;> congr!
end E713.InitialCell
