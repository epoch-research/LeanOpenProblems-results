import Submission.Erdos713.KernelBridge
import Submission.Erdos713.NearCell
import Submission.Erdos713.PortLight

/-! Local port costs for the actual clipped five-vertex kernel. -/
open scoped BigOperators Classical
set_option linter.unusedSectionVars false

namespace E713.Fine
open RunKernel
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
noncomputable section

abbrev A (D : SimpleGraph V) (Δ : ℝ) : Mat V := Wedge.adjWeight D Δ
abbrev P (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) :=
  Wedge.strongRecord D K Δ pin near

theorem forward_ports (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) (z : V) :
    PortLight.HasPorts (P D K Δ pin near z) (A D Δ) z K := by
  constructor
  · intro i j; exact Wedge.strong_pin_marginal D K Δ pin near false false z i j
  · intro i j; exact Wedge.strong_pin_marginal D K Δ pin near false true z i j

theorem backward_ports (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) (z : V) :
    PortLight.HasPorts (fun a => P D K Δ pin near a z) (A D Δ) z K := by
  constructor
  · intro i j; exact Wedge.strong_pin_marginal D K Δ pin near true false z i j
  · intro i j; exact Wedge.strong_pin_marginal D K Δ pin near true true z i j

theorem mass_dom (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) :
    Dom (mass (P D K Δ pin near)) (A D Δ^2) := by
  intro x y; rw [pow_two,Matrix.mul_apply]; exact Wedge.strongPair_le D K Δ pin near x y

theorem symmetric (D : SimpleGraph V) (Δ : ℝ) : (A D Δ).transpose = A D Δ := by
  ext i j; exact Wedge.adjWeight_eq_adjWeight_swap D Δ j i

def marked (pin : V→V→Finset W) (r : V×V×V) := pin r.2.2 r.1 ∪ pin r.2.2 r.2.1
def coreHit (y b : V) (r : V×V×V) := b=y ∨ r.1=y ∨ r.2.1=y ∨ r.2.2=y

variable (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
variable (σ ρ H τ : ℝ)

theorem mark_cost {k : ℕ} (hk : 5≤k) (hS : Bi (A D Δ)) (hH : 0≤H)
    (hcap : ∀ L:ℕ, 4≤L → ∀x y, (A D Δ^L) x y≤H) (w : W) (F : V→Prop)
    (hFin : ∀ x u, w∈pin x u → F x ∨ F u)
    (h2 : ∀ m:ℕ, 2 ≤ m → ∀ z,push ((A D Δ)^m) (fun z => PortLight.mark (F z)) z ≤ρ)
    (i : Fin k) (a b : V) (ha : push (A D Δ) (fun z=>PortLight.mark (F z)) a≤τ)
    (hb : push (A D Δ) (fun z=>PortLight.mark (F z)) b≤τ) :
    event (weight (fun _:Fin k=>P D K Δ pin near) (A D Δ) a b) (fun r => w∈marked pin (r i).2) ≤
      H*((2*K)*(max τ ρ + ρ)) := by
  let C := P D K Δ pin near
  let g : RunKernel.K V (V×V×V) := fun _ _ r => PortLight.gate pin w r
  have gc := Wedge.strongRecord_nonneg D K Δ pin near
  have hM : NN (mass (C*g)) := by
    intro a b; apply Finset.sum_nonneg; intro r _; exact mul_nonneg (gc ..) (PortLight.mark_nonneg _)
  have q := forbidden_gate_cost hk C g hS (symmetric D Δ) (fun a b => Wedge.mass_strong_nonneg D K Δ pin near a b) hM
    (mass_dom D K Δ pin near) hH (by positivity : (0:ℝ)≤2*K) hcap (fun z=>PortLight.mark (F z))
    (fun z => by
      rw [pow_two]; exact (PortLight.gate_row C gc (A D Δ) hS.nn hS.rows z K (by positivity) (forward_ports D K Δ pin near z) pin w F hFin))
    (fun z => by
      rw [pow_two]; exact (PortLight.gate_col C gc (A D Δ) hS.nn hS.rows z K (by positivity) (backward_ports D K Δ pin near z) pin w F hFin)) h2 i a b ha hb
  simpa [event,readPort,marked,coreHit,PortLight.gate,PortLight.core,PortLight.mark,g,mul_ite,C] using q

theorem core_cost {k : ℕ} (hk : 5≤k) (hS : Bi (A D Δ)) (hH : 0≤H) (hσ : 0≤σ)
    (hcap : ∀ L:ℕ, 4≤L → ∀ x y,(A D Δ^L) x y ≤H)
    (hp : ∀ L:ℕ, 1≤L → ∀x y,(A D Δ^L) x y ≤σ) (y : V) (i : Fin k) (a b : V) :
    event (weight (fun _:Fin k=>P D K Δ pin near) (A D Δ) a b) (fun r=> coreHit y (r i).1 (r i).2) ≤
      H*(((1+3*K)*σ)+σ) := by
  let C := P D K Δ pin near
  let g : RunKernel.K V (V×V×V) := fun _ p r => PortLight.core y p r
  have gc := Wedge.strongRecord_nonneg D K Δ pin near
  have hM : NN (mass (C*g)) := by
    intro a b; apply Finset.sum_nonneg; intro r _; exact mul_nonneg (gc ..) (PortLight.mark_nonneg _)
  have hσ' : ∀ i j,A D Δ i j≤σ := by simpa using hp 1 (by omega)
  have hd' : Dom (mass C) (A D Δ * A D Δ) := by simpa only [←pow_two] using mass_dom D K Δ pin near
  have q := forbidden_core_cost hk C g hS (fun a b => Wedge.mass_strong_nonneg D K Δ pin near a b) hM (mass_dom D K Δ pin near) hH
    (by positivity : (0:ℝ) ≤(1+3*K)*σ) hσ hcap hp y
    (fun z => PortLight.core_row C gc _ hS.nn hS.rows z K (by positivity) (forward_ports D K Δ pin near z) σ hσ' (hd' z) y)
    (fun z => by
      have h := PortLight.core_col C gc _ hS.nn hS.rows hS.cols z K (by positivity) (backward_ports D K Δ pin near z)
        σ hσ' (fun a=>hd' a z) y
      calc
        _ ≤ 3*(K:ℝ)*σ + PortLight.mark (z=y) := h
        _ ≤ _ := by unfold PortLight.mark; split_ifs <;> linarith) i a b
  convert q using 1
  unfold event
  apply Finset.sum_congr rfl; intro r _
  by_cases h : coreHit y (r i).1 (r i).2
  · rw [if_pos h]; simp [C,g,readPort,PortLight.core,PortLight.mark,show _ ∨ _ ∨ _ ∨ _ from h]
  · rw [if_neg h]; simp [C,g,readPort,PortLight.core,PortLight.mark,show ¬ (_ ∨ _ ∨ _ ∨ _) from h]

end
end E713.Fine
