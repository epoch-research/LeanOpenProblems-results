import Submission.Erdos713.TraceAverages
import Submission.Erdos713.InitialPath

/-! The quantitative cost of any mark of the path spoiling its own initial endpoint. -/
open scoped Classical
namespace E713.Fine
open Finset PPath RunKernel
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

theorem initial_aggregate (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) {B ℓ : ℕ} {σ : ℝ} (hp : ∀x u,(pin x u).card≤ℓ) (hn : ∀w,(near w).card≤B)
    (hσ : 0≤σ) (hS : Bi (A D Δ)) (hs₁ : ∀x y,A D Δ x y≤σ) :
    (∑a,∑b, event (wfun D K Δ pin near k a b) (fun r=>contam pin near r a)) ≤
      Fintype.card V * (k * (2*(K:ℝ)*ℓ*B*σ)) := by
  let C := P D K Δ pin near
  let S := A D Δ
  let h (i : Fin k) (a b : V) := event (wfun D K Δ pin near k a b) (fun r=>∃w∈mr pin (r i),a∈near w)
  have hT : Bi (mass C) := Bi.of_dom (fun a b => Wedge.mass_strong_nonneg D K Δ pin near a b) (mass_dom D K Δ pin near) (hS.pow 2)
  have hsite (i : Fin k) : (∑a,∑b,h i a b) ≤ Fintype.card V * (2*(K:ℝ)*ℓ*B*σ) :=
    InitialCell.initial_path_loss C S pin near i (Nat.cast_nonneg K) (Nat.cast_nonneg ℓ) (Nat.cast_nonneg B)
      hσ hT.nn hT.rows hS.nn hS.rows hs₁ (Wedge.strongRecord_nonneg D K Δ pin near)
      (fun a u x=>(forward_ports D K Δ pin near a).loc u x) (fun a u x=>(forward_ports D K Δ pin near a).alt u x) (fun x u=> by exact_mod_cast hp x u) (fun w=> by exact_mod_cast hn w)
  have hab (a b : V) : event (wfun D K Δ pin near k a b) (fun r=>contam pin near r a) ≤ ∑ i : Fin k,h i a b := by
    have hw := wfun_nonneg (k:=k) D K Δ pin near a b hS
    refine (event_mono hw (B := fun r=>∃ i ∈ (univ:Finset (Fin k)),∃w∈mr pin (r i),a∈near w) ?_).trans
      (event_biUnion hw _ _)
    rintro r ⟨w,hw,har⟩
    obtain ⟨j,hj,hwj⟩ := Finset.mem_biUnion.mp hw
    exact ⟨j,hj,w,hwj,har⟩
  calc
    _ ≤ ∑a,∑b, ∑i:Fin k,h i a b := sum_le_sum fun a _=>sum_le_sum fun b _=>hab a b
    _ = ∑i:Fin k,∑a,∑b,h i a b := by
      calc
        _ = ∑a,∑i:Fin k,∑b,h i a b := sum_congr rfl fun a _=>sum_comm
        _ = _ := sum_comm
    _ ≤ ∑_i:Fin k, (Fintype.card V:ℝ) * (2*(K:ℝ)*ℓ*B*σ) := sum_le_sum fun i _=>hsite i
    _ = _ := by simp; ring

end E713.Fine
