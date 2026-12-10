import Submission.Erdos713.ExceptionalMarks
import Submission.Erdos713.RoleRoute
import Submission.Erdos713.FineLocal
import Submission.Erdos713.NativeBridge

/-! Bounding the two fibers of the high-codegree relation and its one-step exposure. -/
open scoped Classical
set_option linter.unusedSectionVars false
namespace E713.Fine
open Finset RunKernel
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Support vertices whose ambient codegree to a candidate mark is at least `h`. -/
def nearSupport (ι : V ↪ W) (G : SimpleGraph W) (h : ℕ) (w : W) :=
  Finset.univ.filter (fun z:V=>h ≤ (commonF G (ι z) w).card)

/-- Ambient marks near a prescribed role. -/
def dangerRole (ι : V ↪ W) (G : SimpleGraph W) (h : ℕ) (z : V) := highCodes G h (ι z)

@[simp] theorem mem_nearSupport (ι : V ↪ W) (G : SimpleGraph W) (h : ℕ) (z : V) (w : W) :
    z ∈ nearSupport ι G h w ↔ h ≤ (commonF G (ι z) w).card := by
  unfold nearSupport; rw [mem_filter]; simp

@[simp] theorem mem_dangerRole (ι : V ↪ W) (G : SimpleGraph W) (h : ℕ) (z : V) (w : W) :
    w ∈ dangerRole ι G h z ↔ z ∈ nearSupport ι G h w := by rw [mem_nearSupport,dangerRole,mem_highCodes]

theorem near_bounds (ι : V ↪ W) (G : SimpleGraph W) {s h B:ℕ} (hf : LinkFree G s) (hh : 2*s+2 ≤ h)
    (hc : ∀w, 1 + s*G.degree w / h ≤ B) :
    (∀ w, (nearSupport ι G h w).card ≤ B) ∧ (∀ z, (dangerRole ι G h z).card ≤ B) := by
  have hd (w:W) := (highCodes_bound G hf hh w).trans (hc w)
  refine ⟨fun w=>?_,fun z=>hd (ι z)⟩
  rw [← Finset.card_map ι]
  apply le_trans (Finset.card_le_card (t:= highCodes G h w) ?_) (hd w)
  intro y hy; obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  rw [mem_highCodes,commonF_comm G w]
  exact (mem_nearSupport ι G h z w).mp hz

theorem step_port (ι : V ↪ W) (G : SimpleGraph W) (D : SimpleGraph V) (sub : D ≤ G.comap ι)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : V) (w : W) :
    push (A D Δ) (fun z=>PortLight.mark (G.Adj (ι z) w)) a ≤ (commonF G (ι a) w).card / Δ := by
  let T := (Finset.univ : Finset V).filter (fun z=> D.Adj a z ∧ G.Adj w (ι z))
  have hT : T.card ≤ (commonF G (ι a) w).card := by
    rw [←Finset.card_map ι]; apply Finset.card_le_card
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
    have ha := (Finset.mem_filter.mp hz).2
    exact (mem_commonF G).mpr ⟨sub ha.1,ha.2⟩
  calc
    _ = ∑z : V, if D.Adj a z ∧ G.Adj w (ι z) then 1/Δ else 0 := by
      apply Finset.sum_congr rfl; intro z _; by_cases h₁ : D.Adj a z <;> by_cases h₂ : G.Adj (ι z) w <;>
        simp [A,Wedge.adjWeight,Wedge.ind,PortLight.mark,h₁,h₂,G.adj_comm w]
    _ = T.card / Δ := by rw [←Finset.sum_filter]; simp [T,div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hT) hΔ

theorem off_near (ι : V ↪ W) (G : SimpleGraph W) (D : SimpleGraph V) (sub : D ≤ G.comap ι)
    {Δ : ℝ} (hΔ : 0≤Δ) (h : ℕ) (a : V) (w : W) (ha : a ∉ nearSupport ι G h w) :
    push (A D Δ) (fun z=>PortLight.mark (G.Adj (ι z) w)) a ≤ h/Δ := by
  apply (step_port ι G D sub hΔ a w).trans (div_le_div_of_nonneg_right _ hΔ)
  exact_mod_cast (Nat.le_of_lt <| Nat.lt_of_not_ge ((mem_nearSupport ι G h a w).not.mp ha))

theorem powers_at_most {S:Mat V} {σ:ℝ} (h : Bi S) (hσ : 0≤σ) (he : ∀x y,S x y≤σ)
    {m:ℕ} (hm : 1 ≤ m) (x y:V): (S^m) x y ≤ σ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [pow_succ,Matrix.mul_apply]
  calc
    _ ≤ ∑z,(S^m) x z * σ := sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (he z y) ((h.pow m).nn x z)
    _ = (∑z,(S^m) x z)*σ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left hσ ((h.pow m).rows x)

theorem long_push (ι : V ↪ W) (G : SimpleGraph W) (D : SimpleGraph V) (sub : D ≤ G.comap ι)
    {Δ : ℝ} (hΔ : 0 < Δ) (hS : Bi (A D Δ)) (h : ℕ) {B : ℕ}
    (hc : ∀w,(nearSupport ι G h w).card ≤ B) (w : W) {m : ℕ} (hm : 2 ≤ m) (a : V) :
    push (A D Δ^m) (fun z=>PortLight.mark (G.Adj (ι z) w)) a ≤ ((h:ℝ)+B)/Δ := by
  change (A D Δ^m).mulVec (fun z=>PortLight.mark (G.Adj (ι z) w)) a ≤ ((h:ℝ)+B)/Δ
  apply ExceptionalMarks.long_mark (B := (B:ℝ)) (A D Δ) _ (nearSupport ι G h w) (Nat.cast_nonneg h) hΔ hS.nn hS.rows _ _
    (by exact_mod_cast hc w) (fun x hx=>off_near ι G D sub hΔ.le h x w hx) hm a
  · intro x y; simpa only [one_div,Wedge.adjM, Matrix.of_apply, A] using Wedge.adjM_bound D (Δ:=Δ) hΔ.le x y
  · intro x; unfold PortLight.mark; split <;> norm_num

end
end E713.Fine
