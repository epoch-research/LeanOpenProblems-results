import Submission.Proof.PackBox21

/-! # Uniform bad-pair receipts for a weighted square

A compact cofactor surplus forces positive *relative density* in a
fixed-gcd dyadic rectangle of actual anomalous pairs. Neither a logarithm,
a reciprocal gcd nor a probe-density factor is charged to the density.
- About the sign: `f` in `anomaly_box` and the discrepancy in
  `selberg_box` may have either sign.
- All uniform constants depend only on the prescribed normalized surplus,
  pointwise majorants and the fixed exponent window. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Box21

def depth (w T : ℕ) : ℕ := T*(Nat.log 2 w+1)
def ledger (T : ℕ) : ℝ := 4*T+8

lemma depth_bounds {w : ℕ} (hw : 0<w) (T : ℕ) : w^T ≤ 2^(depth w T) ∧ 2^(depth w T) ≤ (2*w)^T := by
  unfold depth; rw [Nat.mul_comm T,pow_mul]
  exact ⟨Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) w).le _,
    Nat.pow_le_pow_left (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hw.ne')) _⟩

lemma fixed_budgets {w : ℕ} (hw : 2≤w) (R T : ℕ) (hR : 0<R) (S : Finset ℕ) (hs : w.primesLE ⊆ S) :
    harm (gcds (depth w T) (avoids S)) ≤ ledger T ∧ harm (span R (depth w T) (avoids S)) ≤ ledger T := by
  let h := Nat.log 2 w
  have h0 : 1≤h := Nat.le_log_of_pow_le (by decide : 1<2) (by simpa using hw)
  have h₁ : (1:ℝ)≤h := by exact_mod_cast h0
  have hb := compact_budgets w R (depth w T) h S hs (Nat.pow_log_le_self _ (by omega)) hR
  have hJ : (depth w T:ℝ) ≤ 2*T*h := by unfold depth; push_cast; dsimp only [h] at *; nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg T)]
  have hU : (depth w T:ℝ)+h+3 ≤ ledger T*(h/2) := by unfold ledger; nlinarith
  exact ⟨(le_of_mul_le_mul_right ((hb.1.trans (by linarith : _ ≤ (depth w T:ℝ)+h+3)).trans hU) (by linarith : 0<(h:ℝ)/2)),
    (le_of_mul_le_mul_right (hb.2.trans hU) (by linarith : 0<(h:ℝ)/2))⟩

lemma Window.of_cofactor {M : ℝ} {B : Finset Pair} {R w T : ℕ} {P : ℕ→Prop} (hw : 0<w)
    (hl : ∀ x∈B, 0<x.1 ∧ x.1 ≤ R ∧ P x.1) (hr : ∀ x∈B, 0<x.2 ∧ x.2 ≤ R ∧ P x.2)
    (hR : (R:ℝ)^2 ≤ M) (hc : ∀ x∈B, M/(x.1.lcm x.2 : ℝ) ≤ (w:ℝ)^T) : Window B R (depth w T) P := by
  refine ⟨hl,hr,fun x hx => ?_⟩
  have hxpos : 0<x.1.lcm x.2 := Nat.lcm_pos (hl _ hx).1 (hr _ hx).1
  have h := hR.trans ((div_le_iff₀ (by exact_mod_cast hxpos)).mp (hc _ hx))
  have h' : R^2 ≤ w^T*x.1.lcm x.2 := by exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_right _ (depth_bounds hw T).1)

lemma Dense.macro {B R w T P α t} (H : Dense B R (depth w T) P α t) (hw : 0<w) :
    t.1 ≤ (2*w)^T ∧ R < ((2*w)^T*2)*(2^t.2.1) ∧ R < ((2*w)^T*2)*(2^t.2.2) := by
  obtain ⟨hg,hij⟩ := mem_product.mp H.index; obtain ⟨hi,hj⟩ := mem_product.mp hij
  have h := (depth_bounds hw T).2
  have hm := (Nat.mul_le_mul_right 2 h)
  exact ⟨(mem_Icc.mp (mem_filter.mp hg).1).2.trans h, (loc hi).2.trans_le (Nat.mul_le_mul_right _ hm),
    (loc hj).2.trans_le (Nat.mul_le_mul_right _ hm)⟩

/-- A dimensionless signed discrepancy of size `δ E` suffices; the
amplitude bound `K E / [d,e]` only has to hold on the true bad pairs. -/
theorem anomaly_box (T : ℕ) (δ K : ℝ) (hδ : 0<δ) (hK : 0≤K) :
    ∃ α:ℝ, 0<α ∧ ∀ (w R : ℕ) (S : Finset ℕ) (B : Finset Pair) (f : Pair→ℝ) (E : ℝ),
      2≤w → 0<R → w.primesLE ⊆ S → Window B R (depth w T) (avoids S) → 0<E →
      (∀ x∈B, f x ≤ K*E/(x.1.lcm x.2:ℝ)) → δ*E ≤ ∑ x∈B, f x → ∃ t, Dense B R (depth w T) (avoids S) α t := by
  let L := ledger T
  have hL : 0<L := by dsimp [L,ledger]; positivity
  let C := (K+1)*L*(2*L)^2
  have hC : 0<C := by dsimp [C]; positivity
  let α := δ/(2*C)
  have hα : 0<α := div_pos hδ (by positivity)
  refine ⟨α,hα,?_⟩; intro w R S B f E hw hR hS H hE hf hsur
  apply H.extract (avoids_hered _) hR f (mul_nonneg hK hE.le) hα.le hf
  obtain ⟨hg,hs⟩ := fixed_budgets hw R T hR S hS
  calc
    _ ≤ α*((K+1)*E)*L*(2*L)^2 := by
      have hg0 := harm_nonneg (gcds (depth w T) (avoids S))
      have hs0 := harm_nonneg (span R (depth w T) (avoids S))
      gcongr; linarith
    _ = δ*E/2 := by change δ/(2*C)*((K+1)*E)*L*(2*L)^2 = _; field_simp; dsimp [C]; ring
    _ < δ*E := by nlinarith [mul_pos hδ hE]
    _ ≤ _ := hsur

/-- Actual Selberg products, allowing arbitrary signs on the amplitudes
and row errors. Coefficients may already include the normalizer `G`.
This is uniform simultaneously in every starting point, both levels and
the set of truly anomalous pairs. -/
theorem selberg_box (T : ℕ) (δ U C : ℝ) (hδ : 0<δ) (hC : 0≤C) :
    ∃ α:ℝ, 0<α ∧ ∀ (w R : ℕ) (S : Finset ℕ) (B : Finset Pair) (a b : ℕ→ℝ) (z : ℕ→ℝ) (M E : ℝ),
      2≤w → 0<R → w.primesLE ⊆ S → (R:ℝ)^2 ≤ M → 0<E →
      (∀ x∈B, 0<x.1 ∧ x.1≤R ∧ avoids S x.1) → (∀ x∈B, 0<x.2 ∧ x.2≤R ∧ avoids S x.2) →
      (∀ x∈B, M/(x.1.lcm x.2:ℝ) ≤ (w:ℝ)^T) →
      (∀ x∈B, |a x.1| ≤ U ∧ |b x.2| ≤ U) → (∀ x∈B, |z (x.1.lcm x.2)| ≤ C*E/(x.1.lcm x.2:ℝ)) →
      δ*E ≤ ∑ x∈B, a x.1*b x.2*z (x.1.lcm x.2) → ∃ t, Dense B R (depth w T) (avoids S) α t := by
  obtain ⟨α,hα,h⟩ := anomaly_box T δ (U^2*C) hδ (mul_nonneg (sq_nonneg _) hC)
  refine ⟨α,hα,?_⟩; intro w R S B a b z M E hw hR hS hM hE hl hr hc hab hz hsur
  apply h w R S B _ E hw hR hS (Window.of_cofactor (by omega) hl hr hM hc) hE _ hsur
  intro x hx
  calc
    _ ≤ |a x.1*b x.2*z (x.1.lcm x.2)| := le_abs_self _
    _ ≤ U*U*(C*E/(x.1.lcm x.2:ℝ)) := by have hU := (abs_nonneg _).trans (hab _ hx).1; rw [abs_mul,abs_mul]; gcongr <;> first | exact (hab _ hx).1 | exact (hab _ hx).2 | exact hz _ hx
    _ = _ := by ring

end Erdos970.Box21
