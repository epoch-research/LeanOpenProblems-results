import Submission.E773.TrianglePeaks15
import Submission.E773.TernaryFilter

/-! # Integer-plane specialization of the soft triangle inverse

`Chart.plane_macro` feeds the exact signed filter directly into `grid_peaks`.
Consequently `plane_peaks` needs neither a Fourier identity nor a Fourier
norm callback: only rich physical sums, physical budgets and the averaged
bounded-leg sieve. -/
noncomputable section
namespace E773.TrianglePeaks15
open Finset

namespace Chart
variable (F : Chart)

def coeffZ (i : Fin 3) : ℤ := if F.flip i then -(F.factor i : ℤ) else (F.factor i : ℤ)

@[simp] theorem coe_coeffZ (i : Fin 3) : (F.coeffZ i : ℝ) = F.carrier i := by
  cases h : F.flip i <;> simp [coeffZ,carrier,h]

@[simp] theorem natAbs_coeffZ (i : Fin 3) : (F.coeffZ i).natAbs = F.factor i := by
  cases h : F.flip i <;> simp [coeffZ,h]

/-- Real frequencies, including the negative orientations, match exactly. -/
theorem I_eq_gridRow (N : ℕ) (X : Finset ℤ) (p : Fin 2) (θ : ℝ) :
    F.I N X p θ = TernaryFilter.gridRow N F.P X (F.coeffZ 0) (F.coeffZ 1) (F.coeffZ 2)
      (F.w 0 p) (F.w 1 p) (F.w 2 p) θ := by
  rw [I_eq_sum, TernaryFilter.gridRow]
  simp only [coe_coeffZ, mul_div_assoc, W]
  rfl

/-- Unnormalized sum in one parity tag on the primitive signed equation. -/
def plane (X : Finset ℤ) (p : Fin 2) : ℂ := ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X,
  if F.coeffZ 0*x + F.coeffZ 1*y + F.coeffZ 2*z = 0 then F.w 0 p x * F.w 1 p y * F.w 2 p z else 0

/-- Full physical sum after parity splitting and the original `1/U²` normalization. -/
def planeSum (X : Finset ℤ) (U : ℝ) : ℂ := (∑ p, F.plane X p) / (U : ℂ)^2

def mesh (N : ℕ) : ℕ := (F.a+F.b+F.c) * N + 1

theorem mesh_diam (N : ℕ) (i : Fin 3) : 2*N < F.q i * F.mesh N := by
  have h : 2 ≤ F.a+F.b+F.c := by have := F.ha; have := F.hb; omega
  have hlen : 2*N < F.mesh N := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ h)
  exact hlen.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos (F.q i)))

theorem plane_macro {N L : ℕ} (U : ℝ) {X : Finset ℤ} (hN : 0 < N)
    (hX : X ⊆ Icc (-(N:ℤ)) N) (hL : (F.a+F.b+F.c)*N < L) :
    F.planeSum X U = ((N:ℝ)^3/(U^2*F.P)) • ∑ p, avgC (range L) (fun k => F.I N X p ((k:ℝ)/L)) := by
  have hD : ((F.coeffZ 0).natAbs + (F.coeffZ 1).natAbs + (F.coeffZ 2).natAbs)*N < L := by
    simp only [natAbs_coeffZ]; exact hL
  have hp : 0 < F.P := Nat.mul_pos (Nat.mul_pos F.ha F.hb) F.hc
  unfold planeSum
  rw [sum_div, Finset.smul_sum]
  apply sum_congr rfl; intro p _
  calc F.plane X p / (U:ℂ)^2 = (N:ℂ)^3/((F.P:ℂ)*(U:ℂ)^2) * (1/(L:ℂ)) *
      ∑ k ∈ range L, TernaryFilter.gridRow N F.P X (F.coeffZ 0) (F.coeffZ 1) (F.coeffZ 2)
        (F.w 0 p) (F.w 1 p) (F.w 2 p) ((k:ℝ)/L) :=
        TernaryFilter.ternary_filter hN hp hX _ _ _ hD _ _ _ _
    _ = _ := by
      simp only [← I_eq_gridRow, avgC, card_range, Complex.real_smul]
      push_cast
      ring

end Chart

/-- Version of the full inverse from a *physical* plane response. `F.coeffZ`
is the same signed triple used on both sides. -/
theorem plane_peaks {ι : Type*} (R : Finset ι) (F : ι → Chart) (N : ℕ) (X : Finset ℤ)
    (E : Fin 3 → ℝ) {U Y t s D M τ B₁ B₂ : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hN : (N:ℝ)=U*Y) (ht : 0 < t) (hs : 0 < s)
    (hD : 0 < D) (hM : 0 < M) (hτ : 0 < τ) (hE : ∀ i, 0 < E i)
    (hX : X ⊆ Icc (-(N:ℤ)) N) (hq : ∀ l ∈ R, ∀ i, (F l).q i ≤ N)
    (hrich : ∀ l ∈ R, t ≤ ((F l).planeSum X U).re)
    (hen : ∀ l ∈ R, ∀ i p, (∑ z ∈ X, ‖(F l).w i p z‖^2)/N ≤ E i)
    (hmass : ∀ l ∈ R, ∀ i p, (∑ z ∈ X, ‖(F l).w i p z‖)/N ≤ M)
    (hprice : ∀ l ∈ R, D + Chart.tailPrice (fun i => 3*E i) τ ≤ t^3*(F l).P/(8*Y^6*E 0*E 1*E 2))
    (hsieve : ∀ (p : Fin 2) (ω : ι → ℝ),
      (∑ l ∈ R, (F l).tailSq N X s 1 p (ω l)) ≤ B₁ ∧
      (∑ l ∈ R, (F l).tailSq N X s 2 p (ω l)) ≤ B₂) :
    ∃ p : Fin 2, ∃ G ⊆ R, (R.card:ℝ)/2 - (B₁+B₂)/τ^2 ≤ G.card ∧ ∀ l ∈ G,
      ∃ k < (F l).mesh N, ∃ j < (F l).P, (F l).Peaks N X s (D*s^4/(3*E 1*(3*E 2)))
        (D*s^4/(3*E 1*(3*E 2)*M^2)) p (((k:ℝ)/(F l).mesh N+j)/(F l).P) := by
  have hNpos : 0 < N := by exact_mod_cast (hN.symm ▸ mul_pos hU hY : 0 < (N:ℝ))
  obtain ⟨p,G,hG,hsize,hgood⟩ := grid_peaks R F N X (fun l => (F l).mesh N) (fun l => (F l).planeSum X U) E
    hU hY hN ht hs hD hM hτ hE hX hq (fun l _ i => (F l).mesh_diam N i) hrich
    (fun l _ => (F l).plane_macro U hNpos hX (Nat.lt_succ_self _)) hen hmass hprice (fun p ω _ => hsieve p ω)
  refine ⟨p,G,hG,hsize,?_⟩
  intro l hl
  obtain ⟨k,hk,_,hj⟩ := hgood l hl
  exact ⟨k,hk,hj⟩

end E773.TrianglePeaks15
