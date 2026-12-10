import Submission.Proof.VelocityReflectBase

/-! # Real-polynomial degree calculus for the lifted test

A row has six complex, i.e. twelve real, coordinates. Constants in the
polynomials can be arbitrary numerical parameters at the matched reading.
-/
namespace Audit104.VelocityReflect.Format
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate Classical

abbrev Row := Fin 6 → ℂ
abbrev RP := MvPolynomial (Fin 6 × Bool) ℝ

def coords (r : Row) (j : Fin 6 × Bool) : ℝ := if j.2 then (r j.1).im else (r j.1).re

def RealDeg (d : ℕ) (f : Row → ℝ) : Prop :=
  ∃ p : RP, p.totalDegree ≤ d ∧ ∀ r, MvPolynomial.eval (coords r) p = f r

namespace RealDeg
variable {d e : ℕ} {f g : Row → ℝ}

theorem weaken (h : RealDeg d f) (hd : d ≤ e) : RealDeg e f :=
  let ⟨p,hp,he⟩ := h; ⟨p,hp.trans hd,he⟩

theorem const (v : ℝ) (d : ℕ) : RealDeg d (fun _ ↦ v) := ⟨MvPolynomial.C v,by simp,by simp⟩

theorem add (hf : RealDeg d f) (hg : RealDeg d g) : RealDeg d (fun r ↦ f r + g r) := by
  obtain ⟨p,hp,h⟩ := hf; obtain ⟨q,hq,k⟩ := hg
  exact ⟨p+q,(MvPolynomial.totalDegree_add ..).trans (max_le hp hq), by simp [h,k]⟩

theorem sub (hf : RealDeg d f) (hg : RealDeg d g) : RealDeg d (fun r ↦ f r - g r) := by
  obtain ⟨p,hp,h⟩ := hf; obtain ⟨q,hq,k⟩ := hg
  exact ⟨p-q,(MvPolynomial.totalDegree_sub ..).trans (max_le hp hq),by simp [h,k]⟩

theorem mul (hf : RealDeg d f) (hg : RealDeg e g) : RealDeg (d+e) (fun r ↦ f r * g r) := by
  obtain ⟨p,hp,h⟩ := hf; obtain ⟨q,hq,k⟩ := hg
  exact ⟨p*q,(MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add hp hq),by simp [h,k]⟩

theorem neg (hf : RealDeg d f) : RealDeg d (fun r ↦ -f r) := by
  obtain ⟨p,hp,h⟩ := hf; exact ⟨-p, by simpa using hp, by simp [h]⟩

end RealDeg

structure CDeg (d : ℕ) (f : Row → ℂ) : Prop where
  re : RealDeg d (fun r ↦ (f r).re)
  im : RealDeg d (fun r ↦ (f r).im)

namespace CDeg
variable {d e : ℕ} {f g : Row → ℂ}

theorem weaken (h : CDeg d f) (hd : d ≤ e) : CDeg e f := ⟨h.re.weaken hd,h.im.weaken hd⟩

theorem const (u : ℂ) (d : ℕ) : CDeg d (fun _ ↦ u) := ⟨.const _ _,.const _ _⟩

theorem var (i : Fin 6) : CDeg 1 (fun r ↦ r i) :=
  ⟨⟨MvPolynomial.X (i,false),by simp,by simp [coords]⟩,⟨MvPolynomial.X (i,true),by simp,by simp [coords]⟩⟩

theorem add (hf : CDeg d f) (hg : CDeg d g) : CDeg d (fun r ↦ f r + g r) := ⟨hf.re.add hg.re,hf.im.add hg.im⟩

theorem sub (hf : CDeg d f) (hg : CDeg d g) : CDeg d (fun r ↦ f r - g r) := ⟨hf.re.sub hg.re,hf.im.sub hg.im⟩

theorem mul (hf : CDeg d f) (hg : CDeg e g) : CDeg (d+e) (fun r ↦ f r * g r) :=
  ⟨(hf.re.mul hg.re).sub (hf.im.mul hg.im),(hf.re.mul hg.im).add (hf.im.mul hg.re)⟩

theorem conj' (hf : CDeg d f) : CDeg d (fun r ↦ conj (f r)) := ⟨hf.re,hf.im.neg⟩

theorem pow₁ (hf : CDeg 1 f) (n : ℕ) : CDeg n (fun r ↦ f r ^ n) := by
  induction n with
  | zero => simpa using const 1 0
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (t : Finset ι) (f : ι → Row → ℂ) (H : ∀ i ∈ t, CDeg d (f i)) :
    CDeg d (fun r ↦ ∑ i ∈ t, f i r) := by
  induction t using Finset.induction_on with
  | empty => simpa using const 0 d
  | insert i t hi ih =>
    rw [forall_mem_insert] at H
    simpa only [sum_insert hi] using (H.1.add (ih H.2))

private theorem subst {R : Type*} [CommSemiring R] (φ : Row → R →+* ℂ) (P : R[X])
    (h : ∀ i, CDeg d (fun r ↦ φ r (P.coeff i))) (hp : P.natDegree ≤ e) (hx : CDeg 1 f) :
    CDeg (d+e) (fun r ↦ P.eval₂ (φ r) (f r)) := by
  simp_rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp)]
  exact sum _ _ fun i hi ↦ ((h i).mul (hx.pow₁ i)).weaken (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hi)) d)

theorem wall {D : ℕ} {G : Plane} (hd : Bounded D G) (hz : CDeg 1 f) (hv : CDeg 1 g) :
    CDeg (2*D) (fun r ↦ value G (f r) (g r)) := by
  rw [two_mul]; simp only [value,LineSweep.value,eval_map]
  apply subst _ _ _ hd.1 hv
  intro i
  have h := subst (fun _ ↦ RingHom.id ℂ) (G.coeff i) (d := 0) (fun j ↦ const _ _) (hd.2 i) hz
  simp only [zero_add] at h; exact h

end CDeg
end
end Audit104.VelocityReflect.Format
