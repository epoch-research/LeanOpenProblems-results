import Submission.Spherical
import Submission.Row

/-! # A second moment estimate for a discrete rotation average

This is a scalar van der Corput argument for the cyclic vectors of
a positive definite function. We expand Gram tests directly. -/

namespace Erdos508.Average.Radial
open Finset
noncomputable section
variable {c : ℂ → ℝ} (S : Spin)

lemma rev (h : Radial c) (x y : ℂ) : c (x - y) = c (y - x) := by
  rw [← h.even,neg_sub]

def pair (c : ℂ → ℝ) (x : ℂ) (a b : ℝ) (y z : ℂ) : ℝ :=
  c (y-z) + a * (c y + c z) + b * (c (y-x) + c (z-x)) +
    (a^2 + b^2 + 2*a*b*c x)

lemma pair_pos (h : Radial c) (x : ℂ) (a b : ℝ) {β : Type} [Fintype β]
    (y : β → ℂ) : 0 ≤ ∑ i, ∑ j, pair c x a b (y i) (y j) := by
  let X (i : β) := (![y i, 0, x] : Fin 3 → ℂ)
  let v : Fin 3 → ℝ := ![1,a,b]
  have l (i j : β) : pair c x a b (y i) (y j) =
      ∑ r, ∑ s, v r * v s * c (X j s - X i r) := by
    simp [Fin.sum_univ_three,v,X,pair,h.one,h.even]
    rw [h.rev (y j) (y i), h.rev x (y i)]
    ring
  have w (i : β) : (∑ j, pair c x a b (y i) (y j)) =
      ∑ r, ∑ j, ∑ s, v r * v s * c (X j s - X i r) := by
    simp_rw [l]
    rw [sum_comm]
  have p := h.pd (fun t : β × Fin 3 => X t.1 t.2) (fun t => v t.2)
  simp only [Fintype.sum_prod_type] at p
  simp_rw [w]
  exact p

def main (S : Spin) (c : ℂ → ℝ) (z : Circle → ℂ) (v w : Circle) :=
  S (fun u => c (z (v*u) - z (w*u)))

lemma main_bnd (h : Radial c) (z : Circle → ℂ) (v : Circle) : Bnd (main S c z v) :=
  ⟨1,fun _ => S.bound fun _ => h.abs_le _⟩

lemma main_row (h : Radial c) (z : Circle → ℂ) (v : Circle) :
    S (main S c z v) = S (main S c z 1) := by
  refine Eq.trans (S.inv v _ (h.main_bnd S z v)).symm ?_
  apply S.cong
  intro w
  have b := h.bnd (fun u : Circle => z u - z (w*u))
  simpa only [main,one_mul,mul_assoc,mul_left_comm v w] using S.inv v _ b

lemma pair_bnd (h : Radial c) (x : ℂ) (a b : ℝ) (z : Circle → ℂ) (v w : Circle) :
    Bnd (fun u => pair c x a b (z (v*u)) (z (w*u))) := by
  unfold pair
  exact (((h.bnd _).add (Bnd.scale _ ((h.bnd _).add (h.bnd _)))).add
    (Bnd.scale _ ((h.bnd _).add (h.bnd _)))).add (Bnd.const _)

lemma pair_eval (h : Radial c) (x : ℂ) (a b : ℝ) (z : Circle → ℂ) (v w : Circle) :
    S (fun u => pair c x a b (z (v*u)) (z (w*u))) = main S c z v w +
    (2*a*S (fun u => c (z u)) + 2*b*S (fun u => c (z u - x)) + (a^2 + b^2 + 2*a*b*c x)) := by
  have bz (r : Circle) := h.bnd (fun u => z (r*u))
  have bx (r : Circle) := h.bnd (fun u => z (r*u) - x)
  have bd := h.bnd (fun u => z (v*u) - z (w*u))
  have e (r : Circle) : S (fun u => c (z (r*u))) = S (fun u => c (z u)) := S.inv r _ (h.bnd z)
  have e' (r : Circle) : S (fun u => c (z (r*u) - x)) = S (fun u => c (z u - x)) :=
    S.inv r _ (h.bnd (fun u => z u - x))
  have u := (bz v).add (bz w)
  have t := (bx v).add (bx w)
  unfold pair main
  change S.toMean _ = _
  rw [S.add ((bd.add (Bnd.scale a u)).add (Bnd.scale b t)) (Bnd.const _),S.const,
    S.add (bd.add (Bnd.scale a u)) (Bnd.scale b t), S.add bd (Bnd.scale a u), S.scale _ u,
    S.scale _ t,S.add (bz v) (bz w),S.add (bx v) (bx w)]
  rw [e,e,e',e']
  ring

/-- Cauchy inequality with two constant test vectors. -/
theorem moment (h : Radial c) (x : ℂ) (a b : ℝ) (z : Circle → ℂ) :
    0 ≤ S (main S c z 1) + (2*a*S (fun u => c (z u)) + 2*b*S (fun u => c (z u - x)) +
        (a^2 + b^2 + 2*a*b*c x)) := by
  let D := 2*a*S (fun u => c (z u)) + 2*b*S (fun u => c (z u - x)) + (a^2 + b^2 + 2*a*b*c x)
  let K (v w : Circle) := main S c z v w + D
  refine S.row_nonneg K (d := 1 + D) ?_ ?_ ?_ ?_ ?_
  · intro v w
    unfold K main
    exact congrArg (· + _) (S.cong fun _ => h.rev ..)
  · intro v
    simp only [K,main,sub_self,h.one]
    rw [S.const]
  · exact fun _ => (h.main_bnd S z _).add (Bnd.const D)
  · intro v
    unfold K
    rw [S.add (h.main_bnd S z _) (Bnd.const D), S.const,h.main_row]
  · intro n y
    let F (i j : Fin n) (u : Circle) := pair c x a b (z (y i*u)) (z (y j*u))
    have hf (i j) : Bnd (F i j) := h.pair_bnd ..
    have he (i j) : K (y i) (y j) = S.toMean (F i j) := (h.pair_eval ..).symm
    simp_rw [he, ← S.sum univ (F := F _) (fun i _ => hf _ i)]
    rw [← S.sum _ (fun i _ => Bnd.sum univ (F := F i) (fun _ _ => hf _ _))]
    exact S.nonneg (Bnd.sum univ fun _ _ => Bnd.sum univ fun _ _ => hf _ _)
      fun u => h.pair_pos x a b (fun i => z (y i*u))

lemma saturated (h : Radial c) (x : ℂ) (z : Circle → ℂ)
    (e : S (main S c z 1) = S (fun u => c (z u)) ^ 2) :
    S (fun u => c (z u - x)) = S (fun u => c (z u)) * c x := by
  let m := S (fun u => c (z u))
  let b := m * c x - S (fun u => c (z u - x))
  have a := h.moment S x (-m) b z
  rw [e] at a
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  unfold b m at a
  nlinarith [sq_nonneg (S (fun u => c (z u - x)) - S (fun u => c (z u)) * c x)]

end
end Erdos508.Average.Radial
