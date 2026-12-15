import Submission.Cu.Base
import Submission.Cu.SpliceExtend

/-!
The two fields of labels form a tensor product with faithful evaluations at both
pairs of centers. To prescribe the vertex as well, adjoin one square root before
extending those evaluations. Its two signs are interchangeable by `disc_nonsquare`.
-/

noncomputable section
namespace Erdos104.Cu

namespace Splice
variable {K : Type} [Field K] {k : Subfield K} {p a b : Pt K}

private theorem image_inc (ha : onC a p) (f : Aut k) (h1 : f p.1 = p.1) (h2 : f p.2 = p.2) :
    onC (f a.1, f a.2) p := by
  unfold onC at ha ⊢
  simpa only [map_mul, map_sub, h1, h2, map_one] using congrArg f ha

private theorem root (ha : Arc k a) (hb : Arc k b) (f g : K →ₐ[k] K)
    (hi : onC (f a.1, f a.2) p) (hj : onC (g b.1, g b.2) p) :
    branch (f a.1, f a.2) (g b.1, g b.2) p ^ 2 = pair a.1 b.1 f g (disc ha hb) := by
  rw [branch_sq hi hj, disc, map_sub, map_pow, map_mul, map_ofNat, pair_delta]
  rfl

private theorem fix_of_branch [CharZero K] {a' b' : Pt K}
    (ha : onC a p) (hi : onC a' p) (hj : onC b' p) (hne : a' ≠ b') (σ : Aut k)
    (ha1 : σ a.1 = a'.1) (ha2 : σ a.2 = a'.2) (hb1 : σ b.1 = b'.1) (hb2 : σ b.2 = b'.2)
    (ht : σ (branch a b p) = branch a' b' p) : σ p.1 = p.1 ∧ σ p.2 = p.2 := by
  simp only [branch, map_mul, map_sub, map_ofNat, ha1, ha2, hb1, hb2] at ht
  have e := sub_left_inj.mp (mul_right_cancel₀ (ne_snd hi hj hne) ht)
  have hp1 : σ p.1 = p.1 := sub_left_inj.mp (mul_left_cancel₀ two_ne_zero e)
  refine ⟨hp1, (congrArg σ (inc_eq ha)).trans ?_⟩
  rw [map_add, map_inv₀, map_sub, hp1, ha1, ha2, ← inc_eq hi]

end Splice

open Splice
open scoped TensorProduct
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
variable {k : Subfield K} [IsAlgClosed k] [Countable k] {p : Pt K}

/-- At a generic vertex p the allowed pairs of Galois conjugate labels include every pair with distinct centers, barring the low-degree exception ruled out by hsep. -/
theorem splice (hp : plane k p) (x y : Label k p) (hne : x.a ≠ y.a)
    (hsep : ∃ σ : Aut k, σ y.a.1 = x.a.1 ∧ σ y.a.2 ≠ x.a.2)
    (f g : Aut k) (f1 : f p.1 = p.1) (f2 : f p.2 = p.2)
    (g1 : g p.1 = p.1) (g2 : g p.2 = p.2)
    (hfg : (f x.a.1, f x.a.2) ≠ (g y.a.1, g y.a.2)) :
    ∃ σ : Aut k, σ p.1 = p.1 ∧ σ p.2 = p.2 ∧
      (∀ z, Alg (Adj k {x.a.1}) z → σ z = f z) ∧
      (∀ z, Alg (Adj k {y.a.1}) z → σ z = g z) := by
  let i := AlgHom.id k K
  have hi := image_inc x.inc f f1 f2
  have hj := image_inc y.inc g g1 g2
  -- Both evaluations of the joint ring are injective.
  have hxy : Apart k x.a.1 y.a.1 := independent hp x.inc y.inc hne
    (map_over i x.curve.dep) (map_over i y.curve.dep)
  have hxy' := independent hp hi hj hfg
    (map_over f.toAlgHom x.curve.dep) (map_over g.toAlgHom y.curve.dep)
  -- In each evaluation choose the branch corresponding to the original p.
  have := countable_joint k x.a.1 y.a.1
  obtain ⟨σ, hσ, ht⟩ := extend_quadratic (disc_nonsquare x.curve y.curve hsep)
    (pair x.a.1 y.a.1 i i) (pair x.a.1 y.a.1 f.toAlgHom g.toAlgHom)
    (pair_injective hxy) (pair_injective hxy')
    (root x.curve y.curve i i x.inc y.inc) (root x.curve y.curve f.toAlgHom g.toAlgHom hi hj)
  have hx (z : K) (hz : z ∈ acl k x.a.1) : σ z = f z := by
    have h := hσ (1 ⊗ₜ[k] (⟨z, hz⟩ : acl k x.a.1))
    rw [pair_right, pair_right] at h
    exact h
  have hy (z : K) (hz : z ∈ acl k y.a.1) : σ z = g z := by
    have h := hσ ((⟨z, hz⟩ : acl k y.a.1) ⊗ₜ[k] 1)
    rw [pair_left, pair_left] at h
    exact h
  obtain ⟨h1, h2⟩ := fix_of_branch (b := y.a) x.inc hi hj hfg σ
    (hx _ (self_mem_acl k _)) (hx _ (mem_acl.mpr x.curve.dep))
    (hy _ (self_mem_acl k _)) (hy _ (mem_acl.mpr y.curve.dep)) ht
  exact ⟨σ, h1, h2, fun z hz ↦ hx z (mem_acl.mpr hz), fun z hz ↦ hy z (mem_acl.mpr hz)⟩

end Erdos104.Cu
