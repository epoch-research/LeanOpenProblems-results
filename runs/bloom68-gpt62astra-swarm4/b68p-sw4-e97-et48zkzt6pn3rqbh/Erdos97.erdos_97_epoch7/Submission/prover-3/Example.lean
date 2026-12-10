import Submission.Box
import Submission.Spin
import Submission.Levels

/-! # The box counterexample as a convex-independent set in the Euclidean plane -/

open EuclideanGeometry
namespace Example97
open Levels97

private theorem phase_flip {E : Type*} [Fintype E] (u : E → ℂ) (b : E → Bool) (e : E) (h : b e = false) :
    Spin.phase u (Box97.flip b e) = Spin.phase u b * u e := by
  classical
  let v (b : E → Bool) (f : E) : ℂ := if b f then u f else 1
  have hv : (∏ f ∈ Finset.univ.erase e, v (Box97.flip b e) f) =
      ∏ f ∈ Finset.univ.erase e, v b f := Finset.prod_congr rfl fun f hf => by
        dsimp only [v]; rw [Box97.flip_of_ne _ (Finset.ne_of_mem_erase hf)]
  change (∏ f, v (Box97.flip b e) f) = (∏ f, v b f) * u e
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e), hv,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  simp [v, h]

private def pt (z : ℂ) : ℝ² := WithLp.toLp 2 ![z.re,z.im]

private theorem pt_inj : Function.Injective pt := by
  intro z w h
  exact Complex.ext (congrArg (fun p : ℝ² => p 0) h) (congrArg (fun p : ℝ² => p 1) h)

private theorem pdist (z w : ℂ) : dist (pt z) (pt w) = ‖z-w‖ := by
  apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [pt, Real.dist_eq, pow_two]

theorem witness : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, 4 ≤ (A.filter (fun q => dist p q = 2)).card := by
  classical
  let c : Mask ⊕ Mask → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let xx : Mask ⊕ Mask → ℝ := Sum.elim x x
  let ff : Mask ⊕ Mask → ℝ := Sum.elim fA fB
  have sep : ∀ i j, i ≠ j → c i = c j → 2*|ff i-ff j| < (xx i-xx j)^2 := by
    intro i j h hc
    rcases i with S | S <;> rcases j with T | T
    · exact sepA (fun heq => h (congrArg Sum.inl heq))
    · cases hc
    · cases hc
    · exact sepB (fun heq => h (congrArg Sum.inr heq))
  obtain ⟨h,u,_,hu,hedge,hdist,hrad⟩ := Spin.exists_box c xx ff (Sum.inl ∘ src) (Sum.inr ∘ dst)
    (fun _ => rfl) (fun _ => rfl) edge_eq sep
  obtain ⟨S,hS,hcore⟩ := Box97.box_core_four src dst src_dst_injective box_density
  let Z (v : Box97.Label Mask Mask Edge) : ℂ := Spin.phase u v.2 * Spin.base (c v.1) (xx v.1) (ff v.1) h
  have harc {v w : Box97.Label Mask Mask Edge} (hvw : Box97.Arc src dst v w) : ‖Z v - Z w‖ = 2 := by
    obtain ⟨e,hv,hw,hb,hf⟩ := hvw
    dsimp only [Z]
    rw [hv, hw, hf, phase_flip u v.2 e hb, mul_assoc, ← mul_sub, norm_mul, Spin.norm_phase hu, one_mul]
    exact hedge e
  have hadj {v w : Box97.Label Mask Mask Edge} (hvw : Box97.Adj src dst v w) : ‖Z v - Z w‖ = 2 := by
    rcases hvw with f | f
    · exact harc f
    · rw [norm_sub_rev]; exact harc f
  let F v := pt (Z v)
  let A := S.image F
  refine ⟨A, hS.image _, ?_, ?_⟩
  · intro p hp hbad
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    let L (p : ℝ²) := (Z v).re * p 0 + (Z v).im * p 1
    have lin : IsLinearMap ℝ L := by
      refine ⟨?_, ?_⟩
      · intro a b; simp [L, PiLp.add_apply]; ring
      · intro a b; simp [L, PiLp.smul_apply]; ring
    have sub : (A : Set ℝ²) \ {F v} ⊆ {p | L p < L (F v)} := by
      intro p hp'
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp'.1
      have ne : Z v ≠ Z w := fun h => hp'.2 (by change F w = F v; exact congrArg pt h.symm)
      have hh := hrad v.1 w.1 v.2 w.2 ne
      change ‖Z w‖^2 < ‖Z v‖^2 + ‖Z v - Z w‖^2 at hh
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hh
      change (Z v).re * (Z w).re + (Z v).im * (Z w).im < (Z v).re * (Z v).re + (Z v).im * (Z v).im
      linarith
    exact (lt_irrefl (L (F v))) (convexHull_min sub (convex_halfSpace_lt lin _) hbad)
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f,hf,hinj⟩ := hcore v hv
    let g := F ∘ f
    have hg : Function.Injective g := by
      intro i j he
      apply hinj
      by_contra hn
      exact hdist _ _ _ _ hn (pt_inj he)
    have H : Finset.univ.image g ⊆ A.filter (fun q => dist (F v) q = 2) := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hf i).1, (pdist _ _).trans (hadj (hf i).2)⟩
    simpa only [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card H

end Example97
