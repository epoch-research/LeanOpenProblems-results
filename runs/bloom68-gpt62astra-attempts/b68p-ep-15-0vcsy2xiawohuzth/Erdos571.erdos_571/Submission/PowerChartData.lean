import Submission.PowerModel

/-! The charts used in the power obstruction. The same chart expressions are used
in the formal parameter ring and in an extension field; `Chart.specialize` relates them. -/

noncomputable section
namespace Erdos571.Power.Charts

open Finset CleanPowerCertificates

section Coordinates

variable {R : Type} [CommRing R] {n : ℕ}

/-- Evaluate the univariate polynomial specified by a block of coefficients. -/
def blockVal (b : Fin n → R) (t : R) : R := ∑ h, b h * t ^ (h : ℕ)

/-- The same coefficient block as a formal polynomial, including when `n = 0`. -/
def blockPoly (b : Fin n → R) : Polynomial R := ((Polynomial.degreeLTEquiv R n).symm b).1

theorem blockPoly_degree (b : Fin n → R) : (blockPoly b).degree < n :=
  Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv R n).symm b).2

theorem blockPoly_coeff (b : Fin n → R) (h : Fin n) : (blockPoly b).coeff h = b h :=
  congrFun ((Polynomial.degreeLTEquiv R n).apply_symm_apply b) h

theorem blockPoly_eval (b : Fin n → R) (t : R) : (blockPoly b).eval t = blockVal b t := by
  calc
    _ = ∑ h : Fin n, (blockPoly b).coeff h * t ^ (h : ℕ) :=
      Polynomial.eval_eq_sum_degreeLTEquiv ((Polynomial.degreeLTEquiv R n).symm b).2 t
    _ = _ := by simp only [blockPoly_coeff, blockVal]

/-- Read vector coordinates as successive coefficients, in a fixed order independent of `R`. -/
def projection {U : Type} [Fintype U] (u : U → R) (t : R) : R :=
  blockVal (fun h => u ((Fintype.equivFin U).symm h)) t

variable {K B : Type} [Field K] [CommRing B] [Algebra K R] [Algebra K B]

theorem map_blockVal (φ : R →ₐ[K] B) (b : Fin n → R) (t : R) :
    φ (blockVal b t) = blockVal (fun h => φ (b h)) (φ t) := by
  simp [blockVal]

theorem map_projection (φ : R →ₐ[K] B) {U : Type} [Fintype U] (u : U → R) (t : R) :
    φ (projection u t) = projection (fun i => φ (u i)) (φ t) :=
  map_blockVal _ _ _

end Coordinates

/-- Separating projections can always use a node from the base field, even when
all the input coordinates live in an extension. -/
theorem exists_projection {K L E U : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
    [Fintype E] [Fintype U] (input : E → U → L) (hi : Function.Injective input)
    (hcard : (Fintype.card E)^2 * Fintype.card U < Fintype.card K) :
    ∃ μ : K, Function.Injective (fun e => projection (input e) (algebraMap K L μ)) := by
  classical
  let b (e : E) (h : Fin (Fintype.card U)) := input e ((Fintype.equivFin U).symm h)
  let g (e : E) := blockPoly (b e)
  have hg : Function.Injective g := by
    intro e e' he
    apply hi
    funext i
    have he' := congrArg (fun f : Polynomial L => f.coeff (Fintype.equivFin U i)) he
    simpa only [g, blockPoly_coeff, b, Equiv.symm_apply_apply] using he'
  let emb : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  obtain ⟨t, ht, hsep⟩ := separating_node g hg (univ.map emb)
    (fun e => Polynomial.natDegree_le_of_degree_le (blockPoly_degree (b e)).le)
    (by simpa only [card_map, card_univ] using hcard)
  obtain ⟨μ, _, rfl⟩ := mem_map.mp ht
  exact ⟨μ, by simpa only [g, blockPoly_eval, projection, b, emb, Function.Embedding.coeFn_mk] using hsep⟩

section Indices

/-- Each block has one coefficient for each degree below the number of edges. -/
abbrev Coeff (K : Type) (a d k : ℕ) := K × Fin a × Fin (k * (a + d))

structure Chart (K : Type) (r a d k : ℕ) where
  left : EIdx a d k → Vert r a k
  right : EIdx a d k → Vert r a k
  obs : Fin k → Vert r a k
  coord : Pos a d
  node : K

instance {K : Type} [Fintype K] {r a d k : ℕ} : Fintype (Chart K r a d k) :=
  Fintype.ofEquiv ((EIdx a d k → Vert r a k) × (EIdx a d k → Vert r a k) ×
      (Fin k → Vert r a k) × Pos a d × K)
    { toFun := fun (l, h, obs, i, μ) => ⟨l, h, obs, i, μ⟩
      invFun := fun j => (j.left, j.right, j.obs, j.coord, j.node)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {K R : Type} {r a d k : ℕ}

/-- Parameters: vertex coordinates, coefficients outside `node`, and one scalar. -/
abbrev Chart.Param (j : Chart K r a d k) :=
  (Vert r a k × Pos a d) ⊕ (({μ : K // μ ≠ j.node} × Fin a × Fin (k * (a + d))) ⊕ Unit)

variable [Field K] [CommRing R] [Algebra K R]

def edgeInput (A : Vert r a k → Vec a d R) (l h : EIdx a d k → Vert r a k) (e : EIdx a d k) :
    Pos a d ⊕ Fin d → R :=
  Sum.elim (A (l e)) (fun i => A (h e) (.inr i))

def edgeNode (A : Vert r a k → Vec a d R) (l h : EIdx a d k → Vert r a k) (μ : K)
    (e : EIdx a d k) : R := projection (edgeInput A l h e) (algebraMap K R μ)

variable [Fintype K]

/-- Sum of univariate blocks, one for each base-field projection. -/
def rule (k : ℕ) (c : Coeff K a d k → R) : Rule a d R := fun x w i =>
  ∑ μ : K, blockVal (fun q => c (μ, i, q)) (projection (Sum.elim x w) (algebraMap K R μ))

end Indices

namespace Chart
variable {K R B : Type} {r a d k : ℕ} (j : Chart K r a d k)

def vertex (u : j.Param → R) (v : Vert r a k) (s : Pos a d) : R := u (.inl (v, s))

def freeCoeff (u : j.Param → R) (μ : {t : K // t ≠ j.node}) (i : Fin a)
    (q : Fin (k * (a + d))) : R := u (.inr (.inl (μ, i, q)))

variable [Field K] [Fintype K] [DecidableEq K] [CommRing R] [Algebra K R]

def residual (u : j.Param → R) (i : Fin a) (e : EIdx a d k) : R :=
  j.vertex u (j.right e) (.inl i) - ∑ μ : {t : K // t ≠ j.node},
    blockVal (j.freeCoeff u μ i) (edgeNode (j.vertex u) j.left j.right μ.val e)

/-- Recover the omitted block symbolically, leaving the reciprocal of the
product of the denominators as an independent parameter. -/
def interpolant (u : j.Param → R) (i : Fin a) : Polynomial R :=
  chartInterpolant (edgeNode (j.vertex u) j.left j.right j.node) (j.residual u i)
    (u (.inr (.inr ())))

def output (u : j.Param → R) : Fin k ⊕ Coeff K a d k → R :=
  Sum.elim (fun s => j.vertex u (j.obs s) j.coord) (fun (μ, i, q) =>
    if hh : μ = j.node then (j.interpolant u i).coeff q else j.freeCoeff u ⟨μ, hh⟩ i q)

variable [CommRing B] [Algebra K B]

omit [Fintype K] [DecidableEq K] in
theorem map_edgeNode (φ : R →ₐ[K] B) (u : j.Param → R) (μ : K) (e : EIdx a d k) :
    φ (edgeNode (j.vertex u) j.left j.right μ e) =
      edgeNode (j.vertex (φ ∘ u)) j.left j.right μ e := by
  rw [edgeNode, map_projection, φ.commutes]
  apply congrArg (fun v => projection v (algebraMap K B μ))
  funext s
  cases s <;> rfl

theorem map_residual (φ : R →ₐ[K] B) (u : j.Param → R) (i : Fin a) (e : EIdx a d k) :
    φ (j.residual u i e) = j.residual (φ ∘ u) i e := by
  simp only [residual, map_sub, map_sum, map_blockVal, j.map_edgeNode]
  rfl

theorem map_interpolant (φ : R →ₐ[K] B) (u : j.Param → R) (i : Fin a) :
    (j.interpolant u i).map φ.toRingHom = j.interpolant (φ ∘ u) i := by
  unfold interpolant
  rw [chartInterpolant_map]
  congr 1
  · funext e
    exact j.map_edgeNode φ u j.node e
  · funext e
    exact j.map_residual φ u i e

theorem map_output (φ : R →ₐ[K] B) (u : j.Param → R) (b : Fin k ⊕ Coeff K a d k) :
    φ (j.output u b) = j.output (φ ∘ u) b := by
  rcases b with s | ⟨μ, i, q⟩
  · rfl
  · by_cases hh : μ = j.node
    · simp only [output, Sum.elim_inr, dif_pos hh]
      exact (Polynomial.coeff_map φ.toRingHom _).symm.trans
        (congrArg (fun f : Polynomial B => f.coeff q) (j.map_interpolant φ u i))
    · simp only [output, Sum.elim_inr, dif_neg hh]
      rfl

/-- The parametrization over the fixed base field. -/
def polys : Fin k ⊕ Coeff K a d k → MvPolynomial j.Param K := j.output MvPolynomial.X

theorem specialize (u : j.Param → R) (b : Fin k ⊕ Coeff K a d k) :
    MvPolynomial.aeval u (j.polys b) = j.output u b := by
  rw [polys, j.map_output]
  have h : MvPolynomial.aeval u ∘ (MvPolynomial.X : j.Param → MvPolynomial j.Param K) = u :=
    funext (MvPolynomial.aeval_X u)
  rw [h]

end Chart
end Erdos571.Power.Charts
