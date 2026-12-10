import Submission.E571.Interfaces

/-! # A finite family of projections and polynomial recovery of a Vandermonde block

The same family of linear forms over the ground field separates any prescribed `r`
points, including points over *extensions* of the ground field. Once the form is chosen,
Cramer's rule recovers a whole coefficient block using a single extra scalar (the
inverse determinant). All operations in the recovery map are polynomial in its arguments.
-/

namespace E571.Lower
open Finset Function Matrix
noncomputable section

variable {k D A B C : Type} {r : ℕ}

/-- Evaluate the entries of an input as the coefficients of a univariate polynomial. -/
def form [CommRing k] [Fintype D] [CommRing B] [Algebra k B] (j : k) (x : D → B) : B :=
  ∑ i : Fin (Fintype.card D), x ((Fintype.equivFin D).symm i) * (algebraMap k B j) ^ i.val

@[simp] theorem map_form [CommRing k] [Fintype D] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] (f : B →ₐ[k] C) (j : k) (x : D → B) :
    f (form j x) = form j (fun d => f (x d)) := by simp [form]

/-- A fixed list of forms works throughout all extensions. A union bound on roots suffices. -/
theorem exists_separating_form [Field k] [Fintype k] [Fintype D] [Field B] [Algebra k B]
    (hk : r * r * Fintype.card D < Fintype.card k) (x : Fin r → D → B) (hx : Injective x) :
    ∃ j : k, Injective fun e => form j (x e) := by
  classical
  let vec (e : Fin r) (i : Fin (Fintype.card D)) := x e ((Fintype.equivFin D).symm i)
  let pol (e : Fin r) := Polynomial.ofFn (Fintype.card D) (vec e)
  have heval (j : k) (e : Fin r) : (pol e).eval (algebraMap k B j) = form j (x e) := by
    simp [pol, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, form, vec]
  have hpol : Injective pol := by
    intro i j hij
    have hv := Polynomial.injective_ofFn (Fintype.card D) hij
    exact hx (funext fun d => by simpa [vec] using congrFun hv (Fintype.equivFin D d))
  let bad (e : Fin r × Fin r) := ((pol e.1 - pol e.2).roots).toFinset
  have hbad (e : Fin r × Fin r) : (bad e).card ≤ Fintype.card D := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    by_cases hD : Fintype.card D = 0
    · have hz {n : ℕ} (v : Fin n → B) (hn : n = 0) : Polynomial.ofFn n v = 0 := by
        subst n; simp
      simp [pol, hz _ hD]
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hD) _).le
        (Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hD) _).le)
  by_contra! h
  have hs : univ.image (algebraMap k B) ⊆ univ.biUnion bad := by
    rintro v hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hv
    have hn := h j
    simp only [Injective, not_forall] at hn
    obtain ⟨a, b, he, hnab⟩ := hn
    apply mem_biUnion.mpr ⟨(a,b), mem_univ _, ?_⟩
    simp [bad, Polynomial.mem_roots (sub_ne_zero.mpr (hpol.ne hnab)), Polynomial.IsRoot,
      heval, he]
  have hle := calc
    Fintype.card k = (univ.image (algebraMap k B)).card := by
      rw [card_image_of_injective _ (algebraMap k B).injective, card_univ]
    _ ≤ (univ.biUnion bad).card := card_le_card hs
    _ ≤ ∑ e, (bad e).card := card_biUnion_le
    _ ≤ ∑ _e : Fin r × Fin r, Fintype.card D := sum_le_sum fun e _ => hbad e
    _ = r * r * Fintype.card D := by simp [Fintype.card_prod]
  omega

abbrev Coeff (k A : Type) (r : ℕ) := k × A × Fin r

def block [CommRing B] (c : Fin r → B) (s : B) : B := ∑ i, s ^ i.val * c i

/-- The output function with one independent coefficient vector for each component and form. -/
def output [CommRing k] [Fintype k] [Fintype D] [CommRing B] [Algebra k B]
    (θ : Coeff k A r → B) (x : D → B) (a : A) : B :=
  ∑ j : k, block (fun i => θ (j,a,i)) (form j x)

/-- Polynomial numerator in Cramer's rule, multiplied by a supplied reciprocal. -/
def recover [CommRing B] (s v : Fin r → B) (inv : B) (i : Fin r) : B :=
  inv * ((vandermonde s).adjugate *ᵥ v) i

@[simp] theorem map_recover [CommRing B] [CommRing C] (f : B →+* C) (s v : Fin r → B)
    (inv : B) (i : Fin r) : f (recover s v inv i) =
      recover (fun e => f (s e)) (fun e => f (v e)) (f inv) i := by
  have hm : f.mapMatrix (vandermonde s) = vandermonde (fun e => f (s e)) := by ext; simp
  simp only [recover, map_mul, RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, hm, Function.comp_def]

theorem recover_block [Field B] (s c : Fin r → B) (hs : Injective s) (i : Fin r) :
    recover s (fun e => block c (s e)) (vandermonde s).det⁻¹ i = c i := by
  have hd := det_vandermonde_ne_zero_iff.mpr hs
  change _ * ((vandermonde s).adjugate *ᵥ ((vandermonde s) *ᵥ c)) i = _
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ hd]

end
end E571.Lower
