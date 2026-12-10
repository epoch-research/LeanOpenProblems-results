import Submission.AffineDegree

/-!
# Curves from proper intersections in affine three-space

We take the minimal primes of the two equations. Hypersurface purity gives their
intrinsic dimension, while the two successive Bézout bounds control their total degree.
-/

namespace Erdos1083.RadialIdeals

open MvPolynomial

/-- Prime ideals defining affine curves in three-space. -/
abbrev Curve (k : Type*) [Field k] :=
  {p : Ideal (MvPolynomial (Fin 3) k) // p.IsPrime ∧ Affine.dim k p = 1}

variable {k : Type*} [Field k]
local notation "R" => MvPolynomial (Fin 3) k

/-- All equations of the curve vanish at `x`. -/
def onCurve (i : Curve k) (x : Fin 3 → k) : Prop :=
  i.val ≤ RingHom.ker (MvPolynomial.aeval x)

/-- The affine degree of the prime coordinate ideal. -/
noncomputable def curveDegree (i : Curve k) : ℕ := Affine.degree i.val

private theorem dim_of_polynomial_quotient {I : Ideal R} [I.IsPrime] {d : ℕ}
    (e : (R ⧸ I) ≃ₐ[k] MvPolynomial (Fin d) k) : Affine.dim k I = d := by
  simpa using Affine.dim_of_basis k I
    (e.symm.isTranscendenceBasis (IsTranscendenceBasis.mvPolynomial (Fin d) k))

/-- The coordinate variables are a transcendence basis for the ambient three-space. -/
theorem dim_bot : Affine.dim k (⊥ : Ideal R) = 3 :=
  dim_of_polynomial_quotient (AlgEquiv.quotientBot k R)

/-- The bounded-degree monomials of three-space fit into the degree-`n` monomials
in four variables, by adjoining the missing exponent. -/
theorem degree_bot_le_one : Affine.degree (⊥ : Ideal R) ≤ 1 := by
  classical
  apply Nat.sInf_le (s := {e | Affine.Upper (⊥ : Ideal R) e})
  intro n
  rw [dim_bot, one_mul]
  let S : Set (Fin 3 →₀ ℕ) := {m | m.sum (fun _ a => a) ≤ n}
  let pad (m : S) : Sym (Option (Fin 3)) n :=
    ⟨(m.val.optionElim (n - m.val.sum (fun _ a => a))).toMultiset, by
      rw [Finsupp.card_toMultiset, Finsupp.sum_option_index _ _ (by simp) (by simp),
        Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
      exact Nat.sub_add_cancel m.property⟩
  have hi : Function.Injective pad := by
    intro a b hab
    apply Subtype.ext
    simpa [pad] using congrArg (fun y : Sym (Option (Fin 3)) n => y.val.toFinsupp.some) hab
  let : Fintype S := Fintype.ofInjective pad hi
  calc
    _ ≤ Module.finrank k (restrictTotalDegree (Fin 3) k n) := Submodule.finrank_map_le _ _
    _ = Fintype.card S := Module.finrank_eq_card_basis (basisRestrictSupport k S)
    _ ≤ Fintype.card (Sym (Option (Fin 3)) n) := Fintype.card_le_of_injective pad hi
    _ = (n + 3).choose 3 := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one,
        Nat.add_comm 3 n, Nat.choose_symm_add]

private theorem hypersurface_bounds
    (hw : ∀ I : Ideal R, I.IsPrime → ∃ b, Affine.HasDegree I b)
    {f : R} (hf : Irreducible f) :
    Affine.dim k (Ideal.span {f}) = 2 ∧ Affine.degree (Ideal.span {f}) ≤ f.totalDegree := by
  classical
  let I : Ideal R := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  have h0 : f ∉ (⊥ : Ideal R) := hf.ne_zero
  have hm : I ∈ ((⊥ : Ideal R) ⊔ Ideal.span {f}).minimalPrimes := by
    rw [bot_sup_eq]
    change I ∈ I.minimalPrimes
    simp [Ideal.minimalPrimes_eq_subsingleton_self]
  have hd := Affine.dim_section_add_one k ⊥ I h0 hm
  rw [dim_bot] at hd
  have hs := Affine.sum_degree_components ⊥ f h0 {I}
    (by simpa using hm) (hw ⊥ inferInstance)
    (by simpa using hw I inferInstance)
  change Affine.dim k I = 2 ∧ Affine.degree I ≤ f.totalDegree
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ f.totalDegree * Affine.degree (⊥ : Ideal R) := by simpa using hs
    _ ≤ f.totalDegree * 1 := Nat.mul_le_mul_left _ degree_bot_le_one
    _ = _ := Nat.mul_one _

/-- Components of a proper intersection cover every common zero in `P`, with total
curve degree bounded by the product of the two polynomial degrees. -/
theorem proper_cuts (hw : ∀ I : Ideal R, I.IsPrime → ∃ b, Affine.HasDegree I b)
    (P : Finset (Fin 3 → k)) (f g : R) (hf : Irreducible f) (_hg : g ≠ 0) (hfg : ¬ f ∣ g) :
    ∃ J : Finset (Curve k), (∑ i ∈ J, curveDegree i) ≤ f.totalDegree * g.totalDegree ∧
      ∀ x ∈ P, eval x f = 0 → eval x g = 0 → ∃ i ∈ J, onCurve i x := by
  classical
  let I : Ideal R := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  have hgI : g ∉ I := fun h => hfg (Ideal.mem_span_singleton.mp h)
  obtain ⟨hd, he⟩ : Affine.dim k I = 2 ∧ Affine.degree I ≤ f.totalDegree :=
    hypersurface_bounds hw hf
  let T := Affine.components (I ⊔ Ideal.span {g})
  have hm (p : Ideal R) (hp : p ∈ T) : p ∈ (I ⊔ Ideal.span {g}).minimalPrimes :=
    Affine.mem_components.mp hp
  have hT (p : Ideal R) (hp : p ∈ T) : p.IsPrime ∧ Affine.dim k p = 1 := by
    have h := Affine.dim_section_add_one k I p hgI (hm p hp)
    exact ⟨(hm p hp).isPrime, by omega⟩
  refine ⟨T.subtype _, ?_, ?_⟩
  · calc
      _ = ∑ p ∈ T, Affine.degree p := Finset.sum_subtype_of_mem Affine.degree hT
      _ ≤ g.totalDegree * Affine.degree I := Affine.sum_degree_components I g hgI T hm
        (hw I inferInstance) (fun p hp => hw p (hT p hp).1)
      _ ≤ g.totalDegree * f.totalDegree := Nat.mul_le_mul_left _ he
      _ = _ := Nat.mul_comm _ _
  · intro x _ hxf hxg
    let Kx : Ideal R := RingHom.ker (aeval x)
    have : Kx.IsPrime := RingHom.ker_isPrime _
    have hle : I ⊔ Ideal.span {g} ≤ Kx := sup_le
      (Kx.span_singleton_le_iff_mem.mpr hxf) (Kx.span_singleton_le_iff_mem.mpr hxg)
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le hle
    have hpT : p ∈ T := Affine.mem_components.mpr hp
    exact ⟨⟨p, hT p hpT⟩, Finset.mem_subtype.mpr hpT, hpx⟩

/-- The diagonal line has coordinate ring `k[t]`, without a degree witness. -/
instance curveNonempty : Nonempty (Curve k) := by
  let φ : R →ₐ[k] MvPolynomial (Fin 1) k := rename fun _ => 0
  have hs : Function.Surjective φ := rename_surjective _ (fun j => ⟨0, Subsingleton.elim _ j⟩)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  exact ⟨⟨RingHom.ker φ, inferInstance,
    dim_of_polynomial_quotient (Ideal.quotientKerAlgEquivOfSurjective hs)⟩⟩

end Erdos1083.RadialIdeals
