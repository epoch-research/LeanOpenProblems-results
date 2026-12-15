import Submission.Cu.Shapes

/-! Testing a differential relation by derivations preserving an independent closed field. -/

noncomputable section
namespace Erdos104.Cu.Motion

variable {K : Type} [Field K] [CharZero K] {k Z V : Subfield K}

/-- A derivation vanishing on `V` factors through the universal differential over `V`. -/
private theorem factor {D : Dr K} (hD : kill V D) :
    ∃ f : KaehlerDifferential V K →ₗ[K] K, ∀ x, f (KaehlerDifferential.D V K x) = D x := by
  let E : Derivation V K K := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro r y
        change D ((r : K) * y) = (r : K) • D y
        rw [D.leibniz, hD r r.2, smul_zero, add_zero] } D.leibniz
  exact ⟨E.liftKaehlerDifferential, E.liftKaehlerDifferential_comp_D⟩

private theorem in_closed [IsAlgClosed Z] {x : K}
    (h : ∀ D : Dr K, kill Z D → D x = 0) : x ∈ Z := by
  have hm := mem_algebraicClosure_iff.mpr ((alg_iff_der Z x).mpr h)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure Z K),
    IntermediateField.mem_bot] at hm
  obtain ⟨a, rfl⟩ := hm
  exact a.2

/-- It suffices to check preservation of `Z` on a set of elements whose differentials
span `dZ`. The bracket with a derivation over `Z` may move `V`, so we splice first. -/
private theorem respects_of_span [IsAlgClosed Z] (sep : Separate k Z V)
    {S : Set (KaehlerDifferential V K)}
    (hs : KaehlerDifferential.D V K '' (Z : Set K) ⊆ Submodule.span K S)
    (hsub : S ⊆ KaehlerDifferential.D V K '' (Z : Set K))
    {G : Dr K} (hg : kill V G) (hS : ∀ z ∈ Z, KaehlerDifferential.D V K z ∈ S → G z ∈ Z) :
    respects Z G := by
  intro z hz
  apply in_closed
  intro E he
  have hk : kill k ⁅E,G⁆ := by
    intro x hx
    rw [Derivation.commutator_apply, hg x (sep.2.1 hx), he x (sep.1 hx),
      map_zero, map_zero, sub_zero]
  obtain ⟨F, hF, hv⟩ := sep.2.2 ⁅E,G⁆ 0 hk (fun _ _ ↦ rfl)
  obtain ⟨f, hf⟩ := factor (D := F) (V := V) (fun x hx ↦ hv x hx)
  have hker : Submodule.span K S ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro v h
    obtain ⟨y, hy, rfl⟩ := hsub h
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf, hF y hy, Derivation.commutator_apply,
      he _ (hS y hy h), he y hy, map_zero, sub_zero]
  have e := LinearMap.mem_ker.mp (hker (hs ⟨z, hz, rfl⟩))
  rwa [hf, hF z hz, Derivation.commutator_apply, he z hz, map_zero, sub_zero] at e

/-- Choose a basis of `Ω(K/V)` containing a spanning subset of `dZ`. Its coordinate
functionals give derivations preserving `Z`, and detect every differential relation. -/
theorem span_test [IsAlgClosed Z] (sep : Separate k Z V) {x y r s : K}
    (h : ∀ G : Dr K, kill V G → respects Z G → r * G x + s * G y = 0)
    (D : Dr K) (hd : kill V D) : r * D x + s * D y = 0 := by
  classical
  let d := KaehlerDifferential.D V K
  obtain ⟨S, hsub, hsp, hi⟩ := exists_linearIndependent K (d '' (Z : Set K))
  have hs : d '' (Z : Set K) ⊆ Submodule.span K S := by
    rw [hsp]
    exact Submodule.subset_span
  have ind : LinearIndepOn K id S := hi
  let b := Module.Basis.extend ind
  have e : r • d x + s • d y = 0 := by
    apply b.ext_elem
    intro i
    let G := ((b.coord i).compDer d).restrictScalars ℚ
    have hg : kill V G := fun z hz ↦ ((b.coord i).compDer d).map_algebraMap ⟨z,hz⟩
    have hZ : respects Z G := by
      apply respects_of_span sep hs hsub hg
      intro z _ hz
      let j : ind.extend (Set.subset_univ S) := ⟨d z, ind.subset_extend _ hz⟩
      have hj : b j = d z := Module.Basis.extend_apply_self ind j
      change b.coord i (d z) ∈ Z
      rw [Module.Basis.coord_apply, ← hj, b.repr_self, Finsupp.single_apply]
      split <;> simp
    change b.coord i (r • d x + s • d y) = b.coord i 0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_zero]
    exact h G hg hZ
  obtain ⟨f, hf⟩ := factor hd
  simpa only [d, map_add, map_smul, hf, smul_eq_mul, map_zero] using congrArg f e

end Erdos104.Cu.Motion
