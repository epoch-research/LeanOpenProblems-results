import Submission.LocalGauge26

/-! Integral presentation of a valued projective configuration in a frame chosen
by the user; the selected residue hyperplane becomes a coordinate hyperplane, with
no change to ranks of finite lists in the genuine projective configuration. -/
namespace Erdos101.IntegralWeb26
open Matrix Function Finset Module
open Erdos101.LocalGauge26
variable {K Γ I α : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [Fintype I] [Nonempty I] [DecidableEq I]

private lemma rowDet {R : Type*} [CommRing R] (c : I → R) (j : I) :
    ((1 : Matrix I I R).updateRow j c).det = c j := by
  have hc : (∑ i, c i • ((1 : Matrix I I R) i)) = c := by ext k; simp [Finset.sum_apply,Matrix.one_apply]
  rw [← hc, det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one, hc]

private lemma comp_mulv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix I I R) (x : I → R) : φ ∘ (A *ᵥ x) = φ.mapMatrix A *ᵥ (φ ∘ x) :=
  funext (φ.map_mulVec A x)

private lemma piv_ne (x : I → K) (hx : x ≠ 0) : x (pivot v x) ≠ 0 := by
  intro he; have := ht_pos v hx; rw [← pivot_val,he,v.map_zero] at this; exact this.false

/-- Change both the (integral) residue-field chart and the homogeneous representatives.
The rows of `q` are projectively equivalent over K to the original K-data, through a
single invertible K-matrix followed by independent unit scalings. -/
theorem prepare (p : α → I → K) (hn : ∀ a, p a ≠ 0) (T : Matrix I I K) (hT : IsUnit T)
    (u : I → IsLocalRing.ResidueField v.integer) (hu : u ≠ 0) :
    ∃ (q : α → I → v.integer) (j : I),
      (∀ a, (IsLocalRing.residue v.integer ∘ q a) ≠ 0) ∧
      (∀ a, IsLocalRing.residue v.integer (q a j) = 0 ↔ u ⬝ᵥ reduced v (T *ᵥ p a) = 0) ∧
      ∃ (M : Matrix I I K), IsUnit M ∧ ∃ s : α → Kˣ, ∀ a,
        v.integer.subtype ∘ q a = (s a : K) • (M *ᵥ p a) := by
  classical
  let res := IsLocalRing.residue v.integer
  let inc := v.integer.subtype
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  choose c hc using fun i => IsLocalRing.residue_surjective (u i)
  have hunit : IsUnit (c j) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ((hc j).trans_ne hj)
  let U := (1 : Matrix I I v.integer).updateRow j c
  have hU : IsUnit U := U.isUnit_iff_isUnit_det.mpr (by simpa only [U,rowDet] using hunit)
  have hresU : IsUnit (res.mapMatrix U) := hU.map res.mapMatrix
  have hincU : IsUnit (inc.mapMatrix U) := hU.map inc.mapMatrix
  let x a := T *ᵥ p a
  have hnx (a : α) : x a ≠ 0 := fun he => hn a (mulVec_injective_of_isUnit hT (by simpa [x] using he))
  let q a := U *ᵥ primitive v (x a)
  have eqr (a : α) : res ∘ q a = res.mapMatrix U *ᵥ reduced v (x a) := comp_mulv res _ _
  refine ⟨q,j,?_,?_,inc.mapMatrix U * T,hincU.mul hT,
    (fun a => Units.mk0 ((x a (pivot v (x a)))⁻¹) (inv_ne_zero (piv_ne _ _ (hnx a)))), ?_⟩
  · intro a he; change res ∘ q a = 0 at he; rw [eqr] at he
    exact reduced_ne v (hnx a) (mulVec_injective_of_isUnit hresU (by simpa using he))
  · intro a
    have h := congrFun (eqr a) j
    change res (q a j) = (fun i => res (U j i)) ⬝ᵥ reduced v (x a) at h
    change _ = 0 ↔ u ⬝ᵥ reduced v (x a) = 0
    rw [h, show (fun i => res (U j i)) = u by ext i; simpa [U,res] using hc i]
  · intro a
    have hp : inc ∘ primitive v (x a) = (x a (pivot v (x a)))⁻¹ • x a := by ext i; exact div_eq_inv_mul _ _
    change inc ∘ (U *ᵥ primitive v (x a)) = _
    rw [comp_mulv, hp,Matrix.mulVec_smul,Matrix.mulVec_mulVec]; rfl

/-- Some full row-width square minor is nonzero precisely when the given
ordered list of rows is linearly independent, no matter the ambient dimension. -/
theorem minor_iff {J : Type*} [Fintype J] [DecidableEq J] (x : J → I → K) :
    (∃ c : J → I, (Matrix.of (fun i j => x i (c j))).det ≠ 0) ↔ LinearIndependent K x := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    exact LinearIndependent.of_comp (LinearMap.funLeft K K c) (linearIndependent_rows_of_det_ne_zero hc)
  · intro hi
    let A : Matrix J I K := Matrix.of x
    have hr : A.rank = Fintype.card J := (show LinearIndependent K A.row from hi).rank_matrix
    have hs : ⊤ ≤ Submodule.span K (Set.range A.col) := ge_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [← Matrix.rank_eq_finrank_span_cols,hr,Module.finrank_fintype_fun_eq_card]))
    let b₀ := Basis.ofSpan hs
    letI := FiniteDimensional.fintypeBasisIndex b₀
    let e := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans
      (Module.finrank_fintype_fun_eq_card K))
    let b := b₀.reindex e
    have hb (i : J) : b i ∈ Set.range A.col :=
      Basis.ofSpan_subset hs ⟨e.symm i,(b₀.reindex_apply e i).symm⟩
    choose c hc using hb
    refine ⟨c,?_⟩
    let G : Matrix J J K := Matrix.of (fun i j => x i (c j))
    have hcol : G.col = b := funext hc
    exact isUnit_iff_ne_zero.mp (G.isUnit_iff_isUnit_det.mp (linearIndependent_cols_iff_isUnit.mp (hcol ▸ b.linearIndependent)))

/-- The integral array and its ordinary determinant profile for all selections of labels.
Suitable input to lifting statements requiring ordinary ring-hom reduction data. -/
theorem prepare_minors (p : α → I → K) (hn : ∀ a, p a ≠ 0) (T : Matrix I I K) (hT : IsUnit T)
    (u : I → IsLocalRing.ResidueField v.integer) (hu : u ≠ 0) :
    ∃ (q : α → I → v.integer) (j : I),
      (∀ a, (IsLocalRing.residue v.integer ∘ q a) ≠ 0) ∧
      (∀ a, IsLocalRing.residue v.integer (q a j) = 0 ↔ u ⬝ᵥ reduced v (T *ᵥ p a) = 0) ∧
      ∀ (r : ℕ) (a : Fin r → α),
        (∃ c : Fin r → I, (Matrix.of (fun i j => q (a i) (c j))).det ≠ 0) ↔ LinearIndependent K (p ∘ a) := by
  classical
  obtain ⟨q,j,hq,hj,M,hM,s,hs⟩ := prepare v p hn T hT u hu
  refine ⟨q,j,hq,hj,?_⟩
  intro r a
  let x i := v.integer.subtype ∘ q (a i)
  have hdet (c : Fin r → I) : (Matrix.of (fun i j => x i (c j))).det =
      v.integer.subtype (Matrix.of (fun i j => q (a i) (c j))).det :=
    (v.integer.subtype.map_det _).symm
  have he : LinearIndependent K x ↔ LinearIndependent K (p ∘ a) := by
    let y := M.mulVecLin ∘ (p ∘ a)
    have hxy : x = (s ∘ a) • y := funext (fun i => hs (a i))
    rw [hxy,LinearIndependent.units_smul_iff]
    exact M.mulVecLin.linearIndependent_iff (LinearMap.ker_eq_bot.mpr (mulVec_injective_of_isUnit hM))
  rw [← he, ← minor_iff x]
  exact exists_congr (fun c => by simp [hdet])

end Erdos101.IntegralWeb26
#print axioms Erdos101.IntegralWeb26.prepare
#print axioms Erdos101.IntegralWeb26.prepare_minors
