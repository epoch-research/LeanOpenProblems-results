import Submission.Basic

/-!
# Finite coordinate bookkeeping for the global lattice construction

All products are formed on their natural (possibly dependent) coordinate types.
Only the boundary map to `Fin` changes the coordinate labels; it preserves the
index, total charge, and ternary condition.
-/

open scoped BigOperators

namespace Erdos1Disproof.Global

/-- Normalized index on an arbitrary finite coordinate type. -/
noncomputable def density {I : Type*} [Fintype I]
    (P : AddSubgroup (I → ℤ)) : ℝ :=
  (P.index : ℝ) / (2 : ℝ) ^ Fintype.card I

@[simp] theorem density_fin {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    density P = latticeDensity P := by
  simp [density, latticeDensity]

theorem density_pos {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ))
    (hP : P.FiniteIndex) : 0 < density P := by
  apply div_pos
  · exact_mod_cast Nat.pos_of_ne_zero hP.index_ne_zero
  · positivity

/-- The pure-charge condition is only an exclusion statement, not a realization claim. -/
def PureCharge {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ)) (g : ℤ) : Prop :=
  ∀ v ∈ P, Ternary v → v ≠ 0 → |∑ i, v i| = g

/-- Uncurry dependent integer vectors, without any dimension arithmetic. -/
def sigmaCoordinates {I : Type*} (J : I → Type*) :
    (∀ i, J i → ℤ) ≃+ ((Σ i, J i) → ℤ) where
  toFun u p := u p.1 p.2
  invFun v i j := v ⟨i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem sigmaCoordinates_apply {I : Type*} (J : I → Type*)
    (u : ∀ i, J i → ℤ) (p : Σ i, J i) :
    sigmaCoordinates J u p = u p.1 p.2 := rfl

/-- The full direct product, expressed on its dependent sum of coordinates. -/
def sigmaProduct {I : Type*} {J : I → Type*}
    (P : ∀ i, AddSubgroup (J i → ℤ)) : AddSubgroup ((Σ i, J i) → ℤ) :=
  (AddSubgroup.pi Set.univ P).map (sigmaCoordinates J).toAddMonoidHom

theorem mem_sigmaProduct {I : Type*} {J : I → Type*}
    (P : ∀ i, AddSubgroup (J i → ℤ)) (v : (Σ i, J i) → ℤ) :
    v ∈ sigmaProduct P ↔ ∀ i, (fun j => v ⟨i, j⟩) ∈ P i := by
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    exact (AddSubgroup.mem_pi Set.univ).mp hu i (Set.mem_univ i)
  · intro hv
    refine ⟨(fun i j => v ⟨i, j⟩), ?_, rfl⟩
    exact (AddSubgroup.mem_pi Set.univ).mpr (fun i _ => hv i)

theorem index_sigmaProduct {I : Type*} [Fintype I] {J : I → Type*}
    (P : ∀ i, AddSubgroup (J i → ℤ)) :
    (sigmaProduct P).index = ∏ i, (P i).index := by
  exact ((AddSubgroup.pi Set.univ P).index_map_equiv (sigmaCoordinates J)).trans
    (index_pi_dependent P)

theorem finiteIndex_sigmaProduct {I : Type*} [Fintype I] {J : I → Type*}
    (P : ∀ i, AddSubgroup (J i → ℤ)) (hP : ∀ i, (P i).FiniteIndex) :
    (sigmaProduct P).FiniteIndex := by
  refine ⟨?_⟩
  rw [index_sigmaProduct]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hP i).index_ne_zero)

theorem density_sigmaProduct {I : Type*} [Fintype I] {J : I → Type*}
    [∀ i, Fintype (J i)] (P : ∀ i, AddSubgroup (J i → ℤ)) :
    density (sigmaProduct P) = ∏ i, density (P i) := by
  simp only [density, index_sigmaProduct, Fintype.card_sigma, Nat.cast_prod]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- Coordinate relabeling to the standard finite coordinate set. -/
noncomputable def finCoordinates (I : Type*) [Fintype I] :
    (I → ℤ) ≃+ (Fin (Fintype.card I) → ℤ) where
  toFun u k := u ((Fintype.equivFin I).symm k)
  invFun v i := v (Fintype.equivFin I i)
  left_inv u := by funext i; simp
  right_inv v := by funext k; simp
  map_add' _ _ := rfl

@[simp] theorem sum_finCoordinates {I : Type*} [Fintype I] (u : I → ℤ) :
    (∑ k, finCoordinates I u k) = ∑ i, u i :=
  (Fintype.equivFin I).symm.sum_comp u

noncomputable def toFin {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ)) :
    AddSubgroup (Fin (Fintype.card I) → ℤ) :=
  P.map (finCoordinates I).toAddMonoidHom

@[simp] theorem index_toFin {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ)) :
    (toFin P).index = P.index :=
  P.index_map_equiv (finCoordinates I)

theorem finiteIndex_toFin {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ))
    (hP : P.FiniteIndex) : (toFin P).FiniteIndex := by
  refine ⟨?_⟩
  simpa using hP.index_ne_zero

@[simp] theorem latticeDensity_toFin {I : Type*} [Fintype I]
    (P : AddSubgroup (I → ℤ)) : latticeDensity (toFin P) = density P := by
  simp [latticeDensity, density]

/-- Any exclusion property expressed in terms of total short charge survives relabeling. -/
theorem short_toFin {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ))
    (C : ℤ → Prop)
    (hP : ∀ v ∈ P, Ternary v → v ≠ 0 → C (∑ i, v i)) :
    ∀ v ∈ toFin P, Ternary v → v ≠ 0 → C (∑ k, v k) := by
  rintro _ ⟨u, hu, rfl⟩ ht hn
  change C (∑ k, finCoordinates I u k)
  rw [sum_finCoordinates]
  apply hP u hu
  · intro i
    simpa [finCoordinates] using ht (Fintype.equivFin I i)
  · intro hz
    apply hn
    simp [hz]

theorem pureCharge_toFin {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ))
    (g : ℤ) (hP : PureCharge P g) : PureCharge (toFin P) g :=
  short_toFin P (fun s => |s| = g) hP

end Erdos1Disproof.Global
