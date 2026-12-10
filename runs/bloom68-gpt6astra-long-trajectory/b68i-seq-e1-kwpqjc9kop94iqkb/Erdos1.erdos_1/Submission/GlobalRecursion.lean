import Submission.GlobalCoordinates

/-!
# Open-budget induction for pure dyadic charge levels

The lift is the full height pullback, not a selected sublattice. Its exact
normalized index is `(2 * blockDensity)^n * oldDensity`. At each finite step
we choose a new block after fixing the old lattice and its remaining strict
budget below `2/3`; no predetermined parameter schedule is needed.
-/

open scoped BigOperators
open Filter

namespace Erdos1Disproof.Global

/-- The ambient product of copies of a parity block. -/
def blockScaffold (I : Type*) {d : ℕ} (B : ParityBlock d) :
    AddSubgroup (I → Fin d → ℤ) :=
  AddSubgroup.pi Set.univ (fun _ : I => B.lattice)

/-- The coordinatewise height homomorphism on the entire block product. -/
def blockHeight {I : Type*} {d : ℕ} (B : ParityBlock d) :
    blockScaffold I B →+ (I → ℤ) where
  toFun u i := B.height ⟨u.val i,
    (AddSubgroup.mem_pi Set.univ).mp u.property i (Set.mem_univ i)⟩
  map_zero' := by
    funext i
    exact B.height.map_zero
  map_add' u v := by
    funext i
    exact B.height.map_add
      ⟨u.val i, (AddSubgroup.mem_pi Set.univ).mp u.property i (Set.mem_univ i)⟩
      ⟨v.val i, (AddSubgroup.mem_pi Set.univ).mp v.property i (Set.mem_univ i)⟩

theorem blockHeight_surjective {I : Type*} {d : ℕ} (B : ParityBlock d) :
    Function.Surjective (blockHeight (I := I) B) := by
  intro v
  choose u hu using fun i => B.height_surjective (v i)
  refine ⟨⟨(fun i => (u i : Fin d → ℤ)), ?_⟩, ?_⟩
  · exact (AddSubgroup.mem_pi Set.univ).mpr (fun i _ => (u i).property)
  · funext i
    exact hu i

/-- The full height pullback, flattened only from curried to sigma coordinates. -/
def heightPullback {I : Type*} {d : ℕ} (L : AddSubgroup (I → ℤ))
    (B : ParityBlock d) : AddSubgroup ((Σ _ : I, Fin d) → ℤ) :=
  ((L.comap (blockHeight B)).map (blockScaffold I B).subtype).map
    (sigmaCoordinates (fun _ : I => Fin d)).toAddMonoidHom

theorem index_heightPullback {I : Type*} [Fintype I] {d : ℕ}
    (L : AddSubgroup (I → ℤ)) (B : ParityBlock d) :
    (heightPullback L B).index = L.index * B.lattice.index ^ Fintype.card I := by
  calc
    _ = ((L.comap (blockHeight B)).map (blockScaffold I B).subtype).index :=
      AddSubgroup.index_map_equiv _ (sigmaCoordinates (fun _ : I => Fin d))
    _ = _ := index_product_scaffold B.lattice (blockHeight B)
      (blockHeight_surjective B) L

theorem finiteIndex_heightPullback {I : Type*} [Fintype I] {d : ℕ}
    (L : AddSubgroup (I → ℤ)) (hL : L.FiniteIndex) (B : ParityBlock d) :
    (heightPullback L B).FiniteIndex := by
  refine ⟨?_⟩
  rw [index_heightPullback]
  exact mul_ne_zero hL.index_ne_zero (pow_ne_zero _ B.finiteIndex.index_ne_zero)

theorem density_heightPullback {I : Type*} [Fintype I] {d : ℕ}
    (L : AddSubgroup (I → ℤ)) (B : ParityBlock d) :
    density (heightPullback L B) =
      (2 * latticeDensity B.lattice) ^ Fintype.card I * density L := by
  simp only [density, latticeDensity, index_heightPullback, Fintype.card_sigma,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  rw [mul_pow, div_pow, ← pow_mul, Nat.mul_comm d (Fintype.card I)]
  field_simp
  simp only [Nat.cast_id]

/-- Faithfulness of short block heights proves nonzero logical height; no short
vector realizing either pure charge is assumed. -/
theorem pureCharge_heightPullback {I : Type*} [Fintype I] {d : ℕ}
    (L : AddSubgroup (I → ℤ)) (B : ParityBlock d) (g : ℤ)
    (hL : PureCharge L g) : PureCharge (heightPullback L B) (2 * g) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ht hn
  let u : I → B.lattice := fun i => ⟨z.val i,
    (AddSubgroup.mem_pi Set.univ).mp z.property i (Set.mem_univ i)⟩
  have hu : ∀ i, Ternary (u i : Fin d → ℤ) := fun i j => ht ⟨i, j⟩
  have hmem : (fun i => B.height (u i)) ∈ L := hz
  have hne : (fun i => (u i : Fin d → ℤ)) ≠ 0 := by
    intro hzero
    apply hn
    funext p
    exact congrFun (congrFun hzero p.1) p.2
  have hp := pure_charge_pullback B.lattice B.height B.short_height B.charge_eq
    L g hL u hu hmem hne
  change |∑ p : Σ _ : I, Fin d, z.val p.1 p.2| = 2 * g
  simpa only [Fintype.sum_sigma] using hp

/-- A block can be chosen inside any fixed open density budget. -/
theorem exists_block_preserving_budget
    (blocks : ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧
      ∃ B : ParityBlock d, 2 * latticeDensity B.lattice < 1 + δ)
    (n : ℕ) {D : ℝ} (hD0 : 0 ≤ D) (hD : D < 2 / 3) :
    ∃ d : ℕ, 0 < d ∧ ∃ B : ParityBlock d,
      (2 * latticeDensity B.lattice) ^ n * D < 2 / 3 := by
  have ha : Tendsto (fun r : ℕ => 1 + 1 / ((r : ℝ) + 1)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
      (nhds 1)).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, _, hr⟩ := exists_preserving_budget ha n hD 0
  have hδ : 0 < 1 / ((r : ℝ) + 1) := by positivity
  obtain ⟨d, hd, B, hB⟩ := blocks _ hδ
  refine ⟨d, hd, B, lt_of_le_of_lt ?_ hr⟩
  apply mul_le_mul_of_nonneg_right _ hD0
  have hB0 : 0 ≤ 2 * latticeDensity B.lattice := by
    have hpos := density_pos B.lattice B.finiteIndex
    rw [density_fin] at hpos
    positivity
  exact pow_le_pow_left₀ hB0 hB.le n

/-- Every finite dyadic charge level is available with a strict budget below
`2/3`. The base is the free one-dimensional lattice, with density `1/2`. -/
theorem exists_pure_level
    (blocks : ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧
      ∃ B : ParityBlock d, 2 * latticeDensity B.lattice < 1 + δ)
    (j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ L : AddSubgroup (Fin n → ℤ),
      L.FiniteIndex ∧ PureCharge L ((2 : ℤ) ^ j) ∧ latticeDensity L < 2 / 3 := by
  induction j with
  | zero =>
      refine ⟨1, by omega, ⊤, inferInstance, ?_, ?_⟩
      · intro v _ ht hn
        have hv0 : v 0 ≠ 0 := by
          intro hz
          apply hn
          funext i
          have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
          simpa only [hi, Pi.zero_apply] using hz
        have habs : |v 0| = 1 := by
          have := ht 0
          have := abs_nonneg (v 0)
          have := abs_ne_zero.mpr hv0
          omega
        simpa only [Fin.sum_univ_one, pow_zero] using habs
      · norm_num [latticeDensity, AddSubgroup.index_top]
  | succ j ih =>
      obtain ⟨n, hn, L, hL, hpure, hD⟩ := ih
      have hDpos : 0 < latticeDensity L := by
        simpa using density_pos L hL
      obtain ⟨d, hd, B, hbudget⟩ :=
        exists_block_preserving_budget blocks n hDpos.le hD
      let P := heightPullback L B
      refine ⟨Fintype.card (Σ _ : Fin n, Fin d), ?_, toFin P,
        finiteIndex_toFin P (finiteIndex_heightPullback L hL B), ?_, ?_⟩
      · exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn⟩, ⟨0, hd⟩⟩⟩
      · apply pureCharge_toFin
        have hp := pureCharge_heightPullback L B ((2 : ℤ) ^ j) hpure
        simpa only [pow_succ, mul_comm] using hp
      · rw [latticeDensity_toFin, density_heightPullback, density_fin, Fintype.card_fin]
        exact hbudget

end Erdos1Disproof.Global
