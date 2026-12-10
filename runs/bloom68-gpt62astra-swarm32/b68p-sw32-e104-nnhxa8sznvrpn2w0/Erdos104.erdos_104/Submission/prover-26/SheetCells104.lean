import Submission.SignTernary104
import Submission.RadicalSign104

/-! # Simultaneous coarse sign cells on a two-radical carrier -/
noncomputable section
open Set MvPolynomial RadicalSub104 Erdos104.SignCount Erdos104.RadicalSign SignType
namespace Erdos104.SheetCells

variable {ι κ : Type*}

/-- Simultaneous tests for the input, the domain, and the output. -/
def tests (A : ι → Poly) (B : κ → Poly) (R S den : Poly) (F : Fin 2 → Four) :
    Fin 3 ⊕ (ι ⊕ κ × (Fin 3 × Fin 3)) → Poly :=
  Sum.elim ![R, S, den] (Sum.elim A (fun (l,ij) => pullTests R S den F (B l) ij))

/-- Total degree overhead for the whole sign test family, not maximal degree times number of tests. -/
theorem totalDegree_tests [Fintype ι] [Fintype κ] (A : ι → Poly) (B : κ → Poly) {R S den : Poly}
    {F : Fin 2 → Four} {L : ℕ} (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hd : den.totalDegree ≤ L)
    (hF : ∀ j i, (F j i).totalDegree ≤ L) :
    (∑ i, (tests A B R S den F i).totalDegree) ≤ 3*L + (∑ i, (A i).totalDegree) + (153*L)*∑ j, (B j).totalDegree := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [tests, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_three, ← add_assoc]
  refine Nat.add_le_add (Nat.add_le_add_right (by dsimp; omega) _) ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ _e : Fin 3 × Fin 3, 17*L*(B j).totalDegree := Finset.sum_le_sum fun e _ => degree_pullTests (B j) hR hS hd hF e
    _ = _ := by simp; ring

/-- The full ternary sign component of a point. This is also a canonical label. -/
def cell {I : Type*} (H : I → Poly) (x : Point) : Set Point := connectedComponentIn (signCell H x) x

theorem mem_cell {I : Type*} (H : I → Poly) (x : Point) : x ∈ cell H x := mem_connectedComponentIn (fun _ => rfl)

theorem cell_eq_of_mem {I : Type*} {H : I → Poly} {x y : Point} (hy : y ∈ cell H x) : cell H y = cell H x := by
  have he := connectedComponentIn_subset _ _ hy
  change y ∈ signCell H x at he
  have hsame : signCell H y = signCell H x := by
    ext z
    exact ⟨fun h i => (h i).trans (he i), fun h i => (h i).trans (he i).symm⟩
  unfold cell
  rw [hsame, connectedComponentIn_eq hy]

theorem preconnected_cell {I : Type*} (H : I → Poly) (x : Point) : IsPreconnected (cell H x) :=
  isPreconnected_connectedComponentIn

theorem test_region (A : ι → Poly) (B : κ → Poly) {R S den : Poly} (F : Fin 2 → Four) {x : Point}
    (hx : x ∈ domain R S den) : signCell (tests A B R S den F) x ⊆ domain R S den := by
  intro y hy
  have hsgn (P : Poly) {a : ℝ} (ha : sign (eval y P) = sign a) (ha' : 0 ≤ a) : 0 ≤ eval y P :=
    sign_nonneg_iff.mp (ha ▸ sign_nonneg_iff.mpr ha')
  exact ⟨hsgn _ (hy (.inl 0)) hx.1, hsgn _ (hy (.inl 1)) hx.2.1,
    sign_eq_one_iff.mp ((hy (.inl 2)).trans (sign_pos hx.2.2))⟩

/-- On a simultaneous component, both projections land in constant genuine coarse cells. -/
theorem cell_maps (A : ι → Poly) (B : κ → Poly) {R S den : Poly} (F : Fin 2 → Four) (b c : Bool) {x : Point}
    (hx : x ∈ domain R S den) :
    cell (tests A B R S den F) x ⊆ cell A x ∧
      MapsTo (sheet R S den F b c) (cell (tests A B R S den F) x) (cell B (sheet R S den F b c x)) := by
  let T := tests A B R S den F
  have hdsub := test_region A B F hx
  refine ⟨connectedComponentIn_mono _ (fun y hy i => hy (.inr (.inl i))), ?_⟩
  intro y hy
  let φ := sheet R S den F b c
  have hcts : ContinuousOn φ (cell T x) := (continuousOn_sheet R S den F b c).mono ((connectedComponentIn_subset (signCell T x) x).trans hdsub)
  have hpre := (preconnected_cell T x).image φ hcts
  apply hpre.subset_connectedComponentIn (mem_image_of_mem φ (mem_cell T x)) ?_ (mem_image_of_mem φ hy)
  rintro _ ⟨z,hz,rfl⟩ i
  have hsz := connectedComponentIn_subset _ _ hz
  have hdz := hdsub hsz
  refine pull_same_sign R S den F (B i) (root_sq b hdz.1) (root_sq c hdz.2.1)
    (root_sq b hx.1) (root_sq c hx.2.1) hdz.2.2 hx.2.2 ?_ ?_ ?_
  · exact root_same_sign b hdz.1 hx.1 (hsz (.inl 0))
  · exact root_same_sign c hdz.2.1 hx.2.1 (hsz (.inl 1))
  · exact fun ij => hsz (.inr (.inr (i,ij)))

/-- Count of all simultaneous coarse cell labels actually sampled on one sheet. -/
theorem coarse_visits [Fintype ι] [Fintype κ] {M Lbl : Type*} [DecidableEq Lbl]
    (A : ι → Poly) (B : κ → Poly) {R S den : Poly} {F : Fin 2 → Four} (b c : Bool)
    (s : Finset M) (x : M → Point) (lab : M → Lbl) {L : ℕ} (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L)
    (hd : den.totalDegree ≤ L) (hF : ∀ j i, (F j i).totalDegree ≤ L) (hx : ∀ i ∈ s, x i ∈ domain R S den)
    (hconst : ∀ i ∈ s, ∀ j ∈ s, x j ∈ cell A (x i) →
       sheet R S den F b c (x j) ∈ cell B (sheet R S den F b c (x i)) → lab i = lab j) :
    (s.image lab).card ≤ (4+4*(3*L+(∑ i, (A i).totalDegree)+(153*L)*∑ j, (B j).totalDegree))^2 := by
  refine (sign_labels_bound (tests A B R S den F) s x lab ?_).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (totalDegree_tests A B hR hS hd hF)) 4) 2)
  intro i hi j hj h
  have hh := cell_maps A B F b c (hx i hi)
  exact hconst i hi j hj (hh.1 h) (hh.2 h)

end Erdos104.SheetCells
