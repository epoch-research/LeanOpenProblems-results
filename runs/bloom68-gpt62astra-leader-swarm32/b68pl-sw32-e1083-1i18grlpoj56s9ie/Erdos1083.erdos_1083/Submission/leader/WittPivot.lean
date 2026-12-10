import Submission.DifferentialRank

/-!
# Maximal-null affine subvarieties in a split quadratic space

The argument is over function fields. In Witt coordinates `(x_i,y_i)`, choose
any independent subset of the `dx_i` spanning all the `dx`. Taking `dy_i` for
the complementary indices then spans the entire cotangent space, by total
nullity of the tangent. In the maximal dimension this gives a basis of
differentials, in coordinates chosen over the base field. The affine-rigidity
lemma for a skew Jacobian can now be applied with no generic change of frame.
-/

namespace Erdos1083.WittPivot

open Module Submodule Set

section Linear

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- Select one covector from every hyperbolic pair without losing the span. -/
theorem exists_pick (a b : ι → V) (hgen : span K (range a ∪ range b) = ⊤)
    (hnull : ∀ l : V →ₗ[K] K, ∑ i, (l (a i) • b i + l (b i) • a i) = 0) :
    ∃ s : Finset ι, span K (range (s.piecewise a b)) = ⊤ := by
  classical
  obtain ⟨S, _, _, hs, hli⟩ := exists_linearIndepOn_extension (v := a) (linearIndepOn_empty K _) (empty_subset (univ : Set ι))
  let s := S.toFinset
  have hIs : LinearIndepOn K a (↑s : Set ι) := by simpa only [s, Set.coe_toFinset] using hli
  have has : range a ⊆ span K (a '' (↑s : Set ι)) := by simpa only [Set.image_univ, s, Set.coe_toFinset] using hs
  let W := span K (range (s.piecewise a b))
  refine ⟨s, (Submodule.dualAnnihilator_eq_bot_iff (W := W)).mp (eq_bot_iff.mpr ?_)⟩
  intro l hl
  have hl0 : ∀ v ∈ W, l v = 0 := (Submodule.mem_dualAnnihilator l).mp hl
  have hla : ∀ i, l (a i) = 0 := by
    have hw : span K (a '' (↑s : Set ι)) ≤ W := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact subset_span ⟨i, Finset.piecewise_eq_of_mem _ _ _ hi⟩
    exact fun i => hl0 _ (hw (has (mem_range_self i)))
  have hlb0 : ∀ i ∉ s, l (b i) = 0 := by
    intro i hi
    exact hl0 _ (subset_span ⟨i, Finset.piecewise_eq_of_notMem _ _ _ hi⟩)
  have hsum : ∑ i ∈ s, l (b i) • a i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (f := fun i => l (b i) • a i) (fun i _ hi => by rw [hlb0 i hi, zero_smul])]
    simpa only [hla, zero_smul, zero_add] using hnull l
  have hlb : ∀ i, l (b i) = 0 := by
    intro i
    by_cases hi : i ∈ s
    · exact linearIndepOn_finset_iff.mp hIs _ hsum i hi
    · exact hlb0 i hi
  have hh : span K (range a ∪ range b) ≤ LinearMap.ker l := by
    rw [span_le, Set.union_subset_iff]
    exact ⟨fun _ ⟨i, hi⟩ => hi ▸ hla i, fun _ ⟨i, hi⟩ => hi ▸ hlb i⟩
  rw [hgen, top_le_iff, LinearMap.ker_eq_top] at hh
  exact (Submodule.mem_bot K).mpr hh

end Linear

open Erdos1083.CoordinateDerivations Erdos1083.DifferentialRank

section Field

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]

/-- Cotangent generation if the coordinates generate the function field up to
algebraic extension. No finite generation is required. -/
theorem span_D_generators (S : Set F) [Algebra.IsAlgebraic (Algebra.adjoin k S) F] :
    span F (KaehlerDifferential.D k F '' S) = ⊤ := by
  obtain ⟨s, hs, h⟩ := exists_isTranscendenceBasis_subset (R := k) S
  apply top_unique
  rw [← (basis h).span_eq]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hs i.property, (basis_apply h i).symm⟩

/-- All scalar-valued tangent vectors at the generic point satisfy the polar
null relation in the `x,y` coordinates. -/
def NullTangent [Fintype ι] (x y : ι → F) : Prop :=
  ∀ D E : Derivation k F F, ∑ i, (D (x i) * E (y i) + D (y i) * E (x i)) = 0

variable [Fintype ι] [DecidableEq ι]

omit [CharZero k] in
theorem NullTangent.pick {x y : ι → F} (hn : NullTangent (k := k) x y) (s : Finset ι) :
    NullTangent (k := k) (s.piecewise x y) (s.piecewise y x) := by
  intro D E
  rw [← hn D E]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, add_comm]

/-- A maximal-dimensional null tangent generically is the tangent of an affine
null `k`-plane. More concretely, constant-field Witt coordinates selected by
`S` express its generic point as an affine skew graph over `k`.

`z` is any transcendence basis of the specified size and describes the
intrinsic dimension; `x,y` need only generate the field up to algebraicity. -/
theorem affine_maximal_null [IsAlgClosed k] {z x y : ι → F} (hz : IsTranscendenceBasis k z)
    [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) F]
    (hn : NullTangent (k := k) x y) :
    ∃ (s : Finset ι) (U : Matrix ι ι k) (b : ι → k), IsTranscendenceBasis k (s.piecewise x y) ∧
      (∀ i j, U i j + U j i = 0) ∧ ∀ j, (s.piecewise y x) j = algebraMap k F (b j) +
          ∑ i, (s.piecewise x y) i * algebraMap k F (U i j) := by
  classical
  let d := KaehlerDifferential.D k F
  have hgen : span F (range (d ∘ x) ∪ range (d ∘ y)) = ⊤ := by
    rw [Set.range_comp, Set.range_comp, ← Set.image_union]
    exact span_D_generators _
  have hnull (l : Ω[F⁄k] →ₗ[F] F) : ∑ i, (l (d (x i)) • d (y i) + l (d (y i)) • d (x i)) = 0 := by
    apply (forall_dual_apply_eq_zero_iff F _).mp
    intro m
    simp only [map_sum, map_add, LinearMap.map_smul, smul_eq_mul]
    exact hn (l.compDer d) (m.compDer d)
  obtain ⟨s, hs⟩ := exists_pick (d ∘ x) (d ∘ y) hgen hnull
  let p := s.piecewise x y
  let q := s.piecewise y x
  have heq : s.piecewise (d ∘ x) (d ∘ y) = d ∘ p := by
    funext i
    by_cases hi : i ∈ s <;> simp [p, Finset.piecewise, hi]
  have hpi : AlgebraicIndependent k p := by
    apply (algebraicIndependent_iff_linearIndependent_D _).mpr
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [heq] at hs
      exact hs.ge
    · exact (Module.finrank_eq_card_basis (basis hz)).symm
  have hp := hpi.isTranscendenceBasis_of_lift_trdeg_le_of_finite hz.lift_cardinalMk_eq_trdeg.ge
  have hnp : NullTangent (k := k) p q := hn.pick s
  have hskew (i j : ι) : coordDer hp i (q j) + coordDer hp j (q i) = 0 := by
    have he := hnp (coordDer hp i) (coordDer hp j)
    simpa [ite_mul, mul_ite, Finset.sum_add_distrib, add_comm] using he
  obtain ⟨U, b, hu, hy⟩ := affine_skew_over_base (Y := q) hp hskew
  exact ⟨s, U, b, hp, hu, hy⟩

/-- Coefficient data for a fixed affine null plane in diagonal split-signature
coordinates. It can be applied over any extension field of `k`. -/
structure Plane (k ι : Type*) [Field k] where
  s : Finset ι
  U : Matrix ι ι k
  b : ι → k
  skew : ∀ i j, U i j + U j i = 0

namespace Plane

def p (W : Plane k ι) (x y : ι → F) : ι → F := W.s.piecewise (x + y) (x - y)

def q (W : Plane k ι) (x y : ι → F) : ι → F := W.s.piecewise (x - y) (x + y)

/-- Equation of the plane on the given pair of coordinate tuples. -/
def Rel (W : Plane k ι) (x y : ι → F) : Prop :=
  ∀ j, W.q x y j = algebraMap k F (W.b j) + ∑ i, W.p x y i * algebraMap k F (W.U i j)

omit [DecidableEq ι] in
theorem skew_self (W : Plane k ι) (a : ι → F) :
    ∑ j, a j * (∑ i, a i * algebraMap k F (W.U i j)) = 0 := by
  have hs (i j : ι) : algebraMap k F (W.U i j) + algebraMap k F (W.U j i) = 0 := by
    rw [← map_add, W.skew, map_zero]
  simp_rw [Finset.mul_sum]
  have he : (∑ j, ∑ i, a j * (a i * algebraMap k F (W.U i j))) =
      -(∑ j, ∑ i, a j * (a i * algebraMap k F (W.U i j))) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show algebraMap k F (W.U j i) = - algebraMap k F (W.U i j) from eq_neg_of_add_eq_zero_left (hs j i)]
    ring
  have : CharZero F := Algebra.charZero_of_charZero k F
  suffices (2 : F) * (∑ j, ∑ i, a j * (a i * algebraMap k F (W.U i j))) = 0 from
    (mul_eq_zero.mp this).resolve_left (by norm_num)
  linear_combination he

theorem eq_sum_sq (W : Plane k ι) {x y x' y' : ι → F}
    (hz : W.Rel x y) (hz' : W.Rel x' y') :
    ∑ j, (x j - x' j) ^ 2 = ∑ j, (y j - y' j) ^ 2 := by
  have hq (j : ι) : W.q x y j - W.q x' y' j =
      ∑ i, (W.p x y i - W.p x' y' i) * algebraMap k F (W.U i j) := by
    rw [hz j, hz' j, add_sub_add_left_eq_sub]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hl (j : ι) : (x j - x' j) ^ 2 - (y j - y' j) ^ 2 =
      (W.p x y j - W.p x' y' j) * (W.q x y j - W.q x' y' j) := by
    by_cases hi : j ∈ W.s <;> simp [p, q, Pi.add_apply, Pi.sub_apply, Finset.piecewise, hi] <;> ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [hl, hq]
  exact W.skew_self (fun i => W.p x y i - W.p x' y' i)

end Plane

omit [Fintype ι] [DecidableEq ι] in
/-- Change from diagonal (`x²−y²`) to hyperbolic coordinates preserves the
algebra generated by the coordinates. -/
theorem adjoin_sum_diff (x y : ι → F) :
    Algebra.adjoin k (range (x + y) ∪ range (x - y)) = Algebra.adjoin k (range x ∪ range y) := by
  let S := Algebra.adjoin k (range (x + y) ∪ range (x - y))
  let T := Algebra.adjoin k (range x ∪ range y)
  have hx (i : ι) : x i ∈ T := Algebra.subset_adjoin (Or.inl (mem_range_self i))
  have hy (i : ι) : y i ∈ T := Algebra.subset_adjoin (Or.inr (mem_range_self i))
  have ha (i : ι) : x i + y i ∈ S := Algebra.subset_adjoin (Or.inl (mem_range_self (f := x + y) i))
  have hb (i : ι) : x i - y i ∈ S := Algebra.subset_adjoin (Or.inr (mem_range_self (f := x - y) i))
  apply le_antisymm <;> apply Algebra.adjoin_le <;> intro z h
  · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact T.add_mem (hx i) (hy i)
    · exact T.sub_mem (hx i) (hy i)
  · have : CharZero F := Algebra.charZero_of_charZero k F
    rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have he : (2 : k)⁻¹ • ((x i + y i) + (x i - y i)) = x i := by
        rw [Algebra.smul_def, map_inv₀, map_ofNat]; field_simp; ring
      exact he ▸ S.smul_mem (S.add_mem (ha i) (hb i)) ((2 : k)⁻¹)
    · have he : (2 : k)⁻¹ • ((x i + y i) - (x i - y i)) = y i := by
        rw [Algebra.smul_def, map_inv₀, map_ofNat]; field_simp; ring
      exact he ▸ S.smul_mem (S.sub_mem (ha i) (hb i)) ((2 : k)⁻¹)

/-- Affine maximal-null classification in the diagonal coordinates used by the
Euclidean distance problem: if the generic tangent vectors preserve the split
quadratic form, the whole generic point belongs to a `k`-defined null plane.
The actual equations of that plane have affine-linear degree. -/
theorem exists_plane [IsAlgClosed k] {z x y : ι → F} (hz : IsTranscendenceBasis k z)
    [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) F]
    (hn : ∀ D E : Derivation k F F, ∑ i, D (x i) * E (x i) = ∑ i, D (y i) * E (y i)) :
    ∃ W : Plane k ι, W.Rel x y ∧ IsTranscendenceBasis k (W.p x y) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (range (x + y) ∪ range (x - y))) F := by
    rw [adjoin_sum_diff]
    infer_instance
  have hN : NullTangent (k := k) (x + y) (x - y) := by
    intro D E
    calc
      _ = ∑ i, (2 * (D (x i) * E (x i) - D (y i) * E (y i))) := by
            apply Finset.sum_congr rfl
            intro i _
            simp [Pi.add_apply, Pi.sub_apply]
            ring
      _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hn, sub_self, mul_zero]
  obtain ⟨s, U, b, hS, hu, hq⟩ := affine_maximal_null hz hN
  exact ⟨⟨s, U, b, hu⟩, hq, hS⟩

end Field

end Erdos1083.WittPivot
