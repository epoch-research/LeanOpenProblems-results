import Submission.Proof.Work.SplitEndpoint32
import Submission.Proof.Work.PolarFamily32

/-! # Two native endpoint charts at an actual split parent

The two section systems may be reselected over a larger countable coefficient
field. The charts and full-test supports still correspond to the very same
original finite subspaces; the distinguished scalar marks are not tested
merely against each other. The caps and exemptions on the parent are unchanged.
-/
noncomputable section
namespace Erdos1083.SplitRoot32
open PolarClaims5 PolarForest32 SplitShore32 SplitEndpoint32 Module QuadraticMap MvPolynomial

variable {d e f L δ θ : ℕ} {i : SplitInput RealCanon d e f L}
  {X Y : Finset (Space i.A.V)}

abbrev AmbientForm (A : Ambient) := associated A.Q

private theorem hs (A : Ambient) : LinearMap.BilinForm.IsSymm (AmbientForm A) := ⟨associated_isSymm ℝ A.Q⟩

private theorem hn (i : SplitInput RealCanon d e f L) : (AmbientForm i.A).Nondegenerate := by
  rw [nondegenerate_associated_iff,nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero]
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := i.A.Q)
  rw [i.hpos,i.hneg,i.hdim] at h
  omega

/-- The underlying typed supports need only be SUBSETS of each parent's color. -/
structure Charts (i : SplitInput RealCanon d e f L) (X Y : Finset (Space i.A.V)) (δ θ : ℕ) where
  red : Shore (AmbientForm i.A) X Y (e+δ)
  blue : Shore (AmbientForm i.A) Y X (f+θ)
  red_original : X ⊆ i.X
  blue_original : Y ⊆ i.Y
  red_rank : ∀ J∈X, finrank ℝ J = e+1+δ
  blue_rank : ∀ J∈Y, finrank ℝ J = f+1+θ

/-- Choose both cuts in actual matrix coordinates; the blue rows are selected
AFTER adjoining all the red matrix entries. This enforces joint independence
even though the subsequent affine grades and basis choices are data-dependent. -/
theorem exists_charts {ι : Type*} [Fintype ι] (k : Subfield ℝ) [Countable k] (b : Basis ι ℝ i.A.V)
    (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (hδ : δ≤1) (hθ : θ≤1)
    (hx : X ⊆ i.X) (hy : Y ⊆ i.Y) (hX : ∀ J∈X, finrank ℝ J = e+1+δ) (hY : ∀ J∈Y, finrank ℝ J = f+1+θ) :
    ∃ T : Charts i X Y δ θ, AlgebraicIndependent k (Sum.elim (cutMatrix b T.blue.g) (cutMatrix b T.red.g)) := by
  let B := AmbientForm i.A
  have hr : e+δ < finrank ℝ i.A.V := by rw [i.hdim]; omega
  have hb : f+θ < finrank ℝ i.A.V := by rw [i.hdim]; omega
  obtain ⟨r,hir⟩ := exists_matrix_shore k b B (hs i.A) X Y (by intro J h; rw [hX J h]; omega) hr
  let F := RealRank.PointField k (cutMatrix b r.g)
  let : Countable F.toSubfield := RealRank.countable_pointField (K := k) (cutMatrix b r.g)
  obtain ⟨v,hiv⟩ := exists_matrix_shore F.toSubfield b B (hs i.A) Y X (by intro J h; rw [hY J h]; omega) hb
  refine ⟨⟨r,v,hx,hy,hX,hY⟩, ?_⟩
  have hiv' : AlgebraicIndependent F (cutMatrix b v.g) := hiv
  exact hir.sumElim_of_tower (S:=F) (fun _ h => ⟨⟨_,IntermediateField.subset_adjoin _ _ h⟩,rfl⟩) hiv'

namespace Charts
variable (T : Charts i X Y δ θ)

abbrev rx := point T.red i.hdim
abbrev by' := point T.blue i.hdim
abbrev redEq := hit T.red i.hdim
abbrev blueEq := hit T.blue i.hdim
abbrev redRoot := root T.red i.hdim δ
abbrev blueRoot := root T.blue i.hdim θ

/-- Both systems of tests use original pairs, in the f311 red-first orientation. -/
theorem red_iff {x y : Space i.A.V} (hx : x∈X) (hy : y∈Y) :
    eval (T.rx x) (T.redEq y) = 0 ↔ Perp (AmbientForm i.A) x y := eval_hit_point T.red i.hdim hx hy

theorem blue_iff {x y : Space i.A.V} (hx : x∈X) (hy : y∈Y) :
    eval (T.by' y) (T.blueEq x) = 0 ↔ Perp (AmbientForm i.A) x y := by
  rw [eval_hit_point T.blue i.hdim hy hx,perp_iff,perp_iff]
  exact ⟨fun h u hu s hs' => (hs i.A).eq_iff.mp (h s hs' u hu),
    fun h s hs' u hu => (hs i.A).eq_iff.mp (h u hu s hs')⟩

theorem red_mem {x : Space i.A.V} (hx : x∈X) : T.rx x ∈ T.redRoot := by
  change point T.red i.hdim (⟨x,hx⟩:X).val ∈ _
  rw [point_val]
  exact mark_mem_root T.red i.hdim _ (i.hX.mem_carrier _ (T.red_original hx)) (T.red_rank _ hx)

theorem blue_mem {y : Space i.A.V} (hy : y∈Y) : T.by' y ∈ T.blueRoot := by
  change point T.blue i.hdim (⟨y,hy⟩:Y).val ∈ _
  rw [point_val]
  exact mark_mem_root T.blue i.hdim _ (i.hY.mem_carrier _ (T.blue_original hy)) (T.blue_rank _ hy)

theorem dim_roots (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (hδ : δ≤1) (hθ : θ≤1) :
    RealRank.dim T.redRoot ≤ 2*d-e ∧ RealRank.dim T.blueRoot ≤ 2*d-f :=
  ⟨dim_root T.red i.hdim (hs i.A) (hn i) he hδ,dim_root T.blue i.hdim (hs i.A) (hn i) hf hθ⟩

theorem dim_tests (he : 2 ≤ d-e) (hf : 2 ≤ d-f) (hδ : δ≤1) (hθ : θ≤1) :
    (∀ j∈Y, RealRank.dim (T.redRoot ∩ {z | eval z (T.redEq j) = 0}) ≤ (d-e)+(d-f)-1-θ) ∧
    (∀ j∈X, RealRank.dim (T.blueRoot ∩ {z | eval z (T.blueEq j) = 0}) ≤ (d-e)+(d-f)-1-δ) := by
  refine ⟨fun j hj => dim_cut T.red i.hdim (hs i.A) (hn i) he hf hδ hθ ⟨j,hj⟩
      (i.hY.mem_carrier j (T.blue_original hj)) (T.blue_rank _ hj), fun j hj => ?_⟩
  rw [Nat.add_comm (d-e) (d-f)]
  exact dim_cut T.blue i.hdim (hs i.A) (hn i) hf he hθ hδ ⟨j,hj⟩ (i.hX.mem_carrier _ (T.red_original hj)) (T.red_rank _ hj)

/-- A selected mask stays in its original parent's ordinary graph, even after both
markers have been chosen. No converse for masked-out (e.g. doubly-rich) pairs. -/
theorem selected {E : Finset (Space i.A.V × Space i.A.V)}
    (mask : E ⊆ (splitFamily RealCanon d e f L).flags i) (ends : E ⊆ X ×ˢ Y) :
    ∀ z∈E, T.rx z.1 ∈ T.redRoot ∧ eval (T.rx z.1) (T.redEq z.2)=0 ∧
      T.by' z.2 ∈ T.blueRoot ∧ eval (T.by' z.2) (T.blueEq z.1)=0 := by
  intro z hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (ends hz)
  have hp := (mem_flags.mp (mask hz)).2.2.1
  exact ⟨T.red_mem hx,(T.red_iff hx hy).mpr hp,T.blue_mem hy,(T.blue_iff hx hy).mpr hp⟩

end Charts
end Erdos1083.SplitRoot32
