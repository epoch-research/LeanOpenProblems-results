import Submission.Proof.Work.PolarBaseOne5
import Submission.Proof.Work12.SplitSignature

/-! # The two geometric alternatives for a split base row

In split coordinates the null sites perpendicular to a rank-`d` totally null row lie on
at most two isometry graphs. Irreducibility of the actual sites of a canonical carrier
puts its *whole span* on one of those graphs. In the nonnull case the polar of the row
is a nonnull space of rank `d+1`, so the one-kernel cap applies instead.
-/

namespace Erdos1083.SplitBaseGeom

open Module QuadraticMap PolarClaims5 Split
open QuadricCore (Carrier TotallyNull)

section Coordinates

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : LinearMap.BilinForm ℝ V} {T : V ≃ₗ[ℝ] (E × E)}

/-- Map a totally null subspace into the equal-norm coordinates used by `Split`. -/
theorem isNull_map (hT : ∀ v w, B v w = splitForm E (T v) (T w)) {U : Space V}
    (hU : TotallyNull B U) : IsNull (U.map T.toLinearMap) := by
  rintro _ ⟨u, hu, rfl⟩
  exact (splitForm_self_eq_zero_iff (T u)).mp ((hT u u).symm.trans (hU u hu u hu))

/-- Perpendicularity is preserved and reflected by split coordinates. -/
theorem mem_splitOrthogonal_map_iff (hT : ∀ v w, B v w = splitForm E (T v) (T w))
    {U : Space V} {x : V} :
    T x ∈ (splitForm E).orthogonal (U.map T.toLinearMap) ↔ x ∈ B.orthogonal U := by
  constructor
  · intro h u hu
    exact (hT u x).trans (h (T u) ⟨u, hu, rfl⟩)
  · rintro h _ ⟨u, hu, rfl⟩
    exact (hT u x).symm.trans (h u hu)

/-- An isometry graph, read as an actual subspace of the original realization. -/
def graphPullback (T : V ≃ₗ[ℝ] (E × E)) (A : E ≃ₗᵢ[ℝ] E) : Space V :=
  A.toLinearMap.graph.comap T.toLinearMap

@[simp] theorem mem_graphPullback (A : E ≃ₗᵢ[ℝ] E) (x : V) :
    x ∈ graphPullback T A ↔ (T x).2 = A (T x).1 := Iff.rfl

/-- Both parts of the maximal-null certificate hold in the original space. -/
theorem maxNull_graphPullback (hT : ∀ v w, B v w = splitForm E (T v) (T w))
    {d : ℕ} (hE : finrank ℝ E = d + 1) (A : E ≃ₗᵢ[ℝ] E) : MaxNull B d (graphPullback T A) := by
  constructor
  · calc
      finrank ℝ (graphPullback T A) = finrank ℝ A.toLinearMap.graph :=
        (T.ofSubmodule' _).finrank_eq
      _ = finrank ℝ E := by
        rw [LinearMap.graph_eq_range_prod]
        exact LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.fst h)
      _ = d + 1 := hE
  · apply (perp_iff ..).mpr
    intro x hx y hy
    rw [hT, splitForm_apply, (mem_graphPullback A x).mp hx,
      (mem_graphPullback A y).mp hy, A.inner_map_map, sub_self]

/-- Conversely, every maximal null in this realization is one of the pulled-back graphs. -/
theorem maxNull_iff_exists_graphPullback [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (hT : ∀ v w, B v w = splitForm E (T v) (T w)) {d : ℕ}
    (hE : finrank ℝ E = d + 1) {M : Space V} :
    MaxNull B d M ↔ ∃ A : E ≃ₗᵢ[ℝ] E, M = graphPullback T A := by
  constructor
  · intro hM
    obtain ⟨A, hA⟩ := exists_extension _ (isNull_map hT ((perp_iff ..).mp hM.2))
    refine ⟨A, Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.mp hA) ?_⟩
    exact (maxNull_graphPullback hT hE A).1.trans_le hM.1.ge
  · rintro ⟨A, rfl⟩
    exact maxNull_graphPullback hT hE A

end Coordinates

section Geometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {d : ℕ} {U : Space V}

/-- A single at-most-two-element family for a rank-`d` totally null `U`, valid for
all perpendicular canonical carriers of all orders. No population or cap is assumed. -/
theorem exists_maxNull_cover (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2 * d + 2)
    (hp : sigPos Q = d + 1) (hn : sigNeg Q = d + 1)
    (hU : TotallyNull (associated Q) U) (hrank : finrank ℝ U = d) :
    ∃ J : Finset (Space V), J.card ≤ 2 ∧ (∀ M ∈ J, MaxNull (associated Q) d M ∧ U ≤ M) ∧
      ∀ (f : ℕ) (S : Space V), Carrier (associated Q) f S → Perp (associated Q) U S →
        ∃ M ∈ J, S ≤ M := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hE : finrank ℝ E = d + 1 := finrank_euclideanSpace_fin
  obtain ⟨T, hT⟩ := exists_linearEquiv_splitForm_of_signature Q hp hn hdim
  let W := U.map T.toLinearMap
  have hdimW : finrank ℝ W + 1 = finrank ℝ E := by rw [hE, T.finrank_map_eq U, hrank]
  obtain ⟨A, C, _, hA, hC, sites, _, _⟩ := exists_two_extensions W (isNull_map hT hU) hdimW
  let J : Finset (Space V) := {graphPullback T A, graphPullback T C}
  refine ⟨J, Finset.card_le_two .., ?_, ?_⟩
  · have member (F : E ≃ₗᵢ[ℝ] E) (hF : W ≤ F.toLinearMap.graph) :
        MaxNull (associated Q) d (graphPullback T F) ∧ U ≤ graphPullback T F :=
      ⟨maxNull_graphPullback hT hE F, Submodule.map_le_iff_le_comap.mp hF⟩
    intro M hM
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact member A hA
    · exact member C hC
  · intro f S hS ho
    apply hS.contained_of_cover ⟨associated_isSymm ℝ Q⟩ J
    intro x hx
    have hox := (mem_splitOrthogonal_map_iff hT).mpr (ho hx.1)
    have hnx := (splitForm_self_eq_zero_iff (T x)).mp ((hT x x).symm.trans hx.2)
    rcases sites (T x) hox hnx with h | h
    · exact ⟨graphPullback T A, by simp [J], h⟩
    · exact ⟨graphPullback T C, by simp [J], h⟩

/-- Full split signature leaves no radical. -/
theorem associated_nondegenerate_of_signature (Q : QuadraticForm ℝ V)
    (hdim : finrank ℝ V = 2 * d + 2) (hp : sigPos Q = d + 1) (hn : sigNeg Q = d + 1) :
    (associated Q).Nondegenerate := by
  rw [nondegenerate_associated_iff, nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero]
  have hr := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  omega

/-- At effective budget one, a nonnull row and its polar both have half the ambient
rank. If its polar were totally null, it would equal its own polar, namely the row. -/
theorem nonnull_polar_of_carrier {B : LinearMap.BilinForm ℝ V} (hs : B.IsSymm)
    (hB : B.Nondegenerate) (hdim : finrank ℝ V = 2 * d + 2) {e : ℕ} (ha : d - e = 1)
    (hU : Carrier B e U) (hnot : ¬ TotallyNull B U) :
    finrank ℝ U = d + 1 ∧ finrank ℝ (B.orthogonal U) = d + 1 ∧ ¬ TotallyNull B (B.orthogonal U) := by
  have hu : finrank ℝ U = d + 1 := by
    obtain ⟨_, h⟩ := hU.resolve_left (fun h => hnot h.1)
    omega
  have hk : finrank ℝ (B.orthogonal U) = d + 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hB, hdim, hu]
    omega
  refine ⟨hu, hk, fun hnull => hnot ?_⟩
  have le : B.orthogonal U ≤ B.orthogonal (B.orthogonal U) := fun _ hx y hy => hnull y hy _ hx
  rw [LinearMap.BilinForm.orthogonal_orthogonal hB hs.isRefl] at le
  have eq := Submodule.eq_of_le_of_finrank_le le (hu.trans hk.symm).le
  exact eq ▸ hnull

end Geometry

section Row

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {d e f R : ℕ} {Y : Finset (Space V)} {U : Space V}

open Classical in
/-- The nonnull endpoint counts all perpendicular blue carriers, before masking. -/
theorem card_perp_le_of_nonnull (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2 * d + 2)
    (hp : sigPos Q = d + 1) (hn : sigNeg Q = d + 1) (ha : d - e = 1) (hf : f < d) (hR : 1 ≤ R)
    (hY : Good (RealCanon (associated Q)) d f R Y) (hU : RealCanon (associated Q) e U)
    (hnot : ¬ TotallyNull (associated Q) U) :
    (Y.filter (Perp (associated Q) U)).card ≤ 2 * R ^ (d - f - 1) := by
  have hs : LinearMap.BilinForm.IsSymm (associated Q) := ⟨associated_isSymm ℝ Q⟩
  obtain ⟨_, hk, hnotK⟩ := nonnull_polar_of_carrier hs (associated_nondegenerate_of_signature Q hdim hp hn)
    hdim ha hU hnot
  change (inside Y (LinearMap.BilinForm.orthogonal (associated Q) U)).card ≤ _
  rw [show d - f - 1 = d - 1 - f by omega]
  exact inside_nonnull_kernel_le hs hf hR hY hk hnotK

open Classical in
/-- Per-row alternative for `SplitBaseCount.ordinary_card_le_of_row_cover`. For a good
red input `X`, pass `hX.mem_carrier U hUX` as the last argument. -/
theorem base_alternative (Q : QuadraticForm ℝ V) (hdim : finrank ℝ V = 2 * d + 2)
    (hp : sigPos Q = d + 1) (hn : sigNeg Q = d + 1) (ha : d - e = 1) (hf : f < d) (hR : 1 ≤ R)
    (hY : Good (RealCanon (associated Q)) d f R Y) (hU : RealCanon (associated Q) e U) :
    (Y.filter (Perp (associated Q) U)).card ≤ 2 * R ^ (d - f - 1) ∨
      ∃ J : Finset (Space V), J.card ≤ 2 ∧ (∀ M ∈ J, MaxNull (associated Q) d M ∧ U ≤ M) ∧
        ∀ S ∈ Y, Perp (associated Q) U S → ∃ M ∈ J, S ≤ M := by
  change Carrier (associated Q) e U at hU
  rcases hU with ⟨hnull, hdimU⟩ | hg
  · obtain ⟨J, hsize, hmax, hcover⟩ := exists_maxNull_cover Q hdim hp hn hnull (by omega)
    exact Or.inr ⟨J, hsize, hmax, fun S hS => hcover f S (hY.mem_carrier S hS)⟩
  · obtain ⟨G⟩ := hg.1
    exact Or.inl (card_perp_le_of_nonnull Q hdim hp hn ha hf hR hY (Or.inr hg) G.not_totallyNull_restrict)

end Row

end Erdos1083.SplitBaseGeom
