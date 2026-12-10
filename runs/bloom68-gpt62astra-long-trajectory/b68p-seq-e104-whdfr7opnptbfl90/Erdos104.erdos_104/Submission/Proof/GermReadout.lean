import Submission.Proof.Patterns

/-! # Reading a finite unit-distance pattern from real germs

Choose coordinate representatives, then evaluate all labels at a single index.
The ultrafilter is needed for the negative tests: a failed equality of germs is
an eventual inequality of representatives. Finiteness lets us impose all the
tests, including the two injectivity conditions, simultaneously.
-/

open Filter
open scoped EuclideanGeometry

namespace Audit104.GermReadout
noncomputable section

/-- The real germ field used for the two coordinates. -/
abbrev R := Germ (hyperfilter ℕ).toFilter ℝ

/-- Squared Euclidean distance in the plane over the real germ field. -/
def sqdist (a b : R × R) : R := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Pointwise real square root gives a square root of every nonnegative germ. -/
theorem exists_sq_eq_of_nonneg (x : R) (hx : 0 ≤ x) : ∃ r : R, r ^ 2 = x := by
  induction x using Germ.inductionOn with
  | _ f =>
    refine ⟨Germ.ofFun (fun n ↦ Real.sqrt (f n)), Germ.coe_eq.mpr ?_⟩
    exact (Germ.coe_nonneg.mp hx).mono fun _ hn ↦ Real.sq_sqrt hn

private abbrev U := hyperfilter ℕ

/-- Take a real-plane sequence to the pair of its coordinate germs. -/
private def pointGerm (u : ℕ → ℝ²) : R × R :=
  (Germ.ofFun (fun n ↦ u n 0), Germ.ofFun (fun n ↦ u n 1))

private theorem pointGerm_surjective : Function.Surjective pointGerm := by
  rintro ⟨a, b⟩
  refine Germ.inductionOn₂ a b fun f g ↦ ?_
  exact ⟨fun n ↦ WithLp.toLp 2 ![f n, g n], rfl⟩

/-- Distinct labels remain distinct at one common large set of indices. -/
private theorem eventually_injective {ι : Type*} [Finite ι] (u : ι → ℕ → ℝ²)
    (hu : Function.Injective (pointGerm ∘ u)) :
    ∀ᶠ n in U, Function.Injective (fun i ↦ u i n) := by
  change ∀ᶠ n in U, ∀ i j, u i n = u j n → i = j
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
    Ultrafilter.eventually_imp.mpr fun (h : u i =ᶠ[U.toFilter] u j) ↦
      .of_forall fun _ ↦ hu ?_
  exact Prod.ext (h.fun_comp (fun a : ℝ² ↦ a 0)).germ_eq (h.fun_comp (fun a : ℝ² ↦ a 1)).germ_eq

private theorem sqdist_pointGerm_eq_one (u v : ℕ → ℝ²) :
    sqdist (pointGerm u) (pointGerm v) = 1 ↔ ∀ᶠ n in U, dist (u n) (v n) = 1 := by
  simp only [Square.dist_eq_one_iff]
  exact Germ.coe_eq

variable {q m : ℕ} (T : Patterns.Template q m) (p : Fin q → R × R) (z : Fin m → R × R)
    (hp : Function.Injective p) (hz : Function.Injective z)
    (he : ∀ j i, i ∈ T.val j ↔ sqdist (z j) (p i) = 1)

include hp hz he

/-- Read out injective real pins and sites with precisely the given labeled incidences. -/
theorem exists_real_embeddings : ∃ (P : Fin q ↪ ℝ²) (Z : Fin m ↪ ℝ²),
    ∀ j i, i ∈ T.val j ↔ dist (Z j) (P i) = 1 := by
  choose P hP using fun i ↦ pointGerm_surjective (p i)
  choose Z hZ using fun j ↦ pointGerm_surjective (z j)
  have pin := eventually_injective P (by simpa only [Function.comp_def, hP] using hp)
  have site := eventually_injective Z (by simpa only [Function.comp_def, hZ] using hz)
  have inc : ∀ᶠ n in U, ∀ j i, i ∈ T.val j ↔ dist (Z j n) (P i n) = 1 := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun i ↦ ?_
    have h : i ∈ T.val j ↔ ∀ᶠ n in U, dist (Z j n) (P i n) = 1 := by
      rw [← sqdist_pointGerm_eq_one, hZ, hP]
      exact he j i
    by_cases hi : i ∈ T.val j
    · exact (h.mp hi).mono fun _ hn ↦ iff_of_true hi hn
    · exact (Ultrafilter.eventually_not.mpr (h.not.mp hi)).mono fun _ hn ↦ iff_of_false hi hn
  obtain ⟨n, hnP, hnZ, hnE⟩ := (pin.and (site.and inc)).exists
  exact ⟨⟨fun i ↦ P i n, hnP⟩, ⟨fun j ↦ Z j n, hnZ⟩, hnE⟩

/-- Forgetting labels preserves both cardinalities; at each chosen site the incident
pin labels form its template row, which has cardinality at least three. -/
theorem exists_real_plane : ∃ Q H : Finset ℝ²,
    Q.card = q ∧ H.card = m ∧ Square.RichCenters Q H := by
  classical
  obtain ⟨P, Z, h⟩ := exists_real_embeddings T p z hp hz he
  refine ⟨Finset.univ.map P, Finset.univ.map Z, by simp, by simp, ?_⟩
  intro c hc
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hc
  rw [Square.pins_eq_filter, Finset.filter_map, Finset.card_map]
  simpa only [Function.comp_def, ← h, Finset.filter_mem_eq_inter, Finset.univ_inter] using T.2 j

end
end Audit104.GermReadout
