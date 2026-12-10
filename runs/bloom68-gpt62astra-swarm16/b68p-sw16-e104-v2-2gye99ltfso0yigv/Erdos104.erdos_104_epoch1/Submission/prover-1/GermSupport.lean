import Submission.CartesianSupport
import Mathlib.Order.Filter.FilterProduct

/-! Polynomial supports transfer to and from germs without any algebraic or semialgebraic
quantifier elimination. The polynomial representative is degree-controlled at every fiber. -/

open Filter MvPolynomial Set
namespace Erdos104.GermSupport

variable {ι σ α : Type*} {R : Type*} [CommSemiring R] (u : Ultrafilter ι)
local notation "U" => Germ (u : Filter ι) R

noncomputable def rep (x : U) : ι → R := Classical.choose (Quotient.exists_rep x)

omit [CommSemiring R] in
theorem ofFun_rep (x : U) : Germ.ofFun (l := (u:Filter ι)) (rep u x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

noncomputable def model (p : MvPolynomial σ U) : MvPolynomial σ (ι → R) :=
  ∑ d ∈ p.support, monomial d (rep u (coeff d p))

noncomputable def slice (p : MvPolynomial σ U) (i : ι) : MvPolynomial σ R :=
  map (Pi.evalRingHom (fun _ : ι ↦ R) i) (model u p)

lemma model_lifts (p : MvPolynomial σ U) : map (Germ.coeRingHom (R := R) (u:Filter ι)) (model u p) = p := by
  rw [model,map_sum]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_monomial]; exact congrArg _ (ofFun_rep u _)

theorem degree_slice_le (p : MvPolynomial σ U) (i : ι) : (slice u p i).totalDegree ≤ p.totalDegree := by
  rw [slice,model,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [map_monomial]
  exact (totalDegree_monomial_le ..).trans (le_totalDegree hd)

/-- Every polynomial (non)vanishing test is exactly the test on its representatives at an ultrafilter-large set. -/
theorem eval_slice (p : MvPolynomial σ U) (x : σ → ι → R) :
    Germ.ofFun (l := (u:Filter ι)) (fun i ↦ eval (fun j ↦ x j i) (slice u p i)) =
      eval (fun j ↦ Germ.ofFun (l := (u:Filter ι)) (x j)) p := by
  let π := Germ.coeRingHom (R := R) (u:Filter ι)
  change _ = eval (π ∘ x) p
  conv_rhs => arg 2; rw [← model_lifts u p]
  rw [← MvPolynomial.map_eval]
  apply Germ.coe_eq.mpr
  filter_upwards with i
  exact ((MvPolynomial.map_eval (Pi.evalRingHom (fun _ : ι ↦ R) i) x (model u p))).symm

theorem eventually_ne_zero {p : MvPolynomial σ U} (hp : p ≠ 0) : ∀ᶠ i in u, slice u p i ≠ 0 := by
  classical
  obtain ⟨d,hd⟩ := not_forall.mp (mt (MvPolynomial.eq_zero_iff (p := p)).mpr hp)
  apply u.frequently_iff_eventually.mp
  intro h
  apply hd
  rw [← model_lifts u p,coeff_map]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with i hi
  have he := congrArg (coeff d) (not_not.mp hi)
  rwa [slice,coeff_map,coeff_zero] at he

theorem eval_zero_iff (p : MvPolynomial σ U) (x : σ → ι → R) :
    eval (fun j ↦ Germ.ofFun (l := (u:Filter ι)) (x j)) p = 0 ↔
    ∀ᶠ i in u, eval (fun j ↦ x j i) (slice u p i) = 0 := by
  rw [← eval_slice]; exact Germ.coe_eq

/-- A uniform-in-the-endpoint-fiber consequence, even when the number of tested labels
at stage `i` is unbounded. `A i` can be a code carrier of an arbitrary finite subconfiguration. -/
theorem eventually_all_of_all_germs [Nonempty α] (A : ι → Set α) {H : ι → α → Prop}
    (h : ∀ x : ι → α, (∀ᶠ i in u, x i ∈ A i) → ∀ᶠ i in u, H i (x i)) :
    ∀ᶠ i in u, ∀ a ∈ A i, H i a := by
  by_contra hn
  have hb := u.frequently_iff_eventually.mp (Filter.not_eventually.mp hn)
  simp only [not_forall] at hb
  obtain ⟨a,ha⟩ := Filter.skolem.mp hb
  exact ((h a (ha.mono fun _ hi ↦ hi.1)).and (ha.mono fun _ hi ↦ hi.2)).exists.elim
    (fun _ hj ↦ hj.2 hj.1)

/-- A polynomial obstruction on all endpoint germs produces *one* ordinary support polynomial
per row, of uniformly bounded degree and nonzero, valid simultaneously on the whole row. -/
theorem eventually_captured [Nonempty α] (A : ι → Set α) (x : ι → α → σ → R)
    (p : MvPolynomial σ U) (hp : p ≠ 0)
    (h : ∀ a : ι → α, (∀ᶠ i in u, a i ∈ A i) →
      eval (fun j ↦ Germ.ofFun (l := (u:Filter ι)) (fun i ↦ x i (a i) j)) p = 0) :
    ∀ᶠ i in u, ∃ q : MvPolynomial σ R, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ a ∈ A i, eval (x i a) q = 0 := by
  have hall := eventually_all_of_all_germs u A (H := fun i a ↦ eval (x i a) (slice u p i) = 0) <| by
    intro a ha
    exact (eval_zero_iff u p (fun j i ↦ x i (a i) j)).mp (h a ha)
  filter_upwards [hall,eventually_ne_zero u hp] with i h1 h2
  exact ⟨slice u p i,h2,degree_slice_le ..,h1⟩

end Erdos104.GermSupport
