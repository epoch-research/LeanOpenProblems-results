import Submission.AffineDim
import Submission.CurveZeros

/-!
# Projection-independent affine degree from Hilbert coefficient witnesses

A degree witness supplies a sharp upper Hilbert coefficient and a matching lower coefficient
with an arbitrary additive shift. These determine the same integer for every normalization.
-/
namespace Erdos1083.Affine
open MvPolynomial Module BezoutCut

variable {k σ : Type*} [Field k]
local notation "Pols" => MvPolynomial σ k

/-- The exact maximum Hilbert bound with the specified dimension. -/
def Upper (I : Ideal Pols) (e : ℕ) : Prop :=
  ∀ n, hilb I n ≤ e * (n + dim k I).choose (dim k I)

/-- A matching lower coefficient, with an arbitrary fixed offset allowed. -/
def Lower (I : Ideal Pols) (e : ℕ) : Prop :=
  ∃ t, ∀ n, e * (n + dim k I).choose (dim k I) ≤ hilb I (n+t)

/-- Certificate for the intrinsic degree of one irreducible affine locus. -/
structure HasDegree (I : Ideal Pols) (e : ℕ) : Prop where
  upper : Upper I e
  lower : Lower I e

/-- The embedding degree from a polynomial coordinate presentation. -/
noncomputable def degree (I : Ideal Pols) : ℕ := sInf {e | Upper I e}

theorem Lower.le_upper {I : Ideal Pols} {e e' : ℕ} (h : Lower I e) (h' : Upper I e') : e ≤ e' := by
  obtain ⟨t,h⟩ := h
  apply BezoutCut.leading_choose (C := t + dim k I) (k := dim k I)
  intro n
  calc
    e * n.choose (dim k I) ≤ e * (n+dim k I).choose (dim k I) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ ≤ hilb I (n+t) := h n
    _ ≤ _ := by simpa only [Nat.add_assoc] using h' (n+t)

/-- Any witness, such as a finite projection field degree, computes `degree`. -/
theorem degree_eq_of_bounds {I : Ideal Pols} {e : ℕ} (he : HasDegree I e) : degree I = e := by
  have hu : degree I ∈ {d | Upper I d} := Nat.sInf_mem (s := {d | Upper I d}) ⟨e,he.upper⟩
  exact le_antisymm (Nat.sInf_le (s := {d | Upper I d}) he.upper) (he.lower.le_upper hu)

theorem hasDegree_degree {I : Ideal Pols} (hw : ∃ b, HasDegree I b) : HasDegree I (degree I) := by
  obtain ⟨e,he⟩ := hw
  simpa only [degree_eq_of_bounds he] using he

/-- The finite irreducible component ideals over a set of equations, allowed over any field. -/
noncomputable def components {S : Type*} [CommRing S] [IsNoetherianRing S] (H : Ideal S) :
    Finset (Ideal S) := (H.finite_minimalPrimes_of_isNoetherianRing S).toFinset

@[simp]
lemma mem_components {S : Type*} [CommRing S] [IsNoetherianRing S] {H Q : Ideal S} :
    Q ∈ components H ↔ Q ∈ H.minimalPrimes := Set.Finite.mem_toFinset _

/-- Total component degree of a proper hypersurface cut.  It is enough to have
Hilbert witnesses only for the parent and the selected child ideals. -/
theorem sum_degree_components [Fintype σ] (I : Ideal Pols) [I.IsPrime] (F : Pols) (hF : F ∉ I)
    (J : Finset (Ideal Pols)) (hJ : ∀ p ∈ J, p ∈ (I ⊔ Ideal.span {F}).minimalPrimes)
    (hp : ∃ e, HasDegree I e) (hc : ∀ p ∈ J, ∃ e, HasDegree p e) :
    (∑ p ∈ J, degree p) ≤ F.totalDegree * degree I := by
  classical
  by_cases h : J.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨p0,h0⟩ := h
  let r := dim k p0
  have hparent : r+1 = dim k I := dim_section_add_one k I p0 hF (hJ p0 h0)
  have hdim (p : J) : dim k p.val = r := by
    have h := dim_section_add_one k I p.val hF (hJ p.val p.property)
    omega
  have hprime (p : J) : p.val.IsPrime := (hJ p.val p.property).isPrime
  have incomp (p q : J) (h : p ≠ q) : ¬ p.val ≤ q.val := by
    intro hpq
    have he := (hJ q.val q.property).2 (hJ p.val p.property).1 hpq
    exact h (Subtype.ext (hpq.antisymm he))
  choose t ht using fun p : J => (hasDegree_degree (hc p.val p.property)).lower
  have h := BezoutCut.degree_section_le I (fun p : J => p.val)
    (fun i => le_sup_left.trans (hJ _ i.property).le) incomp F hF
    (fun i => (le_sup_right.trans (hJ _ i.property).le : Ideal.span {F} ≤ i.val)
        (Ideal.subset_span (Set.mem_singleton F))) (e := F.totalDegree) le_rfl
    (fun p => degree p.val) t (r := r)
    (fun n => by simpa only [hparent] using (hasDegree_degree hp).upper n)
    (fun i n => by simpa only [hdim i] using ht i n)
  rw [Finset.sum_subtype J (fun _ => Iff.rfl) degree]
  exact h

end Erdos1083.Affine

#print axioms Erdos1083.Affine.sum_degree_components
