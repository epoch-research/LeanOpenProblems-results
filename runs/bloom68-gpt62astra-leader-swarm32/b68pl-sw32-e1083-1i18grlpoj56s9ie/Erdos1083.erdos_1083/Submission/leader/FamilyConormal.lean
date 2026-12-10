import Submission.GenericVertical
import Submission.FamilySheets
import Submission.CommonDegree

/-!
# Bounded conormal witnesses for selected affine components

The isolated-sheet selectors give a first-jet witness on the common geometric generic
fiber. Transporting its jet back along the embedding of the marked sheet detects the
specified direction in the original component function field, with coefficients of the
witness polynomial still in the ground field.
-/

noncomputable section

namespace Erdos1083.FamilyInterpolation

open MvPolynomial Module NormField GenericFiber

variable {K J V γ : Type*} [Field K] [CharZero K] {d r : ℕ}
variable [Fintype J] [Nonempty J] (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
variable [Fintype γ] [AddCommGroup V] [Module K V]

local notation "Pol" => MvPolynomial (Fin d) K

/-- A common finite projection and a specified nonzero vertical direction on each
selected component give a bounded relation with a nonzero jet on some component.
The Hilbert bound is only required at `2 * d * D + 1 + t`; the other minimal primes
of the system need not have the same dimension or be selected. -/
theorem exists_conormal_witness (c : Fin r → Fin d → K) (hinj : Function.Injective P)
    (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (G : γ → Pol) (D : ℕ) (hD : ∀ a, (G a).totalDegree ≤ D)
    (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : Pol →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
    (t : ℕ) (ht : 5 * r * (2 * d * D + 1 + r) ≤ t)
    (hupper : finrank K ((restrictTotalDegree (Fin d) K (2 * d * D + 1 + t)).map φ) ≤
      sumDegree P c * (2 * d * D + 1 + t + r).choose r)
    (u : ∀ j, Fin d → funcField K (P j)) (hne : ∀ j, u j ≠ 0)
    (hvert : ∀ j a, rowValue (u j) (c a) = 0) :
    ∃ f : Pol, f.totalDegree ≤ 2 * d * D + 1 + t ∧ φ f = 0 ∧
      ∃ j, (∑ i, u j i * aeval (fracCoord K (P j)) (pderiv i f)) ≠ 0 := by
  classical
  let Ω := AlgebraicClosure (rational (Fin r) K)
  let β := params (K := K) (r := r) Ω
  obtain ⟨S⟩ := nonempty_sheetData P c Ω hinj hp G D hD hmin
  let : Nonempty (Fin (sumDegree P c)) := ⟨⟨0, sumDegree_pos_of_nonempty P c hp⟩⟩
  let x (l : Fin (sumDegree P c)) := S.e l ∘ fracCoord K (P (S.component l))
  let v (l : Fin (sumDegree P c)) := S.e l ∘ u (S.component l)
  have hv (l a) : rowValue (v l) (S.b (.inl a)) = 0 := by
    rw [S.visibleRow, ← map_rowValue, hvert, map_zero]
  have hnv (l) : v l ≠ 0 := by
    intro h
    apply hne (S.component l)
    funext i
    exact (S.e l).injective ((congrFun h i).trans (map_zero _).symm)
  have hval (f : Pol) (hf : φ f = 0) (l) :
      aeval (fiberPoint S.b (x l)) (chart S.b β f) = 0 := calc
    _ = aeval (x l) f := DFunLike.congr_fun (eval_chart_eq S.b β (x l) (S.visible l)) f
    _ = S.e l (aeval (fracCoord K (P (S.component l))) f) := (comp_aeval_apply ..).symm
    _ = 0 := by rw [(fracCoord_eval_eq_zero K _ f).mpr (hker f hf _), map_zero]
  have hchoose (B : ℕ) : (r + B).choose B = (B + r).choose r := by
    rw [Nat.add_comm r B]; exact Nat.choose_symm_add
  obtain ⟨f, hdeg, hf, l, hjet⟩ := FiberRank.exists_firstJet_witness φ (chart S.b β)
    (fun a ↦ rowForm (S.b (.inl a))) (fun _ ↦ rowForm_degree _) (β ∘ X)
    (params_independent Ω) (chart_visible S.b β)
    (fun a ↦ rowForm (S.b (.inr a))) (fun _ ↦ rowForm_degree _) (chart_hidden S.b β)
    (fun l ↦ fiberPoint S.b (x l)) (fun l ↦ fiberPoint S.b (v l))
    (fun l ↦ exists_fiberPoint_ne_zero S.b (v l) (hnv l) (hv l))
    (d * D) t S.δ S.degree S.self S.other hval
    (by simpa only [Fintype.card_fin, ← Nat.mul_assoc] using ht)
    (by rw [Nat.mul_assoc 2 d D] at hupper; simpa only [Fintype.card_fin, hchoose] using hupper)
  refine ⟨f, by simpa only [← Nat.mul_assoc] using hdeg, hf, S.component l, fun h ↦ hjet ?_⟩
  rw [firstDeriv_chart S.b β (x l) (v l) (S.visible l) (hv l)]
  exact (map_jet (S.e l) _ (u (S.component l)) f).symm.trans ((congrArg (S.e l) h).trans (map_zero _))

section ProjectionFree

variable {k : ℕ} (hinj : Function.Injective P) (hdim : ∀ j, Affine.dim K (P j) = k)
variable (G : γ → MvPolynomial (Fin d) K) (D : ℕ) (hD : ∀ a, (G a).totalDegree ≤ D)
variable (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
variable (φ : MvPolynomial (Fin d) K →ₗ[K] V) (hker : ∀ f, φ f = 0 → ∀ j, f ∈ P j)
variable (t : ℕ) (ht : 5 * k * (2 * d * D + 1 + k) ≤ t)
variable (hupper : finrank K ((restrictTotalDegree (Fin d) K (2 * d * D + 1 + t)).map φ) ≤
  (∑ j, Affine.degree (P j)) * (2 * d * D + 1 + t + k).choose k)
include hinj hdim hD hmin hker ht hupper
local notation "B" => 2 * d * D + 1 + t

/-- Projection-free version, using the intrinsic affine dimension and degrees. A single
projection works for **every** family of nonzero directions vertical to it. In particular
the caller can construct the directions *after* seeing the rows and their finite-projection
certificates. -/
theorem exists_projection_conormal_witness :
    ∃ c : Fin k → Fin d → K, (∀ j, FiniteProjection c (fracCoord K (P j))) ∧
      ∀ u : ∀ j, Fin d → funcField K (P j), (∀ j, u j ≠ 0) →
        (∀ j a, rowValue (u j) (c a) = 0) →
        ∃ f : Pol, f.totalDegree ≤ B ∧ φ f = 0 ∧
          ∃ j, (∑ i, u j i * aeval (fracCoord K (P j)) (pderiv i f)) ≠ 0 := by
  have htr (j : J) : Algebra.trdeg K (funcField K (P j)) = (k : Cardinal) := by
    obtain ⟨s, _, c, hc⟩ := exists_projection (P j)
    have hs : s = k := (hc.quot_dim (P j)).symm.trans (hdim j)
    simpa [← hs] using hc.basis.lift_cardinalMk_eq_trdeg.symm
  obtain ⟨s, _, c, hp⟩ := exists_simultaneous_primes P (fun i j ↦ (htr i).trans (htr j).symm)
  let j : J := Classical.arbitrary _
  have hs : s = k := ((hp j).quot_dim (P j)).symm.trans (hdim j)
  subst s
  have hsum : sumDegree P c = ∑ j, Affine.degree (P j) :=
    Finset.sum_congr rfl fun j _ ↦ ((hp j).degree_eq (P j)).symm
  exact ⟨c, hp, exists_conormal_witness P c hinj hp G D hD hmin φ hker t ht (by rwa [hsum])⟩

/-- Apply a branch test by realizing it with vertical jets for the chosen projection.
Only nonvanishing on relations in the branch ideal must transfer. For instance, one may
subtract a tangent derivation from a transverse frame field after the rows are chosen,
so its vertical representative computes the original field on those relations. There is
no claim for an arbitrary nonzero tangent vector. -/
theorem exists_conormal_witness_of_realize_vertical (Test : J → Pol → Prop)
    (realize_vertical : ∀ c : Fin k → Fin d → K, (∀ j, FiniteProjection c (fracCoord K (P j))) →
      ∀ j, ∃ u : Fin d → funcField K (P j), u ≠ 0 ∧ (∀ a, rowValue u (c a) = 0) ∧
        ∀ f : Pol, f ∈ P j → (∑ i, u i * aeval (fracCoord K (P j)) (pderiv i f)) ≠ 0 →
          Test j f) :
    ∃ f : Pol, f.totalDegree ≤ B ∧ φ f = 0 ∧ ∃ j, Test j f := by
  obtain ⟨c, hp, hw⟩ := exists_projection_conormal_witness P hinj hdim G D hD hmin φ hker t ht hupper
  choose u hne hvert htest using realize_vertical c hp
  obtain ⟨f, hdeg, hf, j, hj⟩ := hw u hne hvert
  exact ⟨f, hdeg, hf, j, htest j f (hker f hf j) hj⟩

end ProjectionFree

end Erdos1083.FamilyInterpolation
