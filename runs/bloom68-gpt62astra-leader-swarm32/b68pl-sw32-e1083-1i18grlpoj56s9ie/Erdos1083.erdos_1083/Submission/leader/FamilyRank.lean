import Submission.FamilySheets
import Submission.FiberJet31
import Submission.CommonDegree

/-!
# Bounded-shift Hilbert lower bound for an arbitrary isolated equal-dimensional family

For any finite isolated family chosen from the minimal primes of equations of degree ≤D
in d variables, the Hilbert function of their union at dD+n is at least the sum of the
ordinary degrees times the full n-bounded binomial coefficient of their dimension.  No
purity, regularity, or proper-intersection assumption on the system of equations is needed.
-/

noncomputable section
namespace Erdos1083.FamilyInterpolation

open Module MvPolynomial NormField GenericFiber

variable {K : Type*} [Field K] [CharZero K]
variable {d r : ℕ} {J γ : Type*} [Fintype J] [Fintype γ]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- More general filtered form: it suffices that relations in the one tested degree vanish
on the selected component family; the polynomial map need not be an algebra morphism. -/
theorem filtered_family_lower [Nonempty J]
    (P : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (P j).IsPrime]
    (c : Fin r → Fin d → K) (hinj : Function.Injective P)
    (hp : ∀ j, FiniteProjection c (fracCoord K (P j)))
    (G : γ → MvPolynomial (Fin d) K) (D : ℕ) (hD : ∀ i, (G i).totalDegree ≤ D)
    (hmin : ∀ j, P j ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (φ : MvPolynomial (Fin d) K →ₗ[K] V) (n : ℕ)
    (hφ : ∀ f, f.totalDegree ≤ d*D+n → φ f = 0 → ∀ j, f ∈ P j) :
    (∑ j, Affine.degree (P j)) * (n+r).choose r ≤
      Module.finrank K ((restrictTotalDegree (Fin d) K (d*D+n)).map φ) := by
  classical
  let F := rational (Fin r) K
  let Ω := AlgebraicClosure F
  let S := (nonempty_sheetData P c Ω hinj hp G D hD hmin).some
  let β := params (K := K) (r := r) Ω
  let x i := S.e i ∘ fracCoord K (P (S.component i))
  let z i := fiberPoint S.b (x i)
  have val (f : MvPolynomial (Fin d) K) (hdeg : f.totalDegree ≤ d*D+n) (hf : φ f = 0) (i) :
      aeval (z i) (chart S.b β f) = 0 := by
    have he := DFunLike.congr_fun (eval_chart_eq S.b β (x i) (S.visible i)) f
    apply he.trans
    change f ∈ RingHom.ker (aeval (x i) : MvPolynomial (Fin d) K →ₐ[K] Ω).toRingHom
    rw [sheetKernel K _ _]
    exact hφ f hdeg hf _
  have h := FiberRank.choose_of_separators φ (chart S.b β) (fun j ↦ rowForm (S.b (.inl j)))
    (fun _ ↦ rowForm_degree _) (β ∘ X) (params_independent Ω) (chart_visible S.b β)
    (fun j ↦ rowForm (S.b (.inr j))) (fun _ ↦ rowForm_degree _) (chart_hidden S.b β)
    z (d*D) n S.δ S.degree S.self S.other val
  have hs : sumDegree P c = ∑ j, Affine.degree (P j) :=
    Finset.sum_congr rfl fun j _ ↦ ((hp j).degree_eq (P j)).symm
  simpa only [Fintype.card_fin, hs, Nat.add_comm r n, Nat.choose_symm_add (a := n)] using h

/-- The transcendence degree of the function field of an affine prime equals its canonical
natural-number dimension, viewed as a cardinal. -/
private theorem trdeg_fracCoord (Q : Ideal (MvPolynomial (Fin d) K)) [Q.IsPrime] :
    Algebra.trdeg K (funcField K Q) = (Affine.dim K Q : Cardinal) := by
  obtain ⟨r, _, c, hc⟩ := exists_projection Q
  rw [hc.quot_dim Q]
  have h := hc.basis.lift_cardinalMk_eq_trdeg
  simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using h.symm

/-- Bounded-shift Hilbert lower bound for the union of *any* selected equidimensional
minimal components, including an empty selection. All higher-dimensional extraneous
components are allowed. -/
theorem hilb_family_lower_fin {k D : ℕ} (f : γ → MvPolynomial (Fin d) K)
    (hD : ∀ i, (f i).totalDegree ≤ D) (U : Finset (Ideal (MvPolynomial (Fin d) K)))
    (hU : ∀ Q ∈ U, Q ∈ (Ideal.span (Set.range f)).minimalPrimes ∧ Affine.dim K Q = k)
    (n : ℕ) : (∑ Q ∈ U, Affine.degree Q) * (n+k).choose k ≤
      BezoutCut.hilb (⨅ Q : U, Q.val) (d*D+n) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simp
  have : Nonempty U := Finset.nonempty_coe_sort.mpr hn
  let P (j : U) := j.val
  have hmin j := (hU (P j) j.property).1
  have hdim j := (hU (P j) j.property).2
  have (j : U) : (P j).IsPrime := (hmin j).isPrime
  obtain ⟨r,_,c,hp⟩ := exists_simultaneous_primes P (fun i j ↦ by rw [trdeg_fracCoord, trdeg_fracCoord, hdim i, hdim j])
  let I := ⨅ j, P j
  have h := filtered_family_lower (V := MvPolynomial (Fin d) K ⧸ I) P c Subtype.val_injective hp f D hD hmin
    (Ideal.Quotient.mkₐ K I).toLinearMap n (fun g _ hg ↦ Ideal.mem_iInf.mp <| Ideal.Quotient.eq_zero_iff_mem.mp hg)
  have eqk : k = r := (hdim (Classical.arbitrary U)).symm.trans ((hp _).quot_dim _)
  simp only [← eqk] at h
  let φ := Ideal.Quotient.mkₐ K I
  have hker : RingHom.ker φ = I := by
    ext g; exact Ideal.Quotient.eq_zero_iff_mem
  change _ ≤ BezoutCut.hilb I _
  rw [← hker, BezoutCut.hilb_ker_eq φ]
  simpa only [P, Finset.sum_coe_sort] using h

end Erdos1083.FamilyInterpolation
