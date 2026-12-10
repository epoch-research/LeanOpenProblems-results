import Submission.SMT21.RothTally104
import Submission.SMT21.JetForRoth104
import Submission.SMT21.JetHeightRoth104
import Submission.SMT21.DerivRothBridge104

/-! # Many simple matches of a high function to fixed moving targets -/
open scoped WithZero BigOperators Polynomial.Bivariate
open IntermediateField TauCeti TauCeti.AlgebraicGeometry Finset Polynomial
namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (H : IsFunctionField K F)

/-- All places where one of these functions has nonzero multiplicative order. -/
noncomputable def allOrderSupport {I : Type*} [Fintype I] (v : I → F) : Finset (Place K F) := by
  classical exact univ.biUnion (fun i => (div0 H (v i)).support)

lemma ord_eq_zero_outside {I : Type*} [Fintype I] {v : I → F} {P : Place K F}
    (h : P ∉ allOrderSupport H v) (i : I) : P.ord (v i) = 0 := by
  classical
  rw [← div0_apply H]
  apply Finsupp.notMem_support_iff.mp
  exact fun hp => h (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)

/-- Moving-target estimate with near-full simple matches on a common, large subsample
whose size is quadratic in the interpolation degree. All constants except the explicit
height coefficient may depend arbitrarily on the fixed targets and excluded places. -/
theorem strong_simple_subsample [CharZero K] [CharZero F] [IsAlgClosed K]
    {q : ℕ} (a : Fin q → F) (ha : Function.Injective a) {d : ℕ} (hd : 0 < d)
    (hq : d + (d+1)*(d+1)^2 ≤ q) :
    ∃ T : Finset (Fin q), (d+1)^2 ≤ T.card ∧ ∀ S : Finset (Place K F), ∃ C : ℤ,
      ∀ f : F, C < height0 H f →
        ((T.card : ℤ) - (12*(d:ℤ)+7))*height0 H f ≤
          (∑ i ∈ T, ((simpleHits H (f-a i) S).card : ℤ)) + C := by
  classical
  obtain ⟨t, ht⟩ := H.exists_transcendental
  let : FiniteDimensional K⟮t⟯ F := H.finiteDimensional_adjoin ht
  let D : Derivation K F F := derivativeOfSeparating ht
  have hDt : D t=1 := derivativeOfSeparating_self ht
  obtain ⟨B,hB,hD,hreg,hexact,hDh⟩ := exists_deriv_divisor H D hDt
  obtain ⟨T,Q,hcard,hQ,hJet⟩ := JetInterp.exists_nonsingular_jet_subsample a
    (fun i => D (a i)) ha hd (by simpa only [Fintype.card_fin] using hq)
  have hJet' : ∀ i ∈ T, Q.evalEval (a i) (D (a i)) = 0 ∧
      Q.derivative.evalEval (a i) (D (a i)) ≠ 0 := by
    simpa only [Polynomial.eval₂_evalRingHom] using hJet
  obtain ⟨L,hL,hcoeff,hQh⟩ := bivar_height H hQ
  refine ⟨T,hcard,?_⟩
  intro S
  let J := S ∪ B.support ∪ L.support ∪ allOrderSupport H a ∪
    allOrderSupport H (fun i => D (a i)) ∪ allOrderSupport H (fun i => Q.derivative.evalEval (a i) (D (a i))) ∪
    allOrderSupport H (fun ij : Fin q × Fin q => a ij.1 - a ij.2)
  obtain ⟨Cprox,hprox⟩ := fixed_proximity H D (exists_algebraMap_eq_of_deriv_eq_zero H D hDt)
    B hB hD hreg a J
  let Cbad := ∑ P ∈ J, ∑ i, ∑ j, zeros0 H (a i - a j) P
  let Cg := ((2*d+1 : ℕ):ℤ)*Divisor.degree B + Divisor.degree L
  let C := max Cprox ((∑ i ∈ T, height0 H (a i)) + 2*Cg+Cbad+Cprox)
  refine ⟨C,?_⟩
  intro f hf
  let g := Q.evalEval f (D f)
  have hgf : height0 H g ≤ (6*(d:ℤ)+2)*height0 H f + Cg := by
    have hq' := hQh f (D f)
    have hm := mul_le_mul_of_nonneg_left (hDh f) (a := ((2*d+1 : ℕ):ℤ)) (by positivity)
    dsimp only [g,Cg]; push_cast at *; linarith
  have hJ : S⊆J := by intro P h; simp only [J,mem_union,h,true_or]
  have hord P (hP : P∉J) : P∉B.support ∧ P∉L.support ∧ (∀ i, P.ord (a i)=0) ∧
      (∀ i, P.ord (D (a i))=0) ∧ (∀ i, P.ord (Q.derivative.evalEval (a i) (D (a i)))=0) ∧
      ∀ i j, P.ord (a i-a j)=0 := by
    simp only [J,mem_union,not_or] at hP
    obtain ⟨⟨⟨⟨⟨⟨hs,hb⟩,hl⟩,h1⟩,h2⟩,h3⟩,h4⟩ := hP
    exact ⟨hb,hl,ord_eq_zero_outside H h1,ord_eq_zero_outside H h2,
      ord_eq_zero_outside H h3,fun i j => ord_eq_zero_outside H h4 (i,j)⟩
  have uniq P (hP : P∉J) i (_ : i∈T) j (_ : j∈T) (hi : 0<P.ord (f-a i))
      (hj : 0<P.ord (f-a j)) : i=j := by
    by_contra h
    have hh := min_contact_le_collision P (ha.ne h) f
    rw [(hord P hP).2.2.2.2.2 i j] at hh; omega
  have jet P (hP : P∉J) i (hi : i∈T) (hr : 1<P.ord (f-a i)) :
      P.ord (f-a i)-1 ≤ P.ord g := by
    obtain ⟨hpb,hpl,hao,hdao,hdyo,hpairo⟩ := hord P hP
    have hreg' := regular_jet_ne_zero_and_ord P D (hcoeff _ hpl)
      (P.mem_integers_iff_ord_nonneg.2 (by rw [hao i]))
      (P.mem_integers_iff_ord_nonneg.2 (by rw [hdao i])) hr
      (hexact _ hpb _ (by omega)).2 (hJet' i hi).1 (hJet' i hi).2 (hdyo i)
    exact hreg'.2.ge
  have htotal := simple_hits_tally H a T f g hJ uniq jet
  have hw : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (by omega)
  choose pick hp using sum_zeros_local_control H a ha f
  have hsum := sum_le_sum (s := J) (fun P _ => hp P T)
  rw [sum_add_distrib] at hsum
  have hbnd := hprox f (lt_of_le_of_lt (le_max_left ..) hf) pick
  have hh : ∑ P ∈ J, ∑ i ∈ T, zeros0 H (f-a i) P ≤ (3*height0 H f+Cprox)+Cbad :=
    hsum.trans (by simpa only [zeros0_apply, Cbad] using add_le_add_left hbnd Cbad)
  have hc' : (∑ i ∈ T, height0 H (a i)) + 2*Cg+Cbad+Cprox ≤ C := le_max_right ..
  linarith

end Erdos104.Wronskian
