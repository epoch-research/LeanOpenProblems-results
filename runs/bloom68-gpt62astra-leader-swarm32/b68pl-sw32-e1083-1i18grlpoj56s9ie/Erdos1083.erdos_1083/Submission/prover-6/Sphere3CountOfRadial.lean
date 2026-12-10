import Submission.ReducedUnion
import Submission.Spherical3LineEventual
import Submission.StudyPointBound
import Submission.Sphere3CountInput
import Submission.DistanceEstimateImports
import Submission.LightCayley
import Submission.SimultaneousNormalization
import Submission.PairSheets

/-! # Sphere3 Count Of Radial and its supporting estimates -/

section File_RadialCuts
/-  # Curves from proper intersections in affine three-space -/
namespace Erdos1083.RadialIdeals
open MvPolynomial
abbrev Curve (k : Type*) [Field k] :=
  {p : Ideal (MvPolynomial (Fin 3) k) // p.IsPrime ∧ Affine.dim k p = 1}
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial (Fin 3) k
def onCurve (i : Curve k) (x : Fin 3 → k) : Prop :=
  i.val ≤ RingHom.ker (MvPolynomial.aeval x)
noncomputable def curveDegree (i : Curve k) : ℕ := Affine.degree i.val
private theorem dim_of_polynomial_quotient {I : Ideal R} [I.IsPrime] {d : ℕ}
    (e : (R ⧸ I) ≃ₐ[k] MvPolynomial (Fin d) k) : Affine.dim k I = d := by
  simpa using Affine.dim_of_basis k I
    (e.symm.isTranscendenceBasis (IsTranscendenceBasis.mvPolynomial (Fin d) k))
theorem dim_bot : Affine.dim k (⊥ : Ideal R) = 3 :=
  dim_of_polynomial_quotient (AlgEquiv.quotientBot k R)
theorem degree_bot_le_one : Affine.degree (⊥ : Ideal R) ≤ 1 := by
  classical
  apply Nat.sInf_le (s := {e | Affine.Upper (⊥ : Ideal R) e})
  intro n
  rw [dim_bot, one_mul]
  let S : Set (Fin 3 →₀ ℕ) := {m | m.sum (fun _ a => a) ≤ n}
  let pad (m : S) : Sym (Option (Fin 3)) n :=
    ⟨(m.val.optionElim (n - m.val.sum (fun _ a => a))).toMultiset, by
      rw [Finsupp.card_toMultiset, Finsupp.sum_option_index _ _ (by simp) (by simp),
        Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
      exact Nat.sub_add_cancel m.property⟩
  have hi : Function.Injective pad := by
    intro a b hab
    apply Subtype.ext
    simpa [pad] using congrArg (fun y : Sym (Option (Fin 3)) n => y.val.toFinsupp.some) hab
  let : Fintype S := Fintype.ofInjective pad hi
  calc
    _ ≤ Module.finrank k (restrictTotalDegree (Fin 3) k n) := Submodule.finrank_map_le _ _
    _ = Fintype.card S := Module.finrank_eq_card_basis (basisRestrictSupport k S)
    _ ≤ Fintype.card (Sym (Option (Fin 3)) n) := Fintype.card_le_of_injective pad hi
    _ = (n + 3).choose 3 := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one,
        Nat.add_comm 3 n, Nat.choose_symm_add]
private theorem hypersurface_bounds
    (hw : ∀ I : Ideal R, I.IsPrime → ∃ b, Affine.HasDegree I b)
    {f : R} (hf : Irreducible f) :
    Affine.dim k (Ideal.span {f}) = 2 ∧ Affine.degree (Ideal.span {f}) ≤ f.totalDegree := by
  classical
  let I : Ideal R := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  have h0 : f ∉ (⊥ : Ideal R) := hf.ne_zero
  have hm : I ∈ ((⊥ : Ideal R) ⊔ Ideal.span {f}).minimalPrimes := by
    rw [bot_sup_eq]
    change I ∈ I.minimalPrimes
    simp [Ideal.minimalPrimes_eq_subsingleton_self]
  have hd := Affine.dim_section_add_one k ⊥ I h0 hm
  rw [dim_bot] at hd
  have hs := Affine.sum_degree_components ⊥ f h0 {I}
    (by simpa using hm) (hw ⊥ inferInstance)
    (by simpa using hw I inferInstance)
  change Affine.dim k I = 2 ∧ Affine.degree I ≤ f.totalDegree
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ f.totalDegree * Affine.degree (⊥ : Ideal R) := by simpa using hs
    _ ≤ f.totalDegree * 1 := Nat.mul_le_mul_left _ degree_bot_le_one
    _ = _ := Nat.mul_one _
theorem proper_cuts (hw : ∀ I : Ideal R, I.IsPrime → ∃ b, Affine.HasDegree I b)
    (P : Finset (Fin 3 → k)) (f g : R) (hf : Irreducible f) (_hg : g ≠ 0) (hfg : ¬ f ∣ g) :
    ∃ J : Finset (Curve k), (∑ i ∈ J, curveDegree i) ≤ f.totalDegree * g.totalDegree ∧
      ∀ x ∈ P, eval x f = 0 → eval x g = 0 → ∃ i ∈ J, onCurve i x := by
  classical
  let I : Ideal R := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  have hgI : g ∉ I := fun h => hfg (Ideal.mem_span_singleton.mp h)
  obtain ⟨hd, he⟩ : Affine.dim k I = 2 ∧ Affine.degree I ≤ f.totalDegree :=
    hypersurface_bounds hw hf
  let T := Affine.components (I ⊔ Ideal.span {g})
  have hm (p : Ideal R) (hp : p ∈ T) : p ∈ (I ⊔ Ideal.span {g}).minimalPrimes :=
    Affine.mem_components.mp hp
  have hT (p : Ideal R) (hp : p ∈ T) : p.IsPrime ∧ Affine.dim k p = 1 := by
    have h := Affine.dim_section_add_one k I p hgI (hm p hp)
    exact ⟨(hm p hp).isPrime, by omega⟩
  refine ⟨T.subtype _, ?_, ?_⟩
  · calc
      _ = ∑ p ∈ T, Affine.degree p := Finset.sum_subtype_of_mem Affine.degree hT
      _ ≤ g.totalDegree * Affine.degree I := Affine.sum_degree_components I g hgI T hm
        (hw I inferInstance) (fun p hp => hw p (hT p hp).1)
      _ ≤ g.totalDegree * f.totalDegree := Nat.mul_le_mul_left _ he
      _ = _ := Nat.mul_comm _ _
  · intro x _ hxf hxg
    let Kx : Ideal R := RingHom.ker (aeval x)
    have : Kx.IsPrime := RingHom.ker_isPrime _
    have hle : I ⊔ Ideal.span {g} ≤ Kx := sup_le
      (Kx.span_singleton_le_iff_mem.mpr hxf) (Kx.span_singleton_le_iff_mem.mpr hxg)
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le hle
    have hpT : p ∈ T := Affine.mem_components.mpr hp
    exact ⟨⟨p, hT p hpT⟩, Finset.mem_subtype.mpr hpT, hpx⟩
instance curveNonempty : Nonempty (Curve k) := by
  let φ : R →ₐ[k] MvPolynomial (Fin 1) k := rename fun _ => 0
  have hs : Function.Surjective φ := rename_surjective _ (fun j => ⟨0, Subsingleton.elim _ j⟩)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  exact ⟨⟨RingHom.ker φ, inferInstance,
    dim_of_polynomial_quotient (Ideal.quotientKerAlgEquivOfSurjective hs)⟩⟩
end Erdos1083.RadialIdeals
end File_RadialCuts

section File_RadialDegreeOne
/-  # Degree-one affine curves are lines -/
namespace Erdos1083.RadialIdeals
open MvPolynomial BezoutCut
variable {k : Type*} [Field k]
local notation "Pols" => MvPolynomial (Fin 3) k
private theorem exists_transcendental_coord (I : Ideal Pols) (hdim : Affine.dim k I = 1) :
    ∃ i : Fin 3, Transcendental k (Ideal.Quotient.mk I (X i)) := by
  classical
  by_contra h
  let q := Ideal.Quotient.mkₐ k I
  have hX (i : Fin 3) : IsAlgebraic k (q (X i)) := by
    by_contra hi
    exact h ⟨i, hi⟩
  have halg : Algebra.IsAlgebraic k (Pols ⧸ I) := by
    constructor
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    change IsAlgebraic k (q p)
    induction p using MvPolynomial.induction_on with
    | C c => exact isAlgebraic_algebraMap c
    | add p r hp hr => rw [map_add]; exact hp.add hr
    | mul_X p j hp => rw [map_mul]; exact hp.mul (hX j)
  simp [Affine.dim, trdeg_eq_zero_iff.mpr halg] at hdim
private theorem exists_affine_coordinates (I : Ideal Pols) [I.IsPrime]
    (hdim : Affine.dim k I = 1) (h1 : hilb I 1 ≤ 2) :
    ∃ i : Fin 3, Transcendental k (Ideal.Quotient.mk I (X i)) ∧
      ∃ origin dir : Fin 3 → k, dir ≠ 0 ∧ ∀ j,
        origin j • (1 : Pols ⧸ I) + dir j • Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (X j) := by
  classical
  let q := Ideal.Quotient.mkₐ k I
  let z (j : Fin 3) := q (X j)
  obtain ⟨i, hi⟩ := exists_transcendental_coord I hdim
  have hnc (c : k) : c • (1 : Pols ⧸ I) ≠ z i := by
    intro h
    apply hi
    change IsAlgebraic k (z i)
    rw [← h]
    exact isAlgebraic_one.smul c
  have hli : LinearIndependent k ![z i, (1 : Pols ⧸ I)] :=
    linearIndependent_fin2.mpr ⟨one_ne_zero, hnc⟩
  have hX (j : Fin 3) : z j ∈ slice I 1 :=
    ⟨X j, (mem_restrictTotalDegree _ _ _).mpr (by simp), rfl⟩
  have hunit : (1 : Pols ⧸ I) ∈ slice I 1 :=
    ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp), map_one q⟩
  have hspan : Submodule.span k {z i, (1 : Pols ⧸ I)} = slice I 1 := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.pair_subset (hX i) hunit))
    rw [← Matrix.range_cons_cons_empty (z i) (1 : Pols ⧸ I) ![], finrank_span_eq_card hli,
      Fintype.card_fin]
    exact h1
  have hrel (j : Fin 3) := Submodule.mem_span_pair.mp (hspan.symm ▸ hX j)
  choose dir origin hcoord using hrel
  refine ⟨i, hi, origin, dir, ?_, fun j => (add_comm ..).trans (hcoord j)⟩
  intro h
  apply hnc (origin i)
  simpa only [h, Pi.zero_apply, zero_smul, zero_add] using hcoord i
theorem line_of_hilb_one_le_two (I : Ideal Pols) [I.IsPrime] (hdim : Affine.dim k I = 1)
    (h1 : hilb I 1 ≤ 2) :
    ∃ origin dir : Fin 3 → k, dir ≠ 0 ∧ ∀ x,
      (I ≤ RingHom.ker (aeval x)) ↔ ∃ t : k, origin + t • dir = x := by
  obtain ⟨i, hi, origin, dir, hdir, hcoord⟩ := exists_affine_coordinates I hdim h1
  refine ⟨origin, dir, hdir, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let E := Ideal.Quotient.liftₐ I (aeval x) (fun _ hp => hx hp)
    have hE (j : Fin 3) : E (Ideal.Quotient.mk I (X j)) = x j := by
      change aeval x (X j) = x j
      simp
    refine ⟨x i, funext fun j => ?_⟩
    simpa only [map_add, map_smul, map_one, hE, smul_eq_mul, mul_one, Pi.add_apply,
      Pi.smul_apply, mul_comm] using congrArg E (hcoord j)
  · rintro ⟨t, rfl⟩
    let L : Pols →ₐ[k] Polynomial k :=
      aeval fun j => origin j • (1 : Polynomial k) + dir j • Polynomial.X
    let e := Polynomial.aeval (R := k) (Ideal.Quotient.mk I (X i))
    have hcomp : e.comp L = Ideal.Quotient.mkₐ k I := by
      ext j
      simpa only [e, L, AlgHom.comp_apply, aeval_X, map_add, map_smul, map_one,
        Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk] using hcoord j
    have hL (p : Pols) (hp : p ∈ I) : L p = 0 := by
      apply (transcendental_iff_injective.mp hi)
      rw [map_zero]
      change (e.comp L) p = 0
      rw [hcomp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have ht : (Polynomial.aeval (R := k) t).comp L = aeval (origin + t • dir) := by
      ext j
      simp [L, mul_comm]
    intro p hp
    change aeval _ p = 0
    rw [← ht, AlgHom.comp_apply, hL p hp, map_zero]
end Erdos1083.RadialIdeals
end File_RadialDegreeOne

section File_RadialIdeals
/-  # Plane chart occupancies from prime curves and stationary cone hosts -/
namespace Erdos1083.RadialIdeals
open MvPolynomial Finset Module RadialLine
variable {K : Type*} [Field K]
noncomputable def atPin (a : Vec K) (f : Form K) : Form K :=
  aeval (fun j => X j - C (a j)) f
def onCone (a : Vec K) (f : Form K) (i : Curve K) : Prop := atPin a f ∈ i.val
theorem atPin_degree (a : Vec K) (f : Form K) : (atPin a f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [atPin,f.as_sum, map_sum]
  apply totalDegree_finsetSum_le; intro v hv
  rw [aeval_monomial]
  have hj (j) : (X j - C (a j)).totalDegree ≤ 1 := by
    simpa using (totalDegree_sub (X j) (C (a j)))
  let L := fun j => (X j - C (a j) : Form K) ^ (v j)
  change (C (f.coeff v) * ∏ j ∈ v.support, L j).totalDegree ≤ f.totalDegree
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd v.support L).trans ?_
  apply le_trans (b := ∑ j ∈ v.support, v j) _ (le_totalDegree hv)
  exact sum_le_sum fun j _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hj j)).trans_eq (Nat.mul_one _))
open Classical in
theorem proper_section [DecidableEq K] (P : Finset (Vec K)) (a : Vec K) (f : Form K) (i : Curve K)
    (hd : Affine.HasDegree i.val (curveDegree i)) (hp : ¬onCone a f i) :
    (P.filter fun x => onCurve i x ∧ eval (x-a) f=0).card ≤ f.totalDegree*curveDegree i := by
  classical
  have hi := i.property.1
  let φ := Ideal.Quotient.mkₐ K i.val
  have hker : RingHom.ker φ = i.val := Ideal.mk_ker
  have hdeg (n) : finrank K ((restrictTotalDegree _ K n).map φ.toLinearMap) ≤ curveDegree i*(n+1) := by
    change BezoutCut.hilb i.val n ≤ _
    simpa only [i.property.2,Nat.choose_one_right] using hd.upper n
  refine (BezoutCut.card_curve_zeros φ _ (fun w hw => ?_) hdeg (atPin a f)
    (fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right (curveDegree i) (atPin_degree a f))
  · rw [hker]; exact (mem_filter.mp hw).2.1
  · change eval w (aeval (fun i => X i - C (a i)) f) = 0
    rw [RadialForms.eval_shift]; exact (mem_filter.mp hw).2.2
theorem pins_lie_on_line [IsAlgClosed K] (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ)
    (hq : Queries B q h) (i : Curve K) (hd : Affine.HasDegree i.val (curveDegree i))
    (h1 : curveDegree i ≤ 1) : ∀ a ∈ pins onCone B q i, onCurve i a := by
  classical
  have := i.property.1
  have hu := hd.upper 1
  simp [i.property.2] at hu
  obtain ⟨u,v,hv,hl⟩ := line_of_hilb_one_le_two i.val i.property.2 (by omega)
  let H := pins onCone B q i
  have h₁ (a) (ha : a∈H) := (hq a (mem_filter.mp ha).1).1
  have hz (a) (ha : a∈H) (t : K) : eval ((u+t • v)-a) (q a) = 0 := by
    have hx := (hl (u+t • v)).2 ⟨t,rfl⟩
    have hmem := hx ((mem_filter.mp ha).2 : onCone a (q a) i)
    exact (RadialForms.eval_shift a (u+t • v) (q a)).symm.trans hmem
  have hs := host_on_linear_carrier H id q u v hv (fun a ha =>
    ⟨(h₁ a ha).1, (h₁ a ha).2.2, (h₁ a ha).2.1⟩) hz
  exact fun a ha => (hl a).2 (hs a ha)
structure StationaryBound (K : Type*) [Field K] (C : ℕ) : Prop where
  high : ∀ (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ), Queries B q h →
    ∀ i : Curve K, 1 < curveDegree i → 4*h < curveDegree i →
      (∀ a ∈ B, onCone a (q a) i) → B.card ≤ C*h^2
  pair : ∀ (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ), Queries B q h →
    ∀ i j : Curve K, 1 < curveDegree i → 1 < curveDegree j → i ≠ j →
      (∀ a ∈ B, onCone a (q a) i ∧ onCone a (q a) j) → B.card ≤ C*h^2
open Classical in
theorem curveData [IsAlgClosed K] [DecidableEq K] (P : Finset (Vec K)) (r C : ℕ)
    (hw : ∀ I : Ideal (Form K), I.IsPrime → ∃ b, Affine.HasDegree I b)
    (hmass : ∀ i : Curve K, (P.filter (onCurve i)).card ≤ C*r^2 * curveDegree i)
    (hs : StationaryBound K C) :
    CurveData P r C curveDegree onCurve onCone (fun i => curveDegree i ≤ 1) := by
  classical
  have hd (i : Curve K) : Affine.HasDegree i.val (curveDegree i) :=
    Affine.hasDegree_degree (hw i.val i.property.1)
  refine ⟨proper_cuts hw P, hmass, fun a _ f _ _ _ i => proper_section P a f i (hd i), ?_, ?_, ?_⟩
  · intro B hB h q hq i hline
    have hp := pins_lie_on_line B q h hq i (hd i) hline
    calc
      _ ≤ (P.filter (onCurve i)).card := card_le_card fun a ha =>
        mem_filter.mpr ⟨hB (mem_filter.mp ha).1, hp a ha⟩
      _ ≤ _ := (hmass i).trans ((Nat.mul_le_mul_left _ hline).trans_eq (Nat.mul_one _))
  · intro B _ h q hq i hi hi'
    exact hs.high _ q h (fun a ha => hq a (mem_filter.mp ha).1) i (lt_of_not_ge hi) hi'
      (fun a ha => (mem_filter.mp ha).2)
  · intro B _ h q hq i j hi hj hij
    exact hs.pair _ q h (fun a ha => hq a (mem_filter.mp (mem_inter.mp ha).1).1) i j
      (lt_of_not_ge hi) (lt_of_not_ge hj) hij (fun a ha =>
        ⟨(mem_filter.mp (mem_inter.mp ha).1).2, (mem_filter.mp (mem_inter.mp ha).2).2⟩)
end Erdos1083.RadialIdeals
end File_RadialIdeals

section File_RadialMetricInputs
/-  # Physical curve mass for the finite radial estimate -/
namespace Erdos1083.RadialMetricInputs
open Finset MetricCurveMass RadialIdeals
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {K : Type*} [Field K]
private theorem degree_inputs [Infinite K] (i : Curve K) :
    HilbBound (Ideal.Quotient.mkₐ K i.val) (curveDegree i) ∧ 1 ≤ curveDegree i := by
  have : i.val.IsPrime := i.property.1
  obtain ⟨_, _, _, h⟩ := NormField.exists_projection i.val
  have := h.finite
  rw [curveDegree, h.degree_eq i.val]
  refine ⟨fun n => ?_, Module.finrank_pos⟩
  change BezoutCut.hilb i.val n ≤ _
  simpa only [i.property.2, Nat.choose_one_right] using (h.hasDegree i.val).upper n
private theorem on_quotient (i : Curve K) {w : Fin 3 → K} (hw : onCurve i w) :
    On (Ideal.Quotient.mkₐ K i.val) w := by
  have hker : RingHom.ker (Ideal.Quotient.mkₐ K i.val) = i.val := Ideal.mk_ker
  exact hker.le.trans hw
private theorem scale_mass {s r C e : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : s ≤ r^2)
    (he : 1 ≤ e) : 2*s*e + 1 ≤ C*r^2*e := by
  calc
    2*s*e + 1 ≤ 2*r^2*e + r^2*e :=
      Nat.add_le_add (Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 hs))
        (Nat.mul_pos (pow_pos hr 2) he)
    _ = 3*r^2*e := by ring
    _ ≤ C*r^2*e := Nat.mul_le_mul_right e (Nat.mul_le_mul_right _ hC)
local instance [Algebra ℝ K] : Infinite K :=
  Infinite.of_injective (algebraMap ℝ K) (algebraMap ℝ K).injective
variable [Algebra ℝ K] [DecidableEq K]
open Classical in
theorem hmass_euclidean (Q : Finset (E 3)) {r C : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C)
    (hs : distinctDistances Q ≤ r^2) :
    ∀ i : Curve K, ((Q.image (coordK K)).filter (onCurve i)).card ≤ C*r^2*curveDegree i := by
  classical
  intro i
  have : i.val.IsPrime := i.property.1
  obtain ⟨hil, he⟩ := degree_inputs i
  refine (euclidean_mass (Ideal.Quotient.mkₐ K i.val) hil Q _ ?_ ?_).trans (scale_mass hr hC hs he)
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
    exact ⟨p, hp, rfl⟩
  · exact fun _ hw => on_quotient i (mem_filter.mp hw).2
open Classical in
theorem hmass_gnomonic (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4)
    (hunit : ∀ p ∈ Q, ‖p‖ = 1) (hchart : ∀ p ∈ Q, (R p) 0 ≠ 0)
    {r C : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : distinctDistances Q ≤ r^2) :
    ∀ i : Curve K, ((Q.image (fun p => siteK K (R p))).filter (onCurve i)).card ≤
      C*r^2*curveDegree i := by
  classical
  intro i
  have : i.val.IsPrime := i.property.1
  obtain ⟨hil, he⟩ := degree_inputs i
  refine (gnomonic_mass (d := 3) R R.isometry (Ideal.Quotient.mkₐ K i.val) hil Q
    (fun p hp => (R.norm_map p).trans (hunit p hp)) _ ?_ ?_).trans (scale_mass hr hC hs he)
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
    exact ⟨p, hp, hchart p hp, rfl⟩
  · exact fun _ hw => on_quotient i (mem_filter.mp hw).2
theorem curveData_euclidean [IsAlgClosed K] (Q : Finset (E 3)) {r C : ℕ}
    (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : distinctDistances Q ≤ r^2)
    (hStationary : StationaryBound K C) :
    RadialLine.CurveData (Q.image (coordK K)) r C curveDegree onCurve onCone
      (fun i => curveDegree i ≤ 1) :=
  RadialIdeals.curveData _ r C (fun I hI => have := hI; Affine.exists_hasDegree_of_prime I)
    (hmass_euclidean Q hr hC hs) hStationary
theorem curveData_gnomonic [IsAlgClosed K] (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4)
    (hunit : ∀ p ∈ Q, ‖p‖ = 1) (hchart : ∀ p ∈ Q, (R p) 0 ≠ 0)
    {r C : ℕ} (hr : 1 ≤ r) (hC : 3 ≤ C) (hs : distinctDistances Q ≤ r^2)
    (hStationary : StationaryBound K C) :
    RadialLine.CurveData (Q.image (fun p => siteK K (R p))) r C curveDegree onCurve onCone
      (fun i => curveDegree i ≤ 1) :=
  RadialIdeals.curveData _ r C (fun I hI => have := hI; Affine.exists_hasDegree_of_prime I)
    (hmass_gnomonic Q R hunit hchart hr hC hs) hStationary
end Erdos1083.RadialMetricInputs
end File_RadialMetricInputs

section File_PhysicalPlaneCaps
/-  # Affine hyperplanes on genuine Euclidean and gnomonic data -/
namespace Erdos1083.PhysicalPlaneCaps
open Finset SphericalCoordinates
open scoped RealInnerProductSpace
def val {n : ℕ} {k : Type*} [Field k] (w : Fin (n+1) → k) (z : Fin n → k) : k :=
  w 0 + ∑ j, w j.succ * z j
open Classical in
def Cap {X k : Type*} [Field k] {n : ℕ} (P : Finset X) (z : X → Fin n → k) (b : ℕ) : Prop :=
  ∀ w : Fin (n+1) → k, w ≠ 0 → (P.filter fun p => val w (z p) = 0).card ≤ b
private theorem inner_coord {n : ℕ} (w : V n) (p : E n) :
    ⟪WithLp.toLp 2 w,p⟫ = ∑ j, w j * p j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
private theorem normal_rank {d : ℕ} {v : E (d+1)} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ ≤ d := by
  have he := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv,finrank_euclideanSpace_fin] at he
  omega
theorem euclidean {d : ℕ} (h : DimensionCap.Euclidean d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset (E (d+1)), Cap P (fun p => p.ofLp)
      ⌊C * ((distinctDistances P : ℝ)+1)^((d:ℝ)/2+ε)⌋₊ := by
  classical
  obtain ⟨C,hC,hbound⟩ := h.flat_bounds (E:=E (d+1)) hε
  refine ⟨C,hC,?_⟩
  intro P w hw
  let Q := P.filter fun p => val w p.ofLp = 0
  change Q.card ≤ _
  obtain hQ | hQ := Q.eq_empty_or_nonempty
  · simp [hQ]
  obtain ⟨a,ha⟩ := hQ
  let v : E (d+1) := WithLp.toLp 2 (fun j => w j.succ)
  have eva (x : E (d+1)) : val w x.ofLp = w 0 + ⟪v,x⟫ := by rw [val,inner_coord]
  have ha' := (mem_filter.mp ha).2
  change val w a.ofLp = 0 at ha'
  rw [eva] at ha'
  have hv : v ≠ 0 := by
    intro hz
    apply hw
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [hz] using ha'
    · exact congrArg (fun x : E (d+1) => x i) hz
  apply Nat.le_floor
  apply hbound P Q (filter_subset _ _) a (ℝ ∙ v)ᗮ (normal_rank hv)
  intro x hx
  have hx' := (mem_filter.mp hx).2
  change val w x.ofLp = 0 at hx'
  rw [eva] at hx'
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right]
  linarith
theorem spherical {d : ℕ} (h : DimensionCap.Spherical d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : Frame (d+1)) (P : Finset (E ((d+1)+1))),
      (∀ p∈P, ‖p‖=1) → (∀ p∈P, R p 0 ≠ 0) → Cap P (site R)
        ⌊C * ((distinctDistances P : ℝ)+1)^((d:ℝ)/2+ε)⌋₊ := by
  classical
  obtain ⟨C,hC,hbound⟩ := h.flat_bounds (E:=E ((d+1)+1)) hε
  refine ⟨C,hC,?_⟩
  intro R P hu hchart w hw
  let Q := P.filter fun p => val w (site R p) = 0
  let v : E ((d+1)+1) := R.symm (WithLp.toLp 2 w)
  have hvR : R v = WithLp.toLp 2 w := R.apply_symm_apply _
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hvR
    exact hw (congrArg WithLp.ofLp hvR.symm)
  apply Nat.le_floor
  apply hbound P Q (filter_subset _ _) 0 0 1 (ℝ ∙ v)ᗮ (normal_rank hv)
  · intro x hx
    obtain ⟨hxP,hxv⟩ := mem_filter.mp hx
    rw [sub_zero,Submodule.mem_orthogonal_singleton_iff_inner_right]
    have he := eval_patchDot R v x (hchart x hxP)
    simp only [patchDot,map_add,MvPolynomial.eval_C,map_sum,map_mul,MvPolynomial.eval_X,hvR] at he
    change val w (site R x) = _ at he
    rw [hxv] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (hchart x hxP))
  · intro x hx
    simpa only [dist_zero_right] using hu x (mem_filter.mp hx).1
variable {X k : Type*} [Field k] {n b : ℕ} {P : Finset X} {z : X → Fin n → k}
theorem Cap.over (h : Cap P z b) (F : Type*) [Field F] [Algebra k F] :
    Cap P (fun p j => algebraMap k F (z p j)) b := by
  classical
  intro w hw
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by contrapose! hw; exact funext hw
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hi
  refine (card_le_card (t:=P.filter fun p => val (φ ∘ w) (z p) = 0) ?_).trans
    (h (φ ∘ w) (fun hz => hφ (congrFun hz i)))
  intro p hp
  obtain ⟨hpP,he⟩ := mem_filter.mp hp
  apply mem_filter.mpr ⟨hpP,?_⟩
  have he' := congrArg φ he
  change φ (w 0 + ∑ j, w j.succ * algebraMap k F (z p j)) = φ 0 at he'
  simp only [map_add,map_sum,map_zero] at he'
  convert he' using 2
  unfold val
  apply congrArg (φ (w 0) + ·)
  apply sum_congr rfl; intro j _
  change φ (w j.succ) * z p j = _
  rw [mul_comm (w _), ←Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
open Classical in
theorem Cap.centered (h : Cap P z b) (a v : Fin n → k) (hv : v ≠ 0) :
    (P.filter fun x => (∑ i, v i*(z x-a) i) = 0).card ≤ b := by
  let w := Fin.cons (α:=fun _ : Fin (n+1) => k) (-(∑ i, v i * a i)) v
  have hw : w ≠ 0 := by intro he; apply hv; ext i; exact congrFun he i.succ
  apply (card_le_card (t:=P.filter fun x => val w (z x) = 0) ?_).trans (h w hw)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  simpa only [val,w,Fin.cons_zero,Fin.cons_succ,neg_add_eq_sub,Pi.sub_apply,
    mul_sub,Finset.sum_sub_distrib] using he
end Erdos1083.PhysicalPlaneCaps
end File_PhysicalPlaneCaps

section File_StationarySecant
/-  # Algebraic stationary-secants in dimension three -/
namespace Erdos1083.StationarySecant
open MvPolynomial Matrix
open scoped Matrix
abbrev V (K : Type*) := Fin 3 → K
abbrev P (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K
section Linear
variable {K : Type*} [CommRing K]
theorem polarization (a b c v : V K) :
    (c ⬝ᵥ a ⨯₃ b) • v = (c ⬝ᵥ v) • (a ⨯₃ b) +
      (a ⬝ᵥ v) • (b ⨯₃ c) + (b ⬝ᵥ v) • (c ⨯₃ a) := by
  ext i
  fin_cases i <;> simp [vec3_dotProduct, cross_apply, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail] <;> ring
end Linear
section Algebra
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
noncomputable def grad (f : P k) (p : V K) : V K := fun i => aeval p (pderiv i f)
theorem derive_aeval {σ : Type*} [Fintype σ] (D : Derivation k K K)
    (f : MvPolynomial σ k) (y : σ → K) :
    D (aeval y f) = ∑ i, aeval y (pderiv i f) * D (y i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j h =>
    simp only [map_mul, aeval_X, D.leibniz, smul_eq_mul, h, pderiv_mul, map_add,
      pderiv_X, add_mul, Finset.sum_add_distrib]
    simp only [Pi.single_apply, apply_ite, map_one, map_zero, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro i hi; ring
noncomputable def test (f g : P k) (p u : V K) : P K :=
  let A : V (P K) := fun i => MvPolynomial.map (algebraMap k K) (pderiv i f)
  let B : V (P K) := fun i => MvPolynomial.map (algebraMap k K) (pderiv i g)
  let C₁ : V (P K) := fun i => MvPolynomial.C (u i)
  let C₂ : V (P K) := fun i => X i - MvPolynomial.C (p i)
  (C₁ ⨯₃ C₂) ⬝ᵥ A ⨯₃ B
@[simp] theorem eval_test (f g : P k) (p u y : V K) :
    eval y (test f g p u) = (u ⨯₃ (y-p)) ⬝ᵥ grad f y ⨯₃ grad g y := by
  simp [test, cross_apply, grad, eval_map, aeval_def]
theorem eval_test_zero_of_stationary (f g : P k) (p u y v : V K)
    (hf : grad f y ⬝ᵥ v = 0) (hg : grad g y ⬝ᵥ v = 0)
    (hv : v ≠ 0) (hstat : (u ⨯₃ (y-p)) ⬝ᵥ v = 0) : eval y (test f g p u) = 0 := by
  rw [eval_test]
  have h := polarization (grad f y) (grad g y) (u ⨯₃ (y-p)) v
  simp only [hstat, hf, hg, zero_smul, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_right hv
theorem stationary_of_collinear (D : Derivation k K K) (x a : V K) (r : K)
    (ha : ∀ i, D (a i) = 0) :
    let y := a + r • (x-a)
    ((fun i => D (x i)) ⨯₃ (y-x)) ⬝ᵥ (fun i => D (y i)) = 0 := by
  let y := a + r • (x-a)
  change ((fun i => D (x i)) ⨯₃ (y-x)) ⬝ᵥ (fun i => D (y i)) = 0
  have hline : y - x = (r-1) • (x - a) := by ext i; dsimp [y]; ring
  have hvel : (fun i => D (y i)) = r • (fun i => D (x i)) + D r • (x - a) := by
    ext i
    simp [y, D.leibniz, ha, mul_comm]
  rw [hline, hvel, map_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (_ ⨯₃ _) (fun i => D (x i)), dot_self_cross,
    dotProduct_comm (_ ⨯₃ _) (x - a), dot_cross_self]
  simp
theorem eval_test_zero_of_collinear (D : Derivation k K K) (f g : P k)
    (x a y : V K) (ha : ∀ i, D (a i) = 0) (r : K) (hy : y = a + r • (x-a))
    (hf : aeval y f = 0) (hg : aeval y g = 0) (hmove : (fun i => D (y i)) ≠ 0) :
    eval y (test f g x (fun i => D (x i))) = 0 := by
  refine eval_test_zero_of_stationary f g _ _ _ _ ?_ ?_ hmove ?_
  · change (∑ i, aeval y (pderiv i f) * D (y i)) = 0
    rw [← derive_aeval, hf, map_zero]
  · change (∑ i, aeval y (pderiv i g) * D (y i)) = 0
    rw [← derive_aeval, hg, map_zero]
  · subst y
    apply stationary_of_collinear _ _ _ _ ha
lemma totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) (i : σ) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have h := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.sum_add_index'] at hh
  · simp at hh
    omega
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl
lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  exact Finset.sup_mono (support_map_subset _ _)
private lemma cross_degree {a b : V (P K)} {e f : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ e) (hb : ∀ i, (b i).totalDegree ≤ f) :
    ∀ i, ((a ⨯₃ b) i).totalDegree ≤ e+f := by
  have h i j := (totalDegree_mul (a i) (b j)).trans (Nat.add_le_add (ha i) (hb j))
  intro i; fin_cases i <;> apply (totalDegree_sub _ _).trans (max_le (h _ _) (h _ _))
private lemma dot_degree {a b : V (P K)} {e f : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ e) (hb : ∀ i, (b i).totalDegree ≤ f) :
    (a ⬝ᵥ b).totalDegree ≤ e+f := by
  apply totalDegree_finsetSum_le; intro i _hi
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (ha i) (hb i))
theorem degree_test (f g : P k) (p u : V K) {h : ℕ} (hh : 0 < h)
    (hf : f.totalDegree ≤ h) (hg : g.totalDegree ≤ h) :
    (test f g p u).totalDegree ≤ 2*h-1 := by
  unfold test
  have h₁ (i : Fin 3) : (C (σ := Fin 3) (u i)).totalDegree ≤ 0 := (totalDegree_C _).le
  have h₂ (i : Fin 3) : (X i-C (p i)).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  have h₃ (i : Fin 3) : (MvPolynomial.map (algebraMap k K) (pderiv i f)).totalDegree ≤ h-1 :=
    (totalDegree_map_le _ _).trans ((totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right hf 1))
  have h₄ (i : Fin 3) : (MvPolynomial.map (algebraMap k K) (pderiv i g)).totalDegree ≤ h-1 :=
    (totalDegree_map_le _ _).trans ((totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right hg 1))
  exact (dot_degree (cross_degree h₁ h₂) (cross_degree h₃ h₄)).trans (by omega)
def liftV (K : Type*) [Field K] [Algebra k K] (v : V k) : V K := fun i => algebraMap k K (v i)
@[simp] lemma liftV_dot (u v : V k) : liftV K u ⬝ᵥ liftV K v = algebraMap k K (u ⬝ᵥ v) := by
  simp [liftV, dotProduct]
@[simp] lemma liftV_eq_zero (u : V k) : liftV K u = 0 ↔ u = 0 := by
  simp [liftV, funext_iff]
private lemma mul_of_cross_zero {F : Type*} [Field F] {u v : V F} (hu : u ≠ 0)
    (h : u ⨯₃ v = 0) : ∃ c : F, c • u = v := by
  by_contra! hc
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' hu).mpr hc)) h
private lemma exists_perp (u : V k) : ∃ n : V k, n ≠ 0 ∧ n ⬝ᵥ u = 0 := by
  by_cases h : u 0 = 0
  · exact ⟨![1,0,0], fun he => one_ne_zero (congrFun he 0), by simp [h, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨![-u 1, u 0, 0], fun he => h (congrFun he 1), by
      simp [Matrix.vecHead, Matrix.vecTail]; ring⟩
def NoPlane (p u : V k) (y : V K) : Prop :=
  ∀ n : V k, n ≠ 0 → n ⬝ᵥ u = 0 → liftV K n ⬝ᵥ (y-liftV K p) ≠ 0
theorem skew_of_noPlane (D : Derivation k K K)
    (hconst : ∀ c : K, D c = 0 → ∃ d : k, algebraMap k K d = c)
    (p u : V k) (y : V K) (hu : u ≠ 0) (hp : NoPlane p u y) :
    (liftV K u ⨯₃ (y-liftV K p)) ⬝ᵥ (fun i => D (y i)) ≠ 0 := by
  let U := liftV K u
  let z := y-liftV K p
  let R := U ⨯₃ z
  let v : V K := fun i => D (y i)
  change R ⬝ᵥ v ≠ 0
  have hU : U ≠ 0 := fun h => hu ((liftV_eq_zero u).mp h)
  have hR : R ≠ 0 := by
    intro hh
    obtain ⟨t,ht⟩ := mul_of_cross_zero hU hh
    obtain ⟨n,hn,hnu⟩ := exists_perp u
    apply hp n hn hnu
    change liftV K n ⬝ᵥ z = 0
    rw [← ht, dotProduct_smul]
    simp [U, hnu]
  intro hs
  have hDU : ∀ i, D (U i) = 0 := fun i => D.map_algebraMap _
  have hDz (i) : D (z i) = v i := by simp [z, liftV, v]
  have hDR : (fun i => D (R i)) = U ⨯₃ v := by
    ext i
    fin_cases i <;> simp [R, cross_apply, D.leibniz, hDU, hDz]
  have hr : R ⨯₃ (fun i => D (R i)) = 0 := by
    rw [hDR, cross_cross_eq_smul_sub_smul', hs, zero_smul]
    simp [R]
  obtain ⟨c,hc⟩ := mul_of_cross_zero hR hr
  have hder (i) : D (R i) = c * R i := (congrFun hc i).symm
  obtain ⟨j,hj⟩ : ∃ j, R j ≠ 0 := by simpa [funext_iff] using hR
  have hrats (i) : ∃ d : k, algebraMap k K d = R i / R j := by
    apply hconst
    rw [D.leibniz_div, hder, hder]
    simp [smul_eq_mul, mul_left_comm (R j) c, mul_left_comm (R i) c, mul_comm (R i) (R j)]
  choose n hn using hrats
  have hn' : n ≠ 0 := by
    intro h
    have := hn j
    simp [h, hj] at this
  have hrep : R = R j • liftV K n := by
    ext i
    change R i = R j * algebraMap k K (n i)
    rw [hn]; field_simp
  have perpU : n ⬝ᵥ u = 0 := by
    have hp' : U ⬝ᵥ R = 0 := dot_self_cross _ _
    rw [hrep, dotProduct_smul] at hp'
    have hl := (smul_eq_zero.mp hp').resolve_left hj
    simp [U] at hl
    rwa [dotProduct_comm]
  apply hp n hn' perpU
  change liftV K n ⬝ᵥ z = 0
  have hz : z ⬝ᵥ R = 0 := dot_cross_self _ _
  rw [hrep, dotProduct_smul] at hz
  rw [dotProduct_comm]
  exact (smul_eq_zero.mp hz).resolve_left hj
theorem normal_cross_ne_zero {b c : V k} (hbc : b ≠ c) (y n m : V K)
    (D : Derivation k K K) (hconst : ∀ t : K, D t = 0 → ∃ d : k, algebraMap k K d = t)
    (hp : NoPlane b (c-b) y) (hn : n ≠ 0) (hm : m ≠ 0)
    (hb : n ⬝ᵥ (y-liftV K b) = 0) (hc : m ⬝ᵥ (y-liftV K c) = 0)
    (ht : n ⬝ᵥ (fun i => D (y i)) = 0) : n ⨯₃ m ≠ 0 := by
  let v : V K := fun i => D (y i)
  let z := y-liftV K b
  let u := liftV K (c-b)
  have hskew := skew_of_noPlane D hconst b (c-b) y (sub_ne_zero.mpr hbc.symm) hp
  change (u ⨯₃ z) ⬝ᵥ v ≠ 0 at hskew
  intro hnm
  obtain ⟨t,htm⟩ := mul_of_cross_zero hn hnm
  have ht' : t ≠ 0 := by intro h; exact hm (htm.symm.trans (by simp [h]))
  have hnu : n ⬝ᵥ u = 0 := by
    rw [← htm, smul_dotProduct] at hc
    have hc' := (smul_eq_zero.mp hc).resolve_left ht'
    have : u = (y-liftV K b) - (y-liftV K c) := by ext i; simp [u, liftV]
    rw [this, dotProduct_sub, hb, hc', sub_zero]
  have h := polarization u z v n
  rw [dotProduct_comm v n,ht, dotProduct_comm u n,hnu, dotProduct_comm z n,hb] at h
  simp only [zero_smul, add_zero] at h
  rw [dotProduct_comm] at h
  exact hskew ((smul_eq_zero.mp h).resolve_right hn)
section ScalarExtension
variable {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
theorem aeval_test (f g : P k) (p u : V K) (y : V L) :
    aeval y (test f g p u) = (liftV L u ⨯₃ (y-liftV L p)) ⬝ᵥ grad f y ⨯₃ grad g y := by
  have hm (F : P k) : aeval y (MvPolynomial.map (algebraMap k K) F) = aeval y F := by
    induction F using MvPolynomial.induction_on with
    | C r => simp [← IsScalarTower.algebraMap_apply k K L]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i h => simp only [map_mul, h, map_X, aeval_X]
  simp [test, cross_apply, grad, liftV, hm]
end ScalarExtension
noncomputable def centered (a : V k) (f : P k) : P k := aeval (fun i => X i - C (a i)) f
@[simp] lemma aeval_centered (a : V k) (f : P k) (y : V K) :
    aeval y (centered a f) = aeval (y-liftV K a) f := by
  rw [centered, comp_aeval_apply]
  congr 1
  ext i; simp [liftV]
@[simp] lemma pderiv_centered (a : V k) (f : P k) (i) :
    pderiv i (centered a f) = centered a (pderiv i f) := by
  classical
  unfold centered
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j h =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, h, map_sub, pderiv_C, sub_zero, pderiv_X]
    by_cases hij : j = i <;> simp [hij]
@[simp] lemma grad_centered (a : V k) (f : P k) (y : V K) :
    grad (centered a f) y = grad f (y-liftV K a) := by ext i; simp [grad]
theorem normal_radial (a : V k) (y : V K) {f : P k} {h : ℕ} (fhom : f.IsHomogeneous h)
    (hy : aeval y (centered a f) = 0) : grad (centered a f) y ⬝ᵥ (y-liftV K a) = 0 := by
  rw [grad_centered, dotProduct_comm]
  have he := congrArg (aeval (y-liftV K a)) fhom.sum_X_mul_pderiv
  simpa [dotProduct, grad, aeval_centered a f y ▸ hy] using he
theorem normal_ne_zero_of_minimal [CharZero k] {a : V k} {y : V K} {f : P k} {h : ℕ}
    (hh : 0 < h) (hf : f ≠ 0) (fhom : f.IsHomogeneous h)
    (hmin : ∀ g : P k, g.IsHomogeneous (h-1) → aeval (y-liftV K a) g = 0 → g = 0) :
    grad (centered a f) y ≠ 0 := by
  rw [grad_centered]
  intro hgrad
  have H (i : Fin 3) : pderiv i f = 0 := hmin _ fhom.pderiv (congrFun hgrad i)
  have hsm := fhom.sum_X_mul_pderiv
  simp [H, nsmul_eq_mul, hh.ne', hf] at hsm
theorem degree_centered (a : V k) (f : P k) : (centered a f).totalDegree ≤ f.totalDegree := by
  classical
  unfold centered
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  change (C _ * ∏ i ∈ m.support, (X i-C (a i)) ^ m i).totalDegree ≤ _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hh : (X i-C (a i)).totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans (totalDegree_X i).le
  simpa using Nat.mul_le_mul_left (m i) hh
theorem constant_direction (D : Derivation k K K)
    (hconst : ∀ c : K, D c = 0 → ∃ d : k, algebraMap k K d = c)
    (R : V K) (hR : R ≠ 0) (hcross : R ⨯₃ (fun i => D (R i)) = 0) :
    ∃ n : V k, ∃ t : K, R = t • liftV K n := by
  obtain ⟨c,hc⟩ := mul_of_cross_zero hR hcross
  have hder (i) : D (R i) = c * R i := (congrFun hc i).symm
  obtain ⟨j,hj⟩ : ∃ j, R j ≠ 0 := by simpa [funext_iff] using hR
  have hrats (i) : ∃ d : k, algebraMap k K d = R i / R j := by
    apply hconst
    rw [D.leibniz_div, hder, hder]
    simp [smul_eq_mul, mul_left_comm (R j) c, mul_left_comm (R i) c, mul_comm (R i) (R j)]
  choose n hn using hrats
  refine ⟨n, R j, ?_⟩
  ext i; change R i = R j * algebraMap k K (n i)
  rw [hn]; field_simp
theorem nonradial_of_noLine (D : Derivation k K K)
    (hconst : ∀ c : K, D c = 0 → ∃ d : k, algebraMap k K d = c)
    (a : V k) (x : V K) (h : ∀ n : V k, ∀ t : K, x-liftV K a ≠ t • liftV K n) :
    (x-liftV K a) ⨯₃ (fun i => D (x i)) ≠ 0 := by
  have hR : x-liftV K a ≠ 0 := by simpa using h 0 0
  intro hc
  have hid : (fun i => D ((x-liftV K a) i)) = (fun i => D (x i)) := by ext i; simp [liftV]
  obtain ⟨n,t,ht⟩ := constant_direction D hconst (x-liftV K a) hR (hid ▸ hc)
  exact h _ _ ht
theorem moving_of_nonradial (D : Derivation k K K) (a : V k) (x y : V K) (r : K)
    (hr : r ≠ 0) (hy : y = liftV K a + r • (x-liftV K a))
    (h : (x-liftV K a) ⨯₃ (fun i => D (x i)) ≠ 0) : (fun i => D (y i)) ≠ 0 := by
  let z := x-liftV K a
  let v : V K := fun i => D (x i)
  have hder : (fun i => D (y i)) = r • v + D r • z := by
    subst y; ext i; simp [v,z,liftV,D.leibniz,mul_comm]
  intro hn
  have hh : z ⨯₃ (fun i => D (y i)) = 0 := by rw [hn, map_zero]
  rw [hder, map_add, map_smul, map_smul, cross_self, smul_zero, add_zero] at hh
  exact (smul_ne_zero hr h) hh
theorem no_common_sheet {a b x y : V K} {r s : K} (h : (x-a) ⨯₃ (x-b) ≠ 0)
    (hy : y ≠ x) (ha : y = a + r • (x-a)) (hb : y = b + s • (x-b)) : False := by
  have hr : y-x = (r-1) • (x-a) := by rw [ha]; module
  have hs : y-x = (s-1) • (x-b) := by rw [hb]; module
  have h1 : s-1 ≠ 0 := by intro hh; exact hy ((sub_eq_zero.mp (by simpa [hh] using hs : y-x=0)))
  have hh := congrArg ((crossProduct (x-a) : V K →ₗ[K] V K)) (hr.symm.trans hs)
  simp only [map_smul, cross_self, smul_zero] at hh
  exact (smul_ne_zero h1 h) hh.symm
theorem pairwiseDisjoint_sheets (A : Finset (V k)) (Y : V k → Finset (V K)) (x : V K)
    (hgen : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (x-liftV K a) ⨯₃ (x-liftV K b) ≠ 0)
    (hy : ∀ a ∈ A, ∀ y ∈ Y a, y ≠ x ∧ ∃ r : K, y = liftV K a + r • (x-liftV K a)) :
    (A : Set (V k)).PairwiseDisjoint Y := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro y hya hyb
  obtain ⟨hn,r,hr⟩ := hy a ha y hya
  obtain ⟨_,s,hs⟩ := hy b hb y hyb
  exact no_common_sheet (hgen a ha b hb hab) hn hr hs
def RootBound {L : Type*} [Field L] [Algebra K L] (gen : V L) (e : ℕ) : Prop :=
  ∀ (F : P K) (W : Finset (V K)), aeval gen F ≠ 0 →
    (∀ w ∈ W, (∀ G : P K, aeval gen G = 0 → eval w G = 0) ∧ eval w F = 0) →
    W.card ≤ F.totalDegree * e
theorem secant_sheet_budget {L : Type*} [Field L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] {e h : ℕ} (hh : 0 < h) (gen : V L) (hroot : RootBound (K := K) gen e)
    (D : Derivation k K K) (f g : P k) (hf : f.totalDegree ≤ h) (hg : g.totalDegree ≤ h)
    (x : V K) (v : V L) (hfg : aeval gen f = 0 ∧ aeval gen g = 0)
    (hfv : grad f gen ⬝ᵥ v = 0) (hgv : grad g gen ⬝ᵥ v = 0)
    (hn : grad f gen ⨯₃ grad g gen ≠ 0)
    (hskew : (liftV L (fun i => D (x i)) ⨯₃ (gen-liftV L x)) ⬝ᵥ v ≠ 0)
    (A : Finset (V k)) (Y : V k → Finset (V K))
    (hmove : ∀ a ∈ A, (x-liftV K a) ⨯₃ (fun i => D (x i)) ≠ 0)
    (hgen : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (x-liftV K a) ⨯₃ (x-liftV K b) ≠ 0)
    (hspec : ∀ a ∈ A, ∀ y ∈ Y a, ∀ G : P K, aeval gen G = 0 → eval y G = 0)
    (hray : ∀ a ∈ A, ∀ y ∈ Y a, y ≠ x ∧ ∃ r : K, r ≠ 0 ∧ y = liftV K a + r • (x-liftV K a)) :
    ∑ a ∈ A, (Y a).card ≤ (2*h-1)*e := by
  classical
  let J := test f g x (fun i => D (x i))
  have hJ : aeval gen J ≠ 0 := by
    rw [show J = test f g x (fun i => D (x i)) from rfl, aeval_test]
    let Cc := liftV L (fun i => D (x i)) ⨯₃ (gen-liftV L x)
    have hw := polarization (grad f gen) (grad g gen) Cc v
    simp only [hfv,hgv,zero_smul,add_zero] at hw
    intro hz
    rw [show Cc ⬝ᵥ grad f gen ⨯₃ grad g gen = 0 from hz, zero_smul] at hw
    exact (smul_ne_zero hskew hn) hw.symm
  have hbase (F : P k) : aeval gen (MvPolynomial.map (algebraMap k K) F) = aeval gen F := by
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, ← IsScalarTower.algebraMap_eq, ← aeval_eq_eval₂Hom]
  have hd := pairwiseDisjoint_sheets A Y x hgen fun a ha y hy => by
    obtain ⟨h,r,_,hr⟩ := hray a ha y hy; exact ⟨h,r,hr⟩
  rw [← Finset.card_biUnion hd]
  apply le_trans (hroot J (A.biUnion Y) hJ ?_) (Nat.mul_le_mul_right e (degree_test f g x _ hh hf hg))
  intro y hy
  obtain ⟨a,ha,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨_,r,hr,hray⟩ := hray a ha y hy
  have heval (F : P k) (hF : aeval gen F = 0) : aeval y F = 0 := by
    have := hspec a ha y hy (MvPolynomial.map (algebraMap k K) F) ((hbase F).trans hF)
    simpa [eval_map, aeval_def] using this
  refine ⟨hspec a ha y hy, ?_⟩
  exact eval_test_zero_of_collinear D f g x (liftV K a) y (fun i => D.map_algebraMap _) r hray
    (heval f hfg.1) (heval g hfg.2) (moving_of_nonradial D a x y r hr hray (hmove a ha))
theorem discard_one_small {ι : Type*} (A : Finset ι) (d : ι → ℕ) (e h : ℕ)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(d a + d b)) :
    ∃ A' ⊆ A, A.card ≤ A'.card+1 ∧ ∀ a ∈ A', e ≤ 2*h*d a := by
  classical
  by_cases he : ∃ a ∈ A, 2*h*d a < e
  · obtain ⟨a,ha,hl⟩ := he
    refine ⟨A.erase a, Finset.erase_subset _ _, (Finset.card_erase_add_one ha).ge, ?_⟩
    intro b hb
    obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
    have hp := hpair a ha b hb hba.symm
    nlinarith
  · exact ⟨A, le_rfl, by omega, fun a ha => Nat.le_of_not_gt fun h => he ⟨a,ha,h⟩⟩
theorem card_vertices_of_sheets {ι : Type*} (A : Finset ι) (d : ι → ℕ) (e h : ℕ)
    (he : 0 < e) (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(d a + d b))
    (hsum : ∑ a ∈ A, d a ≤ (2*h-1)*e) : A.card ≤ 1 + 2*h*(2*h-1) := by
  classical
  obtain ⟨B,hBA,hcard,hB⟩ := discard_one_small A d e h hpair
  have hh : B.card*e ≤ (2*h*(2*h-1))*e := by
    calc
      _ = ∑ a ∈ B, e := by simp
      _ ≤ ∑ a ∈ B, 2*h*d a := Finset.sum_le_sum hB
      _ = 2*h*(∑ a ∈ B, d a) := (Finset.mul_sum ..).symm
      _ ≤ 2*h*(∑ a ∈ A, d a) := by gcongr
      _ ≤ 2*h*((2*h-1)*e) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have := (mul_le_mul_iff_left₀ he).mp hh
  omega
theorem card_vertices_of_other_sheets {ι : Type*} (A : Finset ι) (d : ι → ℕ) (e h : ℕ)
    (he : 0 < e) (heh : 4*h ≤ e) (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(d a + d b))
    (hsum : ∑ a ∈ A, (d a - 1) ≤ (2*h-1)*e) : A.card ≤ 1 + 4*h*(2*h-1) := by
  classical
  obtain ⟨B,hBA,hcard,hB⟩ := discard_one_small A d e h hpair
  have hB' (a) (ha : a ∈ B) : e ≤ 4*h*(d a-1) := by
    have := hB a ha
    cases hd : d a with
    | zero => simp [hd] at this; omega
    | succ n => simp only [Nat.add_one_sub_one]; rw [hd] at this; nlinarith
  have hh : B.card*e ≤ (4*h*(2*h-1))*e := by
    calc
      _ = ∑ a ∈ B, e := by simp
      _ ≤ ∑ a ∈ B, 4*h*(d a-1) := Finset.sum_le_sum hB'
      _ = 4*h*(∑ a ∈ B, (d a-1)) := (Finset.mul_sum ..).symm
      _ ≤ 4*h*(∑ a ∈ A, (d a-1)) := by gcongr
      _ ≤ 4*h*((2*h-1)*e) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have := (mul_le_mul_iff_left₀ he).mp hh
  omega
end Algebra
end Erdos1083.StationarySecant
end File_StationarySecant

section File_CurveGeneric
/-  # The scalar extension of a generically presented affine curve -/
noncomputable section
namespace Erdos1083.CurveGeneric
open MvPolynomial Module StationarySecant
variable (k K : Type*) {E : Type*} [Field k] [Field K] [Field E] [Algebra k E] [Algebra k K]
abbrev baseIdeal (y : V E) : Ideal (P k) := RingHom.ker (aeval (R := k) y)
def extendedIdeal (y : V E) : Ideal (P K) := (baseIdeal k y).map (BaseChange.newCoeffs K)
instance extendedIdeal_isPrime [IsAlgClosed k] (y : V E) : (extendedIdeal k K y).IsPrime := by
  let : (baseIdeal k y).IsPrime := RingHom.ker_isPrime _
  exact BaseChange.extension_prime (E := K) (baseIdeal k y)
abbrev CoordRing (y : V E) := P K ⧸ extendedIdeal k K y
abbrev FuncField (y : V E) := FractionRing (CoordRing k K y)
def generic (y : V E) : V (FuncField k K y) := fun i =>
  algebraMap (CoordRing k K y) _ (Ideal.Quotient.mk (extendedIdeal k K y) (X i))
theorem aeval_generic (y : V E) (p : P K) :
    aeval (generic k K y) p = algebraMap (CoordRing k K y) _ (Ideal.Quotient.mk _ p) := by
  let φ := (IsScalarTower.toAlgHom K (CoordRing k K y) (FuncField k K y)).comp
    (Ideal.Quotient.mkₐ K (extendedIdeal k K y))
  have h : aeval (generic k K y) = φ := by ext i; rw [aeval_X]; rfl
  exact DFunLike.congr_fun h p
@[simp] theorem generic_ker (y : V E) :
    RingHom.ker (aeval (R := K) (generic k K y)) = extendedIdeal k K y := by
  ext p
  rw [RingHom.mem_ker, aeval_generic, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]
theorem independent_evals {ι : Type*} [Fintype ι] (y : V E) (q : ι → P k)
    (h : LinearIndependent k (fun i => aeval y (q i))) :
    LinearIndependent K (fun i => aeval (R := K) (generic k K y) (BaseChange.newCoeffs K (q i))) := by
  let φ := Ideal.Quotient.liftₐ (baseIdeal k y) (aeval y) (fun _ h => h)
  have hq : LinearIndependent k (fun i => Ideal.Quotient.mkₐ k (baseIdeal k y) (q i)) :=
    LinearIndependent.of_comp φ.toLinearMap h
  have hK := BaseChange.independent_on_extension (E := K) q hq
  let ψ := IsScalarTower.toAlgHom K (CoordRing k K y) (FuncField k K y)
  simp_rw [aeval_generic]
  exact hK.map' ψ.toLinearMap (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective (CoordRing k K y) (FuncField k K y)))
theorem base_vanish_iff (y : V E) (f : P k) :
    aeval (generic k K y) f = 0 ↔ aeval y f = 0 := by
  rw [← aeval_map_algebraMap K]
  constructor
  · contrapose!
    intro hn
    have h := independent_evals k K y (fun _ : Unit => f)
      (linearIndependent_unique_iff.mpr hn)
    exact h.ne_zero ()
  · intro h
    change BaseChange.newCoeffs K f ∈ RingHom.ker (aeval (R := K) (generic k K y))
    rw [generic_ker]; exact Ideal.mem_map_of_mem _ h
theorem moving_of_noLine (a : V k) (y : V E)
    (h : ∀ n : V k, ∀ t : E, y - liftV E a ≠ t • liftV E n) :
    ∃ i, ∀ c : k, algebraMap k E c ≠ y i := by
  by_contra! hh
  choose v hv using hh
  apply h (v-a) 1
  ext i
  simp [liftV,hv]
theorem adjoin_generic_eq_top [IsAlgClosed k] (y : V E) :
    IntermediateField.adjoin K (Set.range (generic k K y)) = ⊤ := by
  let F := IntermediateField.adjoin K (Set.range (generic k K y))
  have hr (r : CoordRing k K y) : algebraMap (CoordRing k K y) (FuncField k K y) r ∈ F := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← aeval_generic]
    have hle : Algebra.adjoin K (Set.range (generic k K y)) ≤ F.toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
    apply hle; rw [← aeval_range]; exact ⟨p, rfl⟩
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (CoordRing k K y) z
  exact F.div_mem (hr a) (hr b)
variable [IsAlgClosed k]
theorem independent_translates (y : V E) (a : V k)
    (h : LinearIndependent k (y - liftV E a)) :
    LinearIndependent K (generic k K y - liftV (FuncField k K y) (liftV K a)) := by
  let q : Fin 3 → P k := fun i => X i - C (a i)
  have hq : LinearIndependent k (fun i => aeval y (q i)) := by simpa [q, liftV, Pi.sub_def] using h
  have he := independent_evals k K y q hq
  simpa [BaseChange.newCoeffs, q, liftV, Pi.sub_def] using he
omit [IsAlgClosed k] in
theorem specializes (y : V E) (z : V K) (hz : baseIdeal k y ≤ RingHom.ker (aeval (R := k) z))
    (G : P K) (hG : aeval (generic k K y) G = 0) : eval z G = 0 := by
  have hsub : extendedIdeal k K y ≤ RingHom.ker (eval z) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change eval z (MvPolynomial.map (algebraMap k K) p) = 0
    rw [← eval₂_eq_eval_map]; exact hz hp
  apply hsub
  rw [← generic_ker]; exact hG
omit [IsAlgClosed k] in
theorem generic_finrank (y : V E) (n : ℕ) :
    finrank K ((restrictTotalDegree (Fin 3) K n).map (aeval (R := K) (generic k K y)).toLinearMap) =
      finrank k (BaseChange.filt (baseIdeal k y) n) := by
  rw [← BezoutCut.hilb_ker_eq, generic_ker]
  exact BaseChange.finrank_filt_extension (E := K) _ _
theorem root_bound (y : V E) {e : ℕ}
    (hcurve : ∀ n, finrank k (BaseChange.filt (baseIdeal k y) n) ≤ e * (n+1)) :
    RootBound (K := K) (generic k K y) e := by
  intro F W hF hz
  exact BezoutCut.card_curve_zeros (aeval (R := K) (generic k K y)) W (fun w hw => (hz w hw).1)
    (fun n => (generic_finrank k K y n).trans_le (hcurve n)) F hF (fun w hw => (hz w hw).2)
section Growth
variable {σ ι : Type*} [Finite σ]
theorem subsingleton_of_hilbert_upper (J : Ideal (MvPolynomial σ K)) {e : ℕ}
    (hcurve : ∀ n, finrank K (BaseChange.filt J n) ≤ e * (n+1))
    {b : ι → MvPolynomial σ K ⧸ J} (hb : AlgebraicIndependent K b) : Subsingleton ι := by
  classical
  constructor
  intro i j
  by_contra hij
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (b i)
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (b j)
  let d := p.totalDegree + q.totalDegree
  let n := e * (d+1) + 1
  let m (r : Fin n × Fin n) := Finsupp.single i (r.1:ℕ) + Finsupp.single j (r.2:ℕ)
  have hmi : Function.Injective m := by
    intro r s h
    exact Prod.ext (Fin.ext (by simpa [m,hij] using DFunLike.congr_fun h i))
      (Fin.ext (by simpa [m,Ne.symm hij] using DFunLike.congr_fun h j))
  have hmon := ((basisMonomials ι K).linearIndependent.comp m hmi).map'
    (aeval (R := K) b).toLinearMap (LinearMap.ker_eq_bot.mpr hb)
  have he (r : Fin n × Fin n) : (basisMonomials ι K) (m r) = (X i)^(r.1:ℕ) * (X j)^(r.2:ℕ) := by
    rw [coe_basisMonomials, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  let v (r : Fin n × Fin n) := b i ^ (r.1:ℕ) * b j ^ (r.2:ℕ)
  have hli : LinearIndependent K v := by
    simpa only [Function.comp_def, he, AlgHom.toLinearMap_apply, map_mul, map_pow, aeval_X] using hmon
  let B := BaseChange.filt J (n*d)
  have hmem (r : Fin n × Fin n) : v r ∈ B := by
    refine ⟨p^(r.1:ℕ) * q^(r.2:ℕ), (mem_restrictTotalDegree ..).2 ?_, ?_⟩
    · calc
        _ ≤ _ := totalDegree_mul ..
        _ ≤ _ := Nat.add_le_add (totalDegree_pow ..) (totalDegree_pow ..)
        _ ≤ n*p.totalDegree + n*q.totalDegree := Nat.add_le_add (Nat.mul_le_mul_right _ r.1.isLt.le)
          (Nat.mul_le_mul_right _ r.2.isLt.le)
        _ = _ := (Nat.mul_add ..).symm
    · change Ideal.Quotient.mk J _ = _
      simp only [map_mul, map_pow, hp, hq, v]
  let w (r : Fin n × Fin n) : B := ⟨v r,hmem r⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp B.subtype hli
  have hle := hw.fintype_card_le_finrank.trans (hcurve (n*d))
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hlt : e * (n*d+1) < n*n := calc
    _ ≤ e * (n*d+n) := Nat.mul_le_mul_left e (by omega)
    _ = n * (e*(d+1)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by dsimp [n]; omega) hn
  exact hlt.not_ge hle
end Growth
variable [IsAlgClosed K]
open scoped Matrix
theorem generic_transcendental (y : V E) (i : Fin 3) (hmoving : ∀ c : k, algebraMap k E c ≠ y i) :
    Transcendental K (generic k K y i) := by
  let p : Fin 2 → P k := ![X i, 1]
  have h : LinearIndependent k (fun j => aeval y (p j)) := by
    apply linearIndependent_fin2.mpr
    simpa [p, Algebra.smul_def] using And.intro (one_ne_zero : (1:E) ≠ 0) hmoving
  have hn := (linearIndependent_fin2.mp (independent_evals k K y p h)).2
  intro halg
  have hm : generic k K y i ∈ algebraicClosure K (FuncField k K y) := mem_algebraicClosure_iff.mpr halg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K (FuncField k K y)),
    IntermediateField.mem_bot] at hm
  obtain ⟨c,hc⟩ := hm
  apply hn c
  simpa [p, BaseChange.newCoeffs, Algebra.smul_def] using hc
theorem generic_coordinate_basis (y : V E) {e : ℕ}
    (hcurve : ∀ n, finrank k (BaseChange.filt (baseIdeal k y) n) ≤ e * (n+1))
    (i : Fin 3) (hmoving : ∀ c : k, algebraMap k E c ≠ y i) :
    IsTranscendenceBasis K (fun _ : Unit => generic k K y i) := by
  let Q := CoordRing k K y
  let L := FuncField k K y
  let t : Q := Ideal.Quotient.mk (extendedIdeal k K y) (X i)
  have ht : Transcendental K t := fun h => generic_transcendental k K y i hmoving
    (IsAlgebraic.algHom (IsScalarTower.toAlgHom K Q L) h)
  have hbt : IsTranscendenceBasis K (fun _ : Unit => t) := by
    refine ⟨(algebraicIndependent_singleton_iff ()).2 ht,?_⟩
    intro s hs hin
    have : Subsingleton s := subsingleton_of_hilbert_upper K (extendedIdeal k K y)
      (fun n => (BaseChange.finrank_filt_extension (E := K) (baseIdeal k y) n).trans_le (hcurve n)) hs
    apply hin.antisymm
    intro z hz
    refine ⟨(), congrArg Subtype.val (Subsingleton.elim (⟨t,hin ⟨(),rfl⟩⟩ : s) ⟨z,hz⟩)⟩
  have : Algebra.IsAlgebraic Q L := (IsFractionRing.isAlgebraic_iff' Q Q L).mp inferInstance
  exact hbt.algebraMap_comp (A := L)
theorem singleton_constants [CharZero K] {F : Type*} [Field F] [Algebra K F] {t : F}
    (hb : IsTranscendenceBasis K (fun _ : Unit => t)) (z : F) :
    CoordinateDerivations.coordDer hb () z = 0 ↔ ∃ c : K, algebraMap K F c = z :=
  ⟨fun hz => (CoordinateDerivations.constants_iff hb z).mp (fun () => hz),
   fun hz => (CoordinateDerivations.constants_iff hb z).mpr hz ()⟩
structure Kit (y : V E) (e : ℕ) where
  ker_eq : RingHom.ker (aeval (R := K) (generic k K y)) = extendedIdeal k K y
  root : RootBound (K := K) (generic k K y) e
  pivot : Fin 3
  basis : IsTranscendenceBasis K (fun _ : Unit => generic k K y pivot)
  trdeg_eq_one : Algebra.trdeg K (FuncField k K y) = 1
  D : Derivation K (FuncField k K y) (FuncField k K y)
  D_pivot : D (generic k K y pivot) = 1
  constants : ∀ z, D z = 0 ↔ ∃ c : K, algebraMap K (FuncField k K y) c = z
  independent : ∀ a : V k, LinearIndependent k (y - liftV E a) →
    LinearIndependent K (generic k K y - liftV (FuncField k K y) (liftV K a))
  base_vanish : ∀ f : P k, aeval (generic k K y) f = 0 ↔ aeval y f = 0
  specializes : ∀ z : V K, baseIdeal k y ≤ RingHom.ker (aeval (R := k) z) →
    ∀ G : P K, aeval (generic k K y) G = 0 → eval z G = 0
  generates : IntermediateField.adjoin K (Set.range (generic k K y)) = ⊤
noncomputable def curve_kit [CharZero k] (y : V E) {e : ℕ}
    (hcurve : ∀ n, finrank k (BaseChange.filt (baseIdeal k y) n) ≤ e * (n+1))
    (hmoving : ∃ i, ∀ c : k, algebraMap k E c ≠ y i) : Kit k K y e := by
  let i := hmoving.choose
  have hb := generic_coordinate_basis k K y hcurve i hmoving.choose_spec
  have : CharZero K := Algebra.charZero_of_charZero k K
  exact {
    ker_eq := generic_ker k K y
    root := root_bound k K y hcurve
    pivot := i
    basis := hb
    trdeg_eq_one := by simpa using hb.lift_cardinalMk_eq_trdeg.symm
    D := CoordinateDerivations.coordDer hb ()
    D_pivot := by simpa using CoordinateDerivations.coordDer_apply_coord hb () ()
    constants := singleton_constants K hb
    independent := independent_translates k K y
    base_vanish := base_vanish_iff k K y
    specializes := specializes k K y
    generates := adjoin_generic_eq_top k K y }
end Erdos1083.CurveGeneric
end
end File_CurveGeneric

section File_CurveCones
/-  # Secant packing for pencils of common cones -/
namespace Erdos1083.CurveCones
open MvPolynomial Matrix StationarySecant RadialFields
open scoped Matrix Polynomial
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
noncomputable def lin (n : V k) : P k := ∑ i, C (n i) * X i
lemma linHom (n : V k) : (lin n).IsHomogeneous 1 :=
  by apply IsHomogeneous.sum; exact fun _ _ => isHomogeneous_C_mul_X _ _
@[simp] lemma aeval_lin (n : V k) (z : V E) : aeval z (lin n) = liftV E n ⬝ᵥ z := by
  simp [lin,dotProduct,liftV]
@[simp] lemma lin_is_zero (n : V k) : lin n = 0 ↔ n = 0 := by
  constructor
  · intro h
    ext i
    have hz := congrArg (aeval (Pi.single i (1:k) : V k)) h
    simpa [liftV,dotProduct,Pi.single_apply] using hz
  · rintro rfl; simp [lin]
theorem no_smaller_relation [IsAlgClosed k] (z : V E) (j : Fin 3) (hz : z j ≠ 0)
    (hne : ¬ ∃ w : V k, ∀ i, ratios z j i = algebraMap k E (w i))
    (f : P k) {h : ℕ} (hf : Irreducible f) (hfhom : f.IsHomogeneous h) (hfz : aeval z f = 0)
    (g : P k) {r : ℕ} (hghom : g.IsHomogeneous r) (hr : r<h) (hgz : aeval z g = 0) : g = 0 := by
  have hk := ray_kernel_eq_span z j hz hne f hf hfhom hfz
  have hmem : g ∈ RingHom.ker (coneMap k z) :=
    (aeval_scale (S := E[X]) hghom z Polynomial.X).trans (by simp [hgz])
  rw [hk, Ideal.mem_span_singleton] at hmem
  by_contra hg
  have hh := totalDegree_le_of_dvd_of_isDomain hmem hg
  rw [hfhom.totalDegree hf.ne_zero, hghom.totalDegree hg] at hh
  omega
theorem independent_translates [IsAlgClosed k] (z : V E) (j : Fin 3) (hz : z j ≠ 0)
    (hne : ¬ ∃ w : V k, ∀ i, ratios z j i = algebraMap k E (w i))
    (f : P k) {h : ℕ} (hf : Irreducible f) (hfhom : f.IsHomogeneous h) (hfz : aeval z f = 0)
    (hh : 1 < h) : LinearIndependent k z := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hg : aeval z (lin c) = 0 := by simpa [liftV,dotProduct,Algebra.smul_def] using hc
  exact congrFun (lin_is_zero c |>.mp (no_smaller_relation z j hz hne f hf hfhom hfz _ (linHom c) hh hg)) i
theorem no_plane_of_independent (z : V E) (hz : LinearIndependent k z) (n : V k) (hn : n ≠ 0) :
    liftV E n ⬝ᵥ z ≠ 0 := by
  intro h; apply hn
  have h' := (Fintype.linearIndependent_iff.mp hz) n (by simpa [liftV,dotProduct,Algebra.smul_def] using h)
  exact funext h'
theorem noPlane_of_sheet (a x z u : V k) (y : V E)
    (h : LinearIndependent k (y-liftV E a)) (hzx : z ≠ x) (r : k) (hr : z=a+r • (x-a))
    (hsp : ∀ f : P k, aeval y f=0 → eval z f=0) : NoPlane x u y := by
  intro n hn _ hy
  have haf : aeval y (centered x (lin n)) = 0 := by simpa using hy
  have hzf := hsp _ haf
  change aeval z (centered x (lin n)) = 0 at hzf
  have hz : n ⬝ᵥ (z-x) = 0 := by
    rw [aeval_centered, aeval_lin] at hzf; exact hzf
  have hr' : r-1 ≠ 0 := by
    intro hh; have he : r=1 := sub_eq_zero.mp hh
    exact hzx (by rw [hr, he, one_smul]; abel)
  have hdir : n ⬝ᵥ (x-a) = 0 := by
    have he : z-x=(r-1) • (x-a) := by rw [hr]; module
    rw [he,dotProduct_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left hr'
  apply no_plane_of_independent _ h n hn
  have hs : y-liftV E a=(y-liftV E x)+liftV E (x-a) := by
    ext i; change y i-algebraMap k E (a i) = (y i-algebraMap k E (x i))+algebraMap k E (x i-a i); rw [map_sub]; ring
  rw [hs, dotProduct_add, hy, liftV_dot, hdir, map_zero, zero_add]
section
variable {K L : Type*} [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]
def Nonlinear (x : V E) : Prop := ∀ (a n : V k) (r : E), x-liftV E a ≠ r • liftV E n
lemma no_const_ratios (a : V k) (x : V E) (j : Fin 3) (hx : Nonlinear (k:=k) x)
    (hj : (x-liftV E a) j ≠ 0) :
    ¬ ∃ n : V k, ∀ i, ratios (x-liftV E a) j i = algebraMap k E (n i) := by
  rintro ⟨n,hn⟩
  apply hx a n ((x-liftV E a) j)
  ext i
  change (x-liftV E a) i = (x-liftV E a) j * algebraMap k E (n i)
  rw [← hn]; change _ = _ * (_ / _); field_simp
lemma distinct_directions (x : V E) (hx : Nonlinear (k:=k) x) (a b : V k) (hne : a ≠ b) :
    (x-liftV E a) ⨯₃ (x-liftV E b) ≠ 0 := by
  intro hc
  have id : x-liftV E b=(x-liftV E a)+liftV E (a-b) := by ext i; simp [liftV]
  rw [id, map_add, cross_self, zero_add] at hc
  have hu : liftV E (a-b) ≠ 0 := fun he => hne (sub_eq_zero.mp ((liftV_eq_zero _).mp he))
  have hn := (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hu).mpr (fun r hr => hx a _ r hr.symm)))
  exact hn (by rw [← cross_anticomm, hc, neg_zero])
structure Cone (a : V k) (x : V K) (y : V E) (h : ℕ) where
  f : P k
  d : ℕ
  nonplane : 1 < d
  bound : d ≤ h
  irred : Irreducible f
  hom : f.IsHomogeneous d
  first : aeval (x-liftV K a) f = 0
  second : aeval (y-liftV E a) f = 0
lemma cone_independent [IsAlgClosed k] (x : V E) (hx : Nonlinear (k:=k) x) (a : V k)
    {f : P k} {d : ℕ} (hf : Irreducible f) (hh : f.IsHomogeneous d) (hn : 1<d)
    (he : aeval (x-liftV E a) f = 0) : LinearIndependent k (x-liftV E a) := by
  have hne : x-liftV E a ≠ 0 := by simpa using hx a 0 0
  obtain ⟨j,hj⟩ : ∃ j, (x-liftV E a) j ≠ 0 := by simpa [funext_iff] using hne
  exact independent_translates _ j hj (no_const_ratios a x j hx hj) _ hf hh he hn
lemma lift_tower (a : V k) : liftV L (liftV K a) = liftV L a := by
  ext i; simp [liftV, ← IsScalarTower.algebraMap_apply k K L]
lemma tangent_normal (D : Derivation K L L) (y : V L) (f : P k) (hf : aeval y f=0) :
    grad f y ⬝ᵥ (fun i => D (y i)) = 0 := by
  change (∑ i, aeval y (pderiv i f) * D (y i)) = 0
  exact (derive_aeval (D.restrictScalars k) f y).symm.trans (by rw [hf, map_zero])
lemma transcendental_of_not_const [IsAlgClosed k] {t : E}
    (ht : ∀ c : k, algebraMap k E c ≠ t) : Transcendental k t := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k E),
    IntermediateField.mem_bot] at hm
  obtain ⟨c,hc⟩ := hm; exact ht c hc
lemma basis_of_transcendental (hdim : Algebra.trdeg k E = 1) {t : E} (h : Transcendental k t) :
    IsTranscendenceBasis k (fun _ : Unit => t) := by
  apply ((algebraicIndependent_singleton_iff ()).mpr h).isTranscendenceBasis_of_lift_trdeg_le_of_finite
  simp [hdim]
lemma finite_over_ratios [IsAlgClosed k] (y : V E) (hy : Nonlinear (k:=k) y) (a : V k)
    (j : Fin 3) (hj : (y-liftV E a) j ≠ 0) (hdim : Algebra.trdeg k E=1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤) :
    FiniteDimensional (DirField k (y-liftV E a) j) E := by
  classical
  let q := ratios (y-liftV E a) j
  let B := DirField k (y-liftV E a) j
  obtain ⟨i,hi⟩ : ∃ i, ∀ c : k, algebraMap k E c ≠ q i := by
    by_contra! he; choose v hv using he
    exact no_const_ratios a y j hy hj ⟨v,fun l => (hv l).symm⟩
  have hb := basis_of_transcendental hdim (transcendental_of_not_const hi)
  let C' := IntermediateField.adjoin k (Set.range (fun _ : Unit => q i))
  have hin : C' ≤ B := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨_,rfl⟩; exact IntermediateField.subset_adjoin k _ ⟨i,rfl⟩)
  have halg : Algebra.IsAlgebraic C' E := hb.isAlgebraic_field
  let : Algebra C' B := (IntermediateField.inclusion hin).toRingHom.toAlgebra
  let : IsScalarTower C' B E := IsScalarTower.of_algebraMap_eq' rfl
  let S := Set.range y
  have : FiniteDimensional B (IntermediateField.adjoin B S) := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨l,rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R:=C') (y l)).isIntegral).tower_top
  have ht : IntermediateField.adjoin B S = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    simp [IntermediateField.restrictScalars_adjoin_eq_sup, S, hgen]
  have : FiniteDimensional B (⊤ : IntermediateField B E) := ht ▸ this
  exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap IntermediateField.topEquiv.surjective
lemma derivation_of_dimension [IsAlgClosed k] [CharZero k]
    (x : V K) (hx : Nonlinear (k:=k) x) (hdim : Algebra.trdeg k K=1) :
    ∃ D : Derivation k K K, ∀ z, D z=0 → ∃ c:k, algebraMap k K c=z := by
  obtain ⟨i,hi⟩ := CurveGeneric.moving_of_noLine k 0 x (hx 0)
  have hb := basis_of_transcendental hdim (transcendental_of_not_const hi)
  exact ⟨CoordinateDerivations.coordDer hb (), fun z hz => (CoordinateDerivations.constants_iff hb z).mp fun () => hz⟩
noncomputable abbrev sheets (y : V E) (a : V k) : ℕ :=
  Module.finrank (DirField k (y-liftV E a) 0) E
theorem exists_sheets [IsAlgClosed k] [IsAlgClosed K] [CharZero k] {x : V K} {y : V E}
    (hx : Nonlinear (k:=k) x) (hy : Nonlinear (k:=k) y) (a : V k) {h : ℕ} (C : Cone a x y h)
    (hdim : Algebra.trdeg k E=1) (hgen : IntermediateField.adjoin k (Set.range y) = ⊤) :
    ∃ W : Finset (V K), W.card = sheets y a ∧ ∀ z ∈ W,
      CurveGeneric.baseIdeal k z = CurveGeneric.baseIdeal k y ∧
      ∃ r : K, r ≠ 0 ∧ z = liftV K a + r • (x-liftV K a) := by
  have : CharZero E := Algebra.charZero_of_charZero k E
  have hI := cone_independent x hx a C.irred C.hom C.nonplane C.first
  have hJ := cone_independent y hy a C.irred C.hom C.nonplane C.second
  have hj := hJ.ne_zero 0
  have hk := hI.ne_zero 0
  obtain ⟨φ,hφ⟩ := exists_field_map_of_cone (k:=k) (y-liftV E a) (x-liftV K a) 0 hj hk
    (no_const_ratios a y _ hy hj) (no_const_ratios a x _ hx hk) C.irred C.hom C.second C.first
  exact exists_ray_sheets (k:=k) a y (x-liftV K a) 0 hj hk (y-liftV E a) (fun _ => rfl)
    hgen (finite_over_ratios y hy a 0 hj hdim hgen) φ hφ
omit [Algebra K L] [IsScalarTower k K L] in
lemma cone_normal [IsAlgClosed k] [CharZero k] {x : V K} {y : V E} (hy : Nonlinear (k:=k) y)
    (a : V k) {h : ℕ} (C : Cone a x y h) (Y : V L)
    (hbase : ∀ f : P k, aeval Y f=0 ↔ aeval y f=0) : grad (centered a C.f) Y ≠ 0 := by
  have hJ := cone_independent y hy a C.irred C.hom C.nonplane C.second
  have hj := hJ.ne_zero 0
  have hdpos : 0 < C.d := lt_trans Nat.zero_lt_one C.nonplane
  have hn := normal_ne_zero_of_minimal (a:=a) (y:=y) hdpos C.irred.ne_zero C.hom
    (fun g hg hv => no_smaller_relation _ 0 hj (no_const_ratios a y 0 hy hj) _ C.irred C.hom C.second g hg
      (Nat.sub_lt hdpos (by decide)) hv)
  intro hz; apply hn
  ext i
  exact (hbase (pderiv i (centered a C.f))).mp (congrFun hz i)
theorem budget [IsAlgClosed k] [IsAlgClosed K] [CharZero k] (x : V K) (y : V E)
    (hx : Nonlinear (k:=k) x) (hy : Nonlinear (k:=k) y)
    (hdx : Algebra.trdeg k K=1) (hdy : Algebra.trdeg k E=1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    {e h : ℕ} (hHilb : ∀ n, Module.finrank k (BaseChange.filt (CurveGeneric.baseIdeal k y) n) ≤ e*(n+1))
    (A : Finset (V k)) (hA : 1<A.card) (cones : ∀ a ∈ A, Nonempty (Cone a x y h)) :
    (∑ a ∈ A, (sheets y a - (if CurveGeneric.baseIdeal k x = CurveGeneric.baseIdeal k y then 1 else 0))) ≤ (2*h-1)*e := by
  classical
  let L' := CurveGeneric.FuncField k K y
  let Y := CurveGeneric.generic k K y
  let T := CurveGeneric.curve_kit k K y hHilb (CurveGeneric.moving_of_noLine k 0 y (hy 0))
  obtain ⟨D,hD⟩ := derivation_of_dimension x hx hdx
  obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp hA
  let F (a : V k) (ha : a∈A) := Classical.choice (cones a ha)
  let Z (a : V k) : Finset (V K) := if ha : a∈A then
    (exists_sheets hx hy a (F a ha) hdy hgen).choose else ∅
  have hZ (a) (ha : a ∈ A) : (Z a).card = sheets y a ∧ ∀ z ∈ Z a,
      CurveGeneric.baseIdeal k z = CurveGeneric.baseIdeal k y ∧
      ∃ r:K, r ≠ 0 ∧ z = liftV K a + r • (x-liftV K a) := by
    simp only [Z,dif_pos ha]
    exact (exists_sheets hx hy a (F a ha) hdy hgen).choose_spec
  let W (a : V k) := (Z a).erase x
  have hW (a) (ha : a∈A) (z) (hz : z∈W a) : z≠x ∧ CurveGeneric.baseIdeal k z=CurveGeneric.baseIdeal k y ∧
      ∃ r:K, r≠0 ∧ z=liftV K a+r • (x-liftV K a) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hz
    exact ⟨h₁, (hZ a ha).2 z h₂⟩
  suffices hs : ∑ a ∈ A, (W a).card ≤ (2*h-1)*e by
    apply le_trans _ hs
    apply Finset.sum_le_sum
    intro a ha
    rw [← (hZ a ha).1]
    by_cases hxy : CurveGeneric.baseIdeal k x = CurveGeneric.baseIdeal k y
    · rw [if_pos hxy]; exact Finset.pred_card_le_card_erase
    · have hn : x ∉ Z a := fun he => hxy ((hZ a ha).2 _ he).1
      simp [W,hxy,Finset.erase_eq_of_notMem hn]
  by_cases htest : ∃ a ∈ A, ∃ z ∈ W a, True
  swap
  · have hn (a) (ha : a∈A) : W a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => htest ⟨a,ha,z,hz,trivial⟩
    exact (Finset.sum_eq_zero (fun i hi => by simp [hn i hi])).trans_le (Nat.zero_le _)
  obtain ⟨a,ha,z,hz,-⟩ := htest
  let u : V K := fun i => D (x i)
  let v : V L' := fun i => T.D (Y i)
  let B := F b hb
  let C := F c hc
  let f := centered b B.f
  let g := centered c C.f
  have hmove (a : V k) : (x-liftV K a) ⨯₃ u ≠ 0 := nonradial_of_noLine D hD a x (hx a)
  have hu : u≠0 := fun hh => hmove a (by rw [hh,map_zero])
  have hspec (a : V k) (ha : a∈A) (z : V K) (hz : z∈W a) :
      ∀ q : P K, aeval Y q=0 → eval z q=0 :=
    T.specializes z (hW a ha z hz).2.1.symm.le
  have hInd (a : V k) (ha : a∈A) := T.independent a (cone_independent y hy a
    (F a ha).irred (F a ha).hom (F a ha).nonplane (F a ha).second)
  obtain ⟨hzx, -, r, -,hr⟩ := hW a ha z hz
  have hskew := skew_of_noPlane T.D (fun w hw => (T.constants w).mp hw) x u Y hu
    (noPlane_of_sheet (liftV K a) x z u Y (hInd _ ha) hzx r hr (hspec a ha z hz))
  have hf : aeval Y f = 0 := (T.base_vanish f).mpr (by simpa [f] using B.second)
  have hg : aeval Y g = 0 := (T.base_vanish g).mpr (by simpa [g] using C.second)
  have hfv : grad f Y ⬝ᵥ v = 0 := tangent_normal T.D Y f hf
  have hgv : grad g Y ⬝ᵥ v = 0 := tangent_normal T.D Y g hg
  have nB := cone_normal hy b B Y T.base_vanish
  have nC := cone_normal hy c C Y T.base_vanish
  have hbc' : liftV K b ≠ liftV K c := by
    intro hh; exact hbc (funext fun i => (algebraMap k K).injective (congrFun hh i))
  have hplane : NoPlane (liftV K b) (liftV K c-liftV K b) Y :=
    fun n hn _ => no_plane_of_independent _ (hInd b hb) n hn
  have hnormal := normal_cross_ne_zero hbc' Y (grad f Y) (grad g Y) T.D
    (fun w hw => (T.constants w).mp hw) hplane nB nC (by
      rw [lift_tower]; exact normal_radial b Y B.hom hf) (by
      rw [lift_tower]; exact normal_radial c Y C.hom hg) hfv
  have degB : f.totalDegree ≤ h := (degree_centered b B.f).trans ((B.hom.totalDegree B.irred.ne_zero).le.trans B.bound)
  have degC : g.totalDegree ≤ h := (degree_centered c C.f).trans ((C.hom.totalDegree C.irred.ne_zero).le.trans C.bound)
  exact secant_sheet_budget (k:=k) (K:=K) (by have := B.nonplane; have := B.bound; omega)
    Y T.root D f g degB degC x v ⟨hf,hg⟩ hfv hgv hnormal hskew A W (fun i _ => hmove i)
    (fun i _ j _ hij => distinct_directions x hx i j hij) hspec
    (fun i hi w hw => ⟨(hW i hi w hw).1,(hW i hi w hw).2.2⟩)
theorem card_common [IsAlgClosed k] [IsAlgClosed K] [CharZero k] (x : V K) (y : V E)
    (hx : Nonlinear (k:=k) x) (hy : Nonlinear (k:=k) y)
    (hdx : Algebra.trdeg k K=1) (hdy : Algebra.trdeg k E=1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    {e h : ℕ} (he : 0 < e)
    (hHilb : ∀ n, Module.finrank k (BaseChange.filt (CurveGeneric.baseIdeal k y) n) ≤ e*(n+1))
    (A : Finset (V k)) (cones : ∀ a ∈ A, Nonempty (Cone a x y h))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(sheets y a + sheets y b))
    (hsep : CurveGeneric.baseIdeal k x ≠ CurveGeneric.baseIdeal k y ∨ 4*h ≤ e) :
    A.card ≤ 1+4*h*(2*h-1) := by
  classical
  by_cases hA : 1 < A.card
  · have hs := budget x y hx hy hdx hdy hgen hHilb A hA cones
    by_cases heq : CurveGeneric.baseIdeal k x = CurveGeneric.baseIdeal k y
    · simp only [if_pos heq] at hs
      exact card_vertices_of_other_sheets A _ e h he (hsep.resolve_left (Classical.not_not.mpr heq)) hpair hs
    · simp only [if_neg heq,Nat.sub_zero] at hs
      apply (card_vertices_of_sheets A _ e h he hpair hs).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right h (by decide : 2 ≤ 4))) _
  · omega
end
end Erdos1083.CurveCones
end File_CurveCones

section File_CurveLinearity
/-  # Hilbert-function detection of nonlinearity -/
namespace Erdos1083.CurveCones
open MvPolynomial Module StationarySecant
open scoped Polynomial
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
theorem hilbert_line (a v : V k) (x : V E) (t : E) (hx : x-liftV E a = t • liftV E v) (n : ℕ) :
    finrank k (BaseChange.filt (CurveGeneric.baseIdeal k x) n) ≤ n+1 := by
  classical
  let q : Fin 3 → k[X] := fun j => Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X
  let T := (Polynomial.degreeLT k (n+1)).map (Polynomial.aeval t).toLinearMap
  have hT : Module.Finite k T := by
    let _ : Module.Finite k (Polynomial.degreeLT k (n+1)) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv k (n+1)).symm
    infer_instance
  have hq (j : Fin 3) : (q j).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) _)
    apply (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hl : (restrictTotalDegree (Fin 3) k n).map (aeval x).toLinearMap ≤ T := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨aeval q f, Polynomial.mem_degreeLT.mpr ?_,?_⟩
    · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      exact WithBot.coe_lt_coe.mpr ((RadialFields.univariate_degree q hq f).trans_lt
        (Nat.lt_succ_of_le ((mem_restrictTotalDegree ..).mp hf)))
    · change Polynomial.aeval t (aeval q f) = aeval x f
      rw [comp_aeval_apply q (Polynomial.aeval t) f]
      congr 1; ext i
      have hi := congrFun hx i
      change x i - algebraMap k E (a i) = t * algebraMap k E (v i) at hi
      simp [q]; linear_combination -hi
  change BezoutCut.hilb (CurveGeneric.baseIdeal k x) n ≤ _
  rw [CurveGeneric.baseIdeal, BezoutCut.hilb_ker_eq]
  apply (Submodule.finrank_mono hl).trans
  let _ : Module.Finite k (Polynomial.degreeLT k (n+1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv k (n+1)).symm
  exact (Submodule.finrank_map_le _ _).trans_eq (by simp [(Polynomial.degreeLTEquiv k (n+1)).finrank_eq])
theorem nonlinear_of_hilbert_not_line (x : V E)
    (hlarge : ¬ ∀ n, finrank k (BaseChange.filt (CurveGeneric.baseIdeal k x) n) ≤ n+1) :
    Nonlinear (k:=k) x :=
  fun a v t h => hlarge (hilbert_line a v x t h)
end Erdos1083.CurveCones
end File_CurveLinearity

section File_PrimeCurveCones
/-  # Common cone apices on two affine prime curves -/
namespace Erdos1083.PrimeCurveCones
open MvPolynomial Module NormField StationarySecant CurveCones
universe u
variable {k : Type u} [Field k]
theorem trdeg_funcField_of_dim_one [Infinite k] (I : Ideal (P k)) [I.IsPrime]
    (hdim : Affine.dim k I = 1) : Algebra.trdeg k (funcField k I) = 1 := by
  obtain ⟨r, _, c, hc⟩ := exists_projection I
  have hr : r = 1 := (hc.quot_dim I).symm.trans hdim
  subst r
  simpa using hc.basis.lift_cardinalMk_eq_trdeg.symm
theorem hilbert_not_line_of_degree (I : Ideal (P k)) (hdim : Affine.dim k I = 1)
    (hdeg : 1 < Affine.degree I) : ¬ ∀ n, finrank k (BaseChange.filt I n) ≤ n + 1 := by
  intro h
  apply hdeg.not_ge
  apply Nat.sInf_le (s := {d | Affine.Upper I d})
  intro n
  rw [hdim, Nat.choose_one_right, one_mul]
  exact h n
theorem card_common_of_pair [IsAlgClosed k] [CharZero k] (I J : Ideal (P k))
    [I.IsPrime] [J.IsPrime] (hIdim : Affine.dim k I = 1) (hJdim : Affine.dim k J = 1)
    (hIdeg : 1 < Affine.degree I) (hJdeg : 1 < Affine.degree J)
    {h : ℕ} (A : Finset (V k))
    (cones : ∀ a ∈ A, ∃ F : P k, Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      1 < F.totalDegree ∧ F.totalDegree ≤ h ∧ centered a F ∈ I ∧ centered a F ∈ J)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Affine.degree J ≤ h *
      (sheets (fracCoord k J) a + sheets (fracCoord k J) b))
    (hsep : I ≠ J ∨ 4*h ≤ Affine.degree J) : A.card ≤ 1 + 4*h*(2*h-1) := by
  let K := AlgebraicClosure (funcField k I)
  let x : V K := algebraMap (funcField k I) K ∘ fracCoord k I
  let y := fracCoord k J
  have hkerI : CurveGeneric.baseIdeal k x = I :=
    sheetKernel k I (IsScalarTower.toAlgHom k (funcField k I) K)
  have hkerJ : CurveGeneric.baseIdeal k y = J := Ideal.ext fun _ => fracCoord_eval_eq_zero k J _
  have hx : Nonlinear (k := k) x := nonlinear_of_hilbert_not_line x (by
    rw [hkerI]; exact hilbert_not_line_of_degree I hIdim hIdeg)
  have hy : Nonlinear (k := k) y := nonlinear_of_hilbert_not_line y (by
    rw [hkerJ]; exact hilbert_not_line_of_degree J hJdim hJdeg)
  have hdx : Algebra.trdeg k K = 1 := by
    rw [← trdeg_add_eq k (funcField k I), trdeg_funcField_of_dim_one I hIdim,
      trdeg_eq_zero, add_zero]
  apply CurveCones.card_common x y hx hy hdx (trdeg_funcField_of_dim_one J hJdim)
    (fracCoord_gen k J) (Nat.zero_lt_of_lt hJdeg) ?_ A ?_ hpair ?_
  · intro n
    rw [hkerJ]
    have hu := (Affine.hasDegree_of_prime J).upper n
    rw [hJdim, Nat.choose_one_right] at hu
    exact hu
  · intro a ha
    obtain ⟨F, hirr, hhom, hnonplane, hbound, hFI, hFJ⟩ := cones a ha
    refine ⟨⟨F, F.totalDegree, hnonplane, hbound, hirr, hhom, ?_, ?_⟩⟩
    · rw [← aeval_centered]
      change centered a F ∈ CurveGeneric.baseIdeal k x
      rwa [hkerI]
    · rw [← aeval_centered]
      change centered a F ∈ CurveGeneric.baseIdeal k y
      rwa [hkerJ]
  · rwa [hkerI, hkerJ]
end Erdos1083.PrimeCurveCones
end File_PrimeCurveCones

section File_RadialStationary
/-  # Binding the common-vertex budget to radial-curve aggregation -/
namespace Erdos1083.RadialStationary
open MvPolynomial RadialIdeals RadialLine StationarySecant CurveCones NormField
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
def PairDegree (k : Type*) [Field k] : Prop :=
  ∀ (J : Ideal (P k)) [J.IsPrime], Affine.dim k J=1 → 1 < Affine.degree J →
    ∀ (A : Finset (V k)) {h : ℕ},
      (∀ a∈A, ∃ f : P k, Irreducible f ∧ f.IsHomogeneous f.totalDegree ∧
        1 < f.totalDegree ∧ f.totalDegree ≤ h ∧ centered a f∈J) →
      ∀ a∈A, ∀ b∈A, a≠b → Affine.degree J ≤ h*(sheets (fracCoord k J) a + sheets (fracCoord k J) b)
theorem bounds_of_pairDegree (hD : PairDegree k) {C : ℕ} (hC : 8 ≤ C) : StationaryBound k C := by
  classical
  have main (B : Finset (Vec k)) (q : Vec k → Form k) (h : ℕ) (hquery : Queries B q h)
      (i j : Curve k) (hi : 1 < curveDegree i) (hj : 1 < curveDegree j)
      (hsep : i.val ≠ j.val ∨ 4*h ≤ curveDegree j) (hB : ∀ a ∈ B, onCone a (q a) i ∧ onCone a (q a) j) :
      B.card ≤ C*h^2 := by
    by_cases hn : B.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    have : i.val.IsPrime := i.property.1
    have : j.val.IsPrime := j.property.1
    have hpair := hD j.val j.property.2 hj B (h:=h) (fun a ha => ⟨q a,
      (hquery a ha).1.1,(hquery a ha).1.2.1, (hquery a ha).1.2.2,(hquery a ha).2,(hB a ha).2⟩)
    have hm := PrimeCurveCones.card_common_of_pair i.val j.val i.property.2 j.property.2 hi hj B
      (fun a ha => ⟨q a,(hquery a ha).1.1,(hquery a ha).1.2.1,(hquery a ha).1.2.2,(hquery a ha).2,
        (hB a ha).1,(hB a ha).2⟩) hpair hsep
    obtain ⟨a,ha⟩ := hn
    have hh : 1 < h := lt_of_lt_of_le (hquery a ha).1.2.2 (hquery a ha).2
    calc
      _ ≤ _ := hm
      _ ≤ 8*h^2 := by
        have e : 2*h-1+1=2*h := by omega
        have he := congrArg (4*h * ·) e
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ hC
  exact {
    high := fun B q h hq i hi hh hBi => main B q h hq i i hi hi (Or.inr hh.le) (fun a ha => ⟨hBi a ha, hBi a ha⟩)
    pair := fun B q h hq i j hi hj hij => main B q h hq i j hi hj (Or.inl (fun he => hij (Subtype.ext he))) }
theorem stationary_bound (C : ℕ) (hC : 8 ≤ C) : StationaryBound k C := by
  apply bounds_of_pairDegree _ hC
  intro J hJ hdim hdeg A h H
  exact PencilDegree.pair_sheet_degree_of_mem J hdim hdeg A H
end Erdos1083.RadialStationary
end File_RadialStationary

section File_Radial3Space
/-  # Three-dimensional regular-pin estimates on the actual metric configurations -/
namespace Erdos1083.Radial3Space
open Filter Finset RadialScope SphericalCoordinates RadialIdeals
private theorem palette_le {s n : ℕ} (hs : (s : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ)) : s ≤ (radius n)^2 := by
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.le_ceil ((n:ℝ)^(1/3:ℝ))) 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (1/3:ℝ)*(2:ℕ) = 2/3 by norm_num] at h
  exact_mod_cast hs.trans h
private theorem complex_sites_injOn {X : Type*} (Q : Finset X) {z : X → Fin 3 → ℝ} (hz : Set.InjOn z Q) :
    Set.InjOn (fun p i => algebraMap ℝ ℂ (z p i)) Q := by
  intro x hx y hy he
  exact hz hx hy (funext fun i => (algebraMap ℝ ℂ).injective (congrFun he i))
private theorem site_map {d : ℕ} (R : Frame d) :
    (fun p i => algebraMap ℝ ℂ (site R p i)) = fun p => MetricCurveMass.siteK ℂ (R p) := by
  funext p i
  change algebraMap ℝ ℂ ((R p 0)⁻¹ * R p i.succ) = algebraMap ℝ ℂ (R p i.succ / R p 0)
  rw [div_eq_mul_inv, mul_comm]
theorem euclidean (h₂ : DimensionCap.Euclidean 2) {ξ : ℝ} (hξ : 0 < ξ) (A T : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (E 3), Q.card ≤ n → n ≤ A*Q.card →
      (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      (∃ G, Typical Q (fun p => p.ofLp) G (budget ξ n)) ∧
      T*(budget ξ n+1)+T ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := by
  classical
  have ht : 0 < loss ξ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, _, hc⟩ := PhysicalPlaneCaps.euclidean h₂ ht
  filter_upwards [eventually_typical (X := E 3) (ι := Curve ℂ) (K := ℂ) hξ A 8 T hA (by decide),
    eventually_plane hξ c, eventually_numbers hξ A 8 T] with n htyp hplane hn
  intro Q hQ hN hpalette
  let z : E 3 → Fin 3 → ℝ := fun p => p.ofLp
  let z' := fun p i => algebraMap ℝ ℂ (z p i)
  have hz : Set.InjOn z Q := (WithLp.ofLp_injective 2).injOn
  have hL : PhysicalPlaneCaps.Cap Q z ⌊c * ((distinctDistances Q:ℝ)+1) ^ (1+loss ξ)⌋₊ := by
    simpa only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self] using hc Q
  have hL' := hL.over ℂ
  have hle := Nat.floor_le_of_le (hplane (distinctDistances Q) hpalette)
  obtain ⟨⟨G,hG⟩, hdeg⟩ := htyp Q z' (complex_sites_injOn Q hz) hQ hN
    (RadialMetricInputs.curveData_euclidean (K:=ℂ) Q hn.2.1 (by decide) (palette_le hpalette) (RadialStationary.stationary_bound 8 le_rfl))
    (fun p _ v hv => (hL'.centered (z' p) v hv).trans hle)
  exact ⟨⟨G, hG.restrict_field (algebraMap ℝ ℂ)⟩, hdeg⟩
theorem spherical (h₂ : DimensionCap.Spherical 2) {ξ : ℝ} (hξ : 0 < ξ) (A T : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 4)) (R : Frame 3), (∀ p∈Q, ‖p‖=1) →
      (∀ p∈Q, (R p) 0 ≠ 0) → Set.InjOn (site R) Q → Q.card ≤ n → n ≤ A*Q.card →
      (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      (∃ G, Typical Q (site R) G (budget ξ n)) ∧
      T*(budget ξ n+1)+T ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := by
  classical
  have ht : 0 < loss ξ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, _, hc⟩ := PhysicalPlaneCaps.spherical h₂ ht
  filter_upwards [eventually_typical (X := E 4) (ι := Curve ℂ) (K := ℂ) hξ A 8 T hA (by decide),
    eventually_plane hξ c, eventually_numbers hξ A 8 T] with n htyp hplane hn
  intro Q R hunit hchart hinj hQ hN hpalette
  let z' := fun p i => algebraMap ℝ ℂ (site R p i)
  have hL : PhysicalPlaneCaps.Cap Q (site R) ⌊c * ((distinctDistances Q:ℝ)+1) ^ (1+loss ξ)⌋₊ := by
    simpa only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self] using hc R Q hunit hchart
  have hL' := hL.over ℂ
  have H := RadialMetricInputs.curveData_gnomonic (K:=ℂ) Q R hunit hchart
    hn.2.1 (C:=8) (by decide) (palette_le hpalette) (RadialStationary.stationary_bound 8 le_rfl)
  rw [← site_map R] at H
  have hle := Nat.floor_le_of_le (hplane (distinctDistances Q) hpalette)
  obtain ⟨⟨G,hG⟩, hdeg⟩ := htyp Q z' (complex_sites_injOn Q hinj) hQ hN H
    (fun p _ v hv => (hL'.centered (z' p) v hv).trans hle)
  exact ⟨⟨G, hG.restrict_field (algebraMap ℝ ℂ)⟩, hdeg⟩
end Erdos1083.Radial3Space
end File_Radial3Space

section File_Sphere3CountOfRadial
/-  # Real labelled spherical pin counts from the intrinsic dimension-two bound -/
namespace Erdos1083.Sphere3RowSupply
open Filter
theorem GoodPinSupply.of_radial3_space (h₂ : DimensionCap.Spherical 2) : GoodPinSupply := by
  intro ξ hξ
  filter_upwards [Radial3Space.spherical h₂ hξ 4 100 (by decide)] with n hn
  intro Q R hu hc hi hq h4 hs
  obtain ⟨⟨G,t⟩,hD⟩ := hn Q R hu hc hi hq h4 hs
  refine ⟨G, RadialScope.budget ξ n, t.subset, t.dense, ?_, ?_, ?_⟩
  · intro p hp
    exact (Nat.mul_le_mul_right _ (by decide : 8 ≤ 100)).trans (t.pivot p (t.subset hp))
  · intro p hp f hf
    refine (Finset.card_le_card ?_).trans (t.zeros p hp f hf)
    intro x hx
    obtain ⟨hxQ,h0,hz⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxQ,h0,?_⟩
    have dir (v : Fin 3 → ℝ) : RadialForms.affineDir v = (fun j : Fin 2 => (v 0)⁻¹ * v j.succ) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [dir]; exact hz
  · calc
      _ ≤ 100 * (RadialScope.budget ξ n + 1) + 100 := by omega
      _ ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := hD
      _ ≤ _ := Nat.floor_le_ceil _
end Erdos1083.Sphere3RowSupply
end File_Sphere3CountOfRadial

