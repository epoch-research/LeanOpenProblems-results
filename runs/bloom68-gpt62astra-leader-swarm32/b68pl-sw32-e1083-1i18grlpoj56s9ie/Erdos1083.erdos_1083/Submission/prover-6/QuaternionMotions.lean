import Submission.DistanceEstimateImports
import Submission.KummerFrameCut
import Submission.Sphere3CountInput

/-! # Quaternion Motions and its supporting estimates -/

section File_HilbertDoubling
/-  # Filtered Hilbert doubling in a polynomial image -/
namespace Erdos1083.Hilbert
open MvPolynomial Module
variable {σ K A : Type*} [Fintype σ] [Field K] [CommRing A] [Algebra K A]
noncomputable def filteredImage (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : Submodule K A :=
  (restrictTotalDegree σ K D).map φ.toLinearMap
instance (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : Module.Finite K (filteredImage φ D) := by
  unfold filteredImage
  infer_instance
noncomputable def imageHilbert (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : ℕ :=
  finrank K (filteredImage φ D)
theorem imageHilbert_mul_le (φ : MvPolynomial σ K →ₐ[K] A) (C D : ℕ) :
    imageHilbert φ (C * D) ≤
      (C * (Fintype.card σ + 1) + 1) ^ Fintype.card σ * imageHilbert φ D := by
  classical
  let d := Fintype.card σ
  let w := D / (d+1) + 1
  let N := C*(d+1)+1
  let I := σ → Fin N
  let e (i : I) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : σ => w * (i j).val)
  let V := filteredImage φ D
  let term (i : I) : V →ₗ[K] A :=
    (LinearMap.mul K A (φ (monomial (e i) 1))).comp V.subtype
  let block : (I → V) →ₗ[K] A := LinearMap.lsum K (fun _ : I => V) K term
  have hcover : filteredImage φ (C*D) ≤ block.range := by
    unfold filteredImage
    rw [Submodule.map_le_iff_le_comap, restrictTotalDegree, restrictSupport_eq_span,
      Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change φ (monomial m 1) ∈ block.range
    change m.sum (fun _ n => n) ≤ C * D at hm
    rw [Finsupp.sum_fintype m _ (by simp)] at hm
    have hw : 0 < w := Nat.zero_lt_succ _
    have hdw : D ≤ (d+1)*w := (Nat.lt_mul_div_succ D (Nat.zero_lt_succ d)).le
    have hq (j : σ) : m j / w < N := by
      apply (Nat.div_lt_iff_lt_mul hw).2
      calc
        m j ≤ ∑ k, m k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ C * D := hm
        _ ≤ C * ((d+1) * w) := Nat.mul_le_mul_left C hdw
        _ < N * w := by dsimp only [N]; rw [Nat.add_one_mul (C*(d+1)) w, Nat.mul_assoc]; omega
    let i : I := fun j => ⟨m j / w, hq j⟩
    let u : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : σ => m j % w)
    have hsplit : e i + u = m := by
      ext j
      exact Nat.div_add_mod _ _
    have hu : MvPolynomial.monomial u (1 : K) ∈ restrictTotalDegree σ K D := by
      rw [restrictTotalDegree, monomial_mem_restrictSupport]
      left
      change u.sum (fun _ n => n) ≤ D
      rw [Finsupp.sum_fintype u _ (by simp)]
      calc
        ∑ j, u j ≤ ∑ _ : σ, D / (d+1) := Finset.sum_le_sum fun j _ =>
          Nat.le_of_lt_succ (Nat.mod_lt (m j) hw)
        _ = d * (D/(d+1)) := by simp [d]
        _ ≤ (d+1)*(D/(d+1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ D := by simpa [Nat.mul_comm] using Nat.div_mul_le_self D (d+1)
    let z : V := ⟨φ (monomial u 1), ⟨monomial u 1, hu, rfl⟩⟩
    refine ⟨Pi.single i z, ?_⟩
    dsimp only [block]
    rw [LinearMap.lsum_piSingle]
    change φ (monomial (e i) 1) * φ (monomial u 1) = φ (monomial m 1)
    rw [← map_mul, monomial_mul, hsplit, one_mul]
  calc
    imageHilbert φ (C*D) ≤ finrank K block.range := Submodule.finrank_mono hcover
    _ ≤ finrank K (I → V) := block.finrank_range_le
    _ = _ := by simp [I, V, imageHilbert, Module.finrank_pi_fintype, N, d]
end Erdos1083.Hilbert
end File_HilbertDoubling

section File_CloudInputs
/-  # Physical point and ray data consumed by the weighted charge -/
namespace Erdos1083.CloudCharge
open MvPolynomial
variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} {τ : Type*}
local notation "F" => Fin d
local notation "S" => MvPolynomial (Fin d ⊕ Fin d) K
local notation "μ" => algebraMap k K
def PointReg (E : Finset τ) (a b : τ → F → k) (s mult : ℕ) : Prop :=
  ∀ U ⊆ E, ∀ (A : Type) [CommRing A] [Algebra K A] (φ : S →ₐ[K] A),
    (∀ z ∈ U, RingHom.ker φ ≤ RingHom.ker (aeval (R := K) (μ ∘ Sum.elim (b z) (a z)))) →
      U.card ≤ mult * Hilbert.imageHilbert φ s
def RayReg (E : Finset τ) (u : τ → F ⊕ F → k) (s D mult : ℕ) : Prop :=
  ∀ U ⊆ E, ∀ (A : Type) [CommRing A] [Algebra K A] (φ : S →ₐ[K] A),
    (∀ z ∈ U, ∀ t : K, RingHom.ker φ ≤ RingHom.ker (aeval (R := K) (t • (μ ∘ u z)))) →
      U.card * D ≤ mult * Hilbert.imageHilbert φ s
def EqDist (a b a' b' : F → k) : Prop := (∑ i, (a i - a' i)^2) = ∑ i, (b i - b' i)^2
def PointClip (E : Finset τ) (a b : τ → F → k) (D mult : ℕ) : Prop :=
  ∀ U ⊆ E, (∀ z ∈ U, ∀ z' ∈ U, EqDist (a z) (b z) (a z') (b z')) →
    U.card ≤ mult * D^(d-1)
def RayClip (E : Finset τ) (u : τ → F ⊕ F → k) (D mult : ℕ) : Prop :=
  ∀ U ⊆ E, (∀ z ∈ U, ∀ z' ∈ U, ∀ t t' : k,
    EqDist (t • (u z ∘ Sum.inr)) (t • (u z ∘ Sum.inl))
      (t' • (u z' ∘ Sum.inr)) (t' • (u z' ∘ Sum.inl))) →
    U.card * D ≤ mult * D^(d-1)
end Erdos1083.CloudCharge
end File_CloudInputs

section File_BaseSupport
/-  # Filtered base ideal and Hilbert rank of a polynomial cloud -/
namespace Erdos1083.BaseSupport
open MvPolynomial Finset Erdos1083.Hilbert
variable {σ K A B : Type*} [Fintype σ] [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
noncomputable def baseIdeal (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : Ideal (MvPolynomial σ K) :=
  Ideal.span {f | f.totalDegree ≤ D ∧ φ f = 0}
omit [Fintype σ] in
lemma baseIdeal_le (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : baseIdeal φ D ≤ RingHom.ker φ := by
  apply Ideal.span_le.mpr; intro f hf; exact hf.2
omit [Fintype σ] in
lemma mem_baseIdeal_iff (φ : MvPolynomial σ K →ₐ[K] A) {D : ℕ} {f : MvPolynomial σ K}
    (hf : f.totalDegree ≤ D) : f ∈ baseIdeal φ D ↔ φ f = 0 :=
  ⟨fun h ↦ baseIdeal_le _ _ h, fun h ↦ Ideal.subset_span ⟨hf,h⟩⟩
lemma baseIdeal_generators (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    ∃ S : Finset (MvPolynomial σ K), (∀ f ∈ S, f.totalDegree ≤ D ∧ φ f = 0) ∧
      baseIdeal φ D = Ideal.span (↑S : Set (MvPolynomial σ K)) := by
  obtain ⟨S,hsub,heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Ideal.fg_of_isNoetherianRing (baseIdeal φ D))
  exact ⟨S, fun f hf ↦ hsub hf, heq⟩
lemma imageHilbert_le_of_ker_le (φ : MvPolynomial σ K →ₐ[K] A)
    (ψ : MvPolynomial σ K →ₐ[K] B) (D : ℕ)
    (h : ∀ f : MvPolynomial σ K, f.totalDegree ≤ D → φ f = 0 → ψ f = 0) :
    imageHilbert ψ D ≤ imageHilbert φ D := by
  let V := restrictTotalDegree σ K D
  let f := φ.toLinearMap.domRestrict V
  let g := ψ.toLinearMap.domRestrict V
  have hker : f.ker ≤ g.ker := by
    rintro ⟨p,hp⟩ hp'; exact h p ((mem_restrictTotalDegree _ _ _).mp hp) hp'
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  have hk := Submodule.finrank_mono hker
  have hle : Module.finrank K g.range ≤ Module.finrank K f.range := by omega
  change Module.finrank K (Submodule.map ψ.toLinearMap V) ≤
    Module.finrank K (Submodule.map φ.toLinearMap V)
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact hle
lemma baseIdeal_eq_hilbert (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    imageHilbert (Ideal.Quotient.mkₐ K (baseIdeal φ D)) D = imageHilbert φ D := by
  apply le_antisymm <;> apply imageHilbert_le_of_ker_le <;> intro f hf
  · simpa only [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using
      (mem_baseIdeal_iff φ hf).mpr
  · simpa only [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using
      (mem_baseIdeal_iff φ hf).mp
noncomputable def cloud {E : Type*} (z : E → σ → K) : MvPolynomial σ K →ₐ[K] (E → K) :=
  AlgHom.pi fun a ↦ aeval (z a)
section Components
variable {R α ι : Type*} [CommRing R] [IsNoetherianRing R]
noncomputable def components (I : Ideal R) : Finset (Ideal R) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).toFinset
@[simp] lemma mem_components (I Q : Ideal R) : Q ∈ components I ↔ Q ∈ I.minimalPrimes :=
  Set.Finite.mem_toFinset _
noncomputable def eligible (I : Ideal R) (dim : Ideal R → ℕ)
    (E : Finset α) (m : α → Ideal R) (P : Ideal R) : Finset α := by
  classical
  exact E.filter fun a ↦ P ≤ m a ∧ ∀ Q ∈ I.minimalPrimes, Q ≤ m a → dim Q ≤ dim P
omit [IsNoetherianRing R] in
@[simp] lemma mem_eligible (I : Ideal R) (dim : Ideal R → ℕ)
    (E : Finset α) (m : α → Ideal R) (P : Ideal R) (a : α) :
    a ∈ eligible I dim E m P ↔ a ∈ E ∧ P ≤ m a ∧
      ∀ Q ∈ I.minimalPrimes, Q ≤ m a → dim Q ≤ dim P := by
  classical
  exact mem_filter
lemma subset_biUnion_eligible [DecidableEq α] (I : Ideal R) (dim : Ideal R → ℕ)
    (E : Finset α) (m : α → Ideal R) (hm : ∀ a ∈ E, (m a).IsPrime)
    (hI : ∀ a ∈ E, I ≤ m a) : E ⊆ (components I).biUnion (eligible I dim E m) := by
  classical
  intro a ha
  let C := (components I).filter (· ≤ m a)
  have hne : C.Nonempty := by
    let := hm a ha
    obtain ⟨P,hP,hPa⟩ := Ideal.exists_minimalPrimes_le (hI a ha)
    exact ⟨P, mem_filter.mpr ⟨(mem_components _ _).mpr hP,hPa⟩⟩
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image C dim hne
  obtain ⟨hi,hh⟩ := mem_filter.mp hP
  exact mem_biUnion.mpr ⟨P, hi, (mem_eligible ..).mpr
    ⟨ha,hh,fun Q hQ hQa ↦ hmax Q (mem_filter.mpr ⟨(mem_components _ _).mpr hQ,hQa⟩)⟩⟩
lemma pow_le_fac_choose (D j : ℕ) : D ^ j ≤ j.factorial * (D+j).choose j := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  apply (_ : D^j ≤ (D+j+1-j)^j).trans (Nat.pow_sub_le_descFactorial _ _)
  exact Nat.pow_le_pow_left (by omega) _
lemma weight_bound (C : Finset ι) (dim deg : ι → ℕ) (d D H : ℕ)
    (hd : ∀ P ∈ C, dim P ≤ d)
    (hw : ∀ j ≤ d, (∑ P ∈ C with dim P = j, deg P) * (D+j).choose j ≤ H) :
    (∑ P ∈ C, deg P * D ^ dim P) ≤ (d+1) * d.factorial * H := by
  classical
  have hlim (j : ℕ) (hj : j ∈ range (d+1)) :
      (∑ P ∈ C with dim P = j, deg P * D ^ dim P) ≤ d.factorial * H := by
    have hjd : j ≤ d := by simpa using hj
    let s := ∑ P ∈ C with dim P = j, deg P
    calc
      _ = s * D^j := by
        rw [show s = ∑ P ∈ C with dim P = j, deg P from rfl, Finset.sum_mul]
        apply sum_congr rfl; intro P hP; rw [(mem_filter.mp hP).2]
      _ ≤ s * (d.factorial * (D+j).choose j) := by
        gcongr; exact (pow_le_fac_choose _ _).trans (Nat.mul_le_mul_right _ (Nat.factorial_le hjd))
      _ = d.factorial * (s * (D+j).choose j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hw _ hjd)
  have hf := sum_fiberwise_of_maps_to (t := range (d+1)) (g := dim)
    (fun P (hP : P ∈ C) ↦ mem_range.mpr (Nat.lt_succ_of_le (hd P hP)))
    (fun P ↦ deg P * D ^ dim P)
  rw [← hf]
  exact (sum_le_sum hlim).trans_eq (by simp [mul_assoc])
lemma card_mul_le_of_component_bounds (I : Ideal R) (dim deg : Ideal R → ℕ)
    (E : Finset α) (m : α → Ideal R) (hm : ∀ a ∈ E, (m a).IsPrime) (hI : ∀ a ∈ E, I ≤ m a)
    (d D B M H : ℕ) (hd : ∀ P ∈ components I, dim P ≤ d)
    (hw : ∀ j ≤ d, (∑ P ∈ components I with dim P = j, deg P) * (D+j).choose j ≤ H)
    (hocc : ∀ P ∈ components I, (eligible I dim E m P).card * M ≤ B * (deg P * D ^ dim P)) :
    E.card * M ≤ B * ((d+1) * d.factorial * H) := by
  classical
  have hcover := card_le_card (subset_biUnion_eligible I dim E m hm hI)
  calc
    _ ≤ (∑ P ∈ components I, (eligible I dim E m P).card) * M :=
      Nat.mul_le_mul_right _ (hcover.trans (Finset.card_biUnion_le (s := components I) (t := eligible I dim E m)))
    _ = ∑ P ∈ components I, (eligible I dim E m P).card * M := sum_mul ..
    _ ≤ ∑ P ∈ components I, B * (deg P * D ^ dim P) := sum_le_sum hocc
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (weight_bound _ _ _ _ _ _ hd hw)
end Components
theorem base_rank_bound {α : Type*}
    (φ : MvPolynomial σ K →ₐ[K] A) (D C d B M : ℕ)
    (dim deg : Ideal (MvPolynomial σ K) → ℕ) (E : Finset α)
    (m : α → Ideal (MvPolynomial σ K)) (hm : ∀ a ∈ E, (m a).IsPrime)
    (hcar : ∀ a ∈ E, RingHom.ker φ ≤ m a)
    (hd : ∀ P ∈ components (baseIdeal φ D), dim P ≤ d)
    (hw : ∀ j ≤ d, (∑ P ∈ components (baseIdeal φ D) with dim P = j, deg P) * (D+j).choose j ≤
      imageHilbert (Ideal.Quotient.mkₐ K (baseIdeal φ D)) (C*D))
    (hocc : ∀ P ∈ components (baseIdeal φ D), (eligible (baseIdeal φ D) dim E m P).card * M ≤
      B * (deg P * D^dim P)) :
    E.card * M ≤ (B * (d+1) * d.factorial * (C*(Fintype.card σ+1)+1)^Fintype.card σ) *
      imageHilbert φ D := by
  have h := card_mul_le_of_component_bounds _ _ _ E m hm
    (fun a ha ↦ (baseIdeal_le φ D).trans (hcar a ha)) d D B M _ hd hw hocc
  have hscale := imageHilbert_mul_le (Ideal.Quotient.mkₐ K (baseIdeal φ D)) C D
  rw [baseIdeal_eq_hilbert] at hscale
  refine h.trans ((Nat.mul_le_mul_left B (Nat.mul_le_mul_left _ hscale)).trans_eq ?_)
  ring
noncomputable def row (D : ℕ) (x : σ → K) : Module.Dual K (restrictTotalDegree σ K D) :=
  (aeval x).toLinearMap.domRestrict _
omit [Fintype σ] in
lemma cloud_hilbert_eq_row_rank {α : Type*} [Finite α] (D : ℕ) (z : α → σ → K) :
    imageHilbert (cloud z) D =
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ row D (z a)))) := by
  classical
  let V := restrictTotalDegree σ K D
  let f := (cloud z).toLinearMap.domRestrict V
  let b := (Pi.basisFun K α).dualBasis
  have hrow : (fun a ↦ row D (z a)) = f.dualMap ∘ b := by
    funext a; ext p
    change (aeval (z a)) p.1 = ((Pi.basisFun K α).dualBasis a) (f p)
    rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
    rfl
  rw [hrow, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range]
  change Module.finrank K (Submodule.map (cloud z).toLinearMap V) = _
  rw [← LinearMap.range_domRestrict]
end Erdos1083.BaseSupport
end File_BaseSupport

section File_PacketForcing
/-  # Polynomial forcing on codimension-one subspaces -/
noncomputable section
open scoped Polynomial
namespace Erdos1083.PacketForcing
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]
def LineDegreeLE (D : ℕ) (f : E → K) : Prop :=
  ∀ x v : E, ∃ p : Polynomial K, p.natDegree ≤ D ∧ ∀ t : K, p.eval t = f (x + t • v)
theorem LineDegreeLE.comp {D : ℕ} {f : F → K} (hf : LineDegreeLE D f)
    (L : E →ₗ[K] F) : LineDegreeLE D (f ∘ L) := by
  intro x v
  obtain ⟨p, hp, h⟩ := hf (L x) (L v)
  exact ⟨p, hp, fun t => by simpa using h t⟩
theorem LineDegreeLE.eval {σ : Type*} (p : MvPolynomial σ K) :
    LineDegreeLE p.totalDegree (fun x => MvPolynomial.eval x p) := by
  classical
  intro x v
  let L (i : σ) : Polynomial K := Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
  refine ⟨MvPolynomial.eval₂ Polynomial.C L p, ?_, ?_⟩
  · have hL (i : σ) : (L i).natDegree ≤ 1 := by
      dsimp [L]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    rw [MvPolynomial.eval₂_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    calc
      _ ≤ (Polynomial.C (p.coeff a)).natDegree + (∏ i ∈ a.support, L i ^ a i).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ ∑ i ∈ a.support, a i := by
        simp only [Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_prod_le ..).trans <| Finset.sum_le_sum fun i hi => ?_
        simpa using (Polynomial.natDegree_pow_le (p := L i) (n := a i)).trans
          (Nat.mul_le_mul_left _ (hL i))
      _ ≤ _ := MvPolynomial.le_totalDegree ha
  · intro t
    change Polynomial.eval t _ = MvPolynomial.eval (x + t • v) p
    rw [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, L, mul_comm]
theorem exists_injective_eval [Infinite K] {ι : Type*} [Finite ι]
    (s : ι → E →ₗ[K] K) (h : Function.Injective s) :
    ∃ w : E, Function.Injective (fun i => s i w) := by
  classical
  let J := {z : ι × ι // z.1 ≠ z.2}
  let t (j : J) := s j.1.1 - s j.1.2
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun j : J => (t j).ker)
    (fun j htop => j.2 (h (sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop))))
  refine ⟨w, fun i j hij => ?_⟩
  by_contra hne
  apply hw ⟨(i,j), hne⟩
  exact sub_eq_zero.mpr hij
theorem hyperplane_card_le [Infinite K] {ι : Type*} [Fintype ι] {D : ℕ}
    (f : E → K) (hd : LineDegreeLE D f) (h₀ : ∃ x, f x ≠ 0)
    (ℓ : ι → E →ₗ[K] K) (hker : Function.Injective (fun i => (ℓ i).ker))
    (hvan : ∀ i x, ℓ i x = 0 → f x = 0) : Fintype.card ι ≤ D := by
  classical
  obtain ⟨x, hx⟩ := h₀
  have ha (i : ι) : ℓ i x ≠ 0 := fun h => hx (hvan i x h)
  let s (i : ι) : E →ₗ[K] K := (ℓ i x)⁻¹ • ℓ i
  have hs (i : ι) : s i x = 1 := by simp [s, ha i]
  have hsker (i : ι) : (s i).ker = (ℓ i).ker := LinearMap.ker_smul _ _ (inv_ne_zero (ha i))
  let so (i : Option ι) : E →ₗ[K] K := i.elim 0 s
  have hso : Function.Injective so := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => simpa [so, hs] using congrArg (fun g : E →ₗ[K] K => g x) hij
    | some i =>
      cases j with
      | none => simpa [so, hs] using congrArg (fun g : E →ₗ[K] K => g x) hij
      | some j =>
        exact congrArg some (hker (by simpa [← hsker, so] using congrArg LinearMap.ker hij))
  obtain ⟨v, hv⟩ := exists_injective_eval so hso
  have hvinj : Function.Injective (fun i => s i v) := by
    intro i j h
    exact Option.some.inj (hv (a₁ := some i) (a₂ := some j) h)
  have hvne (i : ι) : s i v ≠ 0 := fun h => Option.some_ne_none i (hv (a₁ := some i) (a₂ := none) h)
  obtain ⟨p, hp, hev⟩ := hd x v
  have hpne : p ≠ 0 := by
    intro h
    have he := hev 0
    simp [h] at he
    exact hx he.symm
  let τ (i : ι) := -(s i v)⁻¹
  have hτ (i : ι) : ℓ i (x + τ i • v) = 0 := by
    have h : s i (x + τ i • v) = 0 := by simp [τ, hs, hvne]
    simpa [s, ha] using h
  have hr (i : ι) : τ i ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hpne).mpr
    change p.eval _ = 0
    rw [hev, hvan i _ (hτ i)]
  calc
    Fintype.card ι = Finset.univ.card := rfl
    _ ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn τ (fun i hi => hr i)
      intro i hi j hj h
      exact hvinj (by simpa [τ] using h)
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ ≤ D := hp
end Erdos1083.PacketForcing
end
end File_PacketForcing

section File_PacketClosure
/-  # From interpolation in one fiber to small polynomial closure of linear packets -/
noncomputable section
namespace Erdos1083.PacketClosure
open MvPolynomial Module
variable {K σ τ Z : Type*} [Field K]
def graph (g : τ → MvPolynomial σ K) : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K :=
  aeval (Sum.elim X g)
@[simp] theorem graph_inl (g : τ → MvPolynomial σ K) (f : MvPolynomial σ K) :
    graph g (rename Sum.inl f) = f := by
  suffices (graph g).comp (rename Sum.inl) = AlgHom.id K _ by
    exact DFunLike.congr_fun this f
  ext; simp [graph]
@[simp] theorem graph_inr (g : τ → MvPolynomial σ K) (f : MvPolynomial τ K) :
    graph g (rename Sum.inr f) = (aeval g) f := by
  suffices (graph g).comp (rename Sum.inr) = aeval g by exact DFunLike.congr_fun this f
  ext; simp [graph]
lemma graph_degree (g : τ → MvPolynomial σ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (f : MvPolynomial (σ ⊕ τ) K) : (graph g f).totalDegree ≤ f.totalDegree := by
  classical
  let l : σ ⊕ τ → MvPolynomial σ K := Sum.elim X g
  have hl (i) : (l i).totalDegree ≤ 1 := by cases i with
    | inl q => exact le_of_eq (totalDegree_X q)
    | inr j => exact hg j
  have mon (a : σ ⊕ τ →₀ ℕ) (c : K) : ((graph g) (monomial a c)).totalDegree ≤ a.sum (fun _ x => x) := by
    change ((bind₁ l) (monomial a c)).totalDegree ≤ _
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans <| by
      have := Nat.mul_le_mul_left (a j) (hl j)
      simpa [mul_comm] using this
  conv_lhs => rw [as_sum f, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun j hj => (mon j _).trans (le_totalDegree hj)
lemma eval_graph (g : τ → MvPolynomial σ K) (f : MvPolynomial (σ ⊕ τ) K) (q : σ → K) :
    eval q (graph g f) = eval (Sum.elim q (fun j => eval q (g j))) f := by
  change ((eval q).comp (graph g).toRingHom) f = _
  congr 1
  ext a <;> first | cases a <;> simp [graph] | simp [graph]
def Captured (g : Z → τ → MvPolynomial σ K) (B : Finset Z) (D : ℕ) (z : Z) :=
  ∀ W : MvPolynomial (σ ⊕ τ) K, W.totalDegree ≤ D →
    (∀ b ∈ B, graph (g b) W = 0) → graph (g z) W = 0
theorem card_le_of_single_fiber [Fintype σ] {g : Z → τ → MvPolynomial σ K}
    {A B : Finset Z} [DecidableEq Z] {D : ℕ}
    (hlin : ∀ b ∈ B, ∀ j, (g b j).totalDegree ≤ 1)
    (hcl : ∀ z ∈ A, Captured g B (2*D) z) {q : σ → K}
    (P : A → MvPolynomial (σ ⊕ τ) K) (hp : ∀ i, (P i).totalDegree ≤ D)
    (hsep : ∀ i j : A, eval q (graph (g i) (P j)) = if i=j then 1 else 0) :
    A.card ≤ (2*(Fintype.card σ+1)+1)^Fintype.card σ * B.card := by
  classical
  let V (n : ℕ) := restrictTotalDegree σ K n
  let W (a : A → V D) : MvPolynomial (σ ⊕ τ) K := ∑ i, (rename Sum.inl (a i).val) * P i
  have hW (a : A → V D) : (W a).totalDegree ≤ 2*D := by
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    have hv := (mem_restrictTotalDegree _ _ _).mp (a i).prop
    exact (Nat.add_le_add ((totalDegree_rename_le _ _).trans hv) (hp i)).trans_eq (two_mul D).symm
  let L : (A → V D) →ₗ[K] (B → V (2*D)) := {
    toFun := fun a b => ⟨graph (g b) (W a), (mem_restrictTotalDegree _ _ _).mpr
      ((graph_degree _ (hlin b b.prop) _).trans (hW a))⟩
    map_add' := fun v w => by ext1 b; apply Subtype.ext; simp [W, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c v => by ext1 b; apply Subtype.ext; simp [W, Finset.smul_sum]
  }
  let M : Matrix A A (MvPolynomial σ K) := fun i j => graph (g i) (P j)
  have hM : M.det ≠ 0 := by
    have e : (eval q).mapMatrix M = 1 := by
      ext i j
      change eval q (M i j) = (1 : Matrix A A K) i j
      rw [Matrix.one_apply]
      exact hsep i j
    intro h
    have H := congrArg Matrix.det e
    rw [← (eval q).map_det, h, map_zero, Matrix.det_one] at H
    exact zero_ne_one H
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro a ha
    have hb (b : Z) (hm : b ∈ B) : graph (g b) (W a) = 0 :=
      congrArg Subtype.val (congrFun ha ⟨b,hm⟩)
    have hc (i : A) : graph (g i) (W a) = 0 := hcl i i.prop _ (hW a) hb
    have hmul : M.mulVec (fun i => (a i).val) = 0 := by
      ext1 i
      simpa only [W,map_sum,map_mul,graph_inl,Matrix.mulVec,dotProduct,M,mul_comm,Pi.zero_apply]
        using hc i
    have hcol := (Matrix.mulVec_injective_of_det_ne_zero hM) (hmul.trans M.mulVec_zero.symm)
    ext1 i
    exact Subtype.ext (congrFun hcol i)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hd
  let k := (2*(Fintype.card σ+1)+1)^Fintype.card σ
  have hdouble : finrank K (V (2*D)) ≤ k * finrank K (V D) := by
    have := Hilbert.imageHilbert_mul_le (AlgHom.id K (MvPolynomial σ K)) 2 D
    change finrank K ((V (2*D)).map LinearMap.id) ≤ k * finrank K ((V D).map LinearMap.id) at this
    rw [Submodule.map_id, Submodule.map_id] at this
    exact this
  have hpos : 0 < finrank K (V D) := by
    apply Module.finrank_pos_iff.mpr
    apply nontrivial_of_ne (⟨1,(mem_restrictTotalDegree _ _ _).mpr (by simp)⟩ : V D) 0
    exact fun h => one_ne_zero (congrArg Subtype.val h)
  exact Nat.le_of_mul_le_mul_right (by nlinarith [Nat.mul_le_mul_left B.card hdouble] :
    A.card * finrank K (V D) ≤ k*B.card * finrank K (V D)) hpos
def SingleFrameSplit [DecidableEq Z] (g : Z → τ → MvPolynomial σ K) (U : Finset Z) (k D : ℕ) :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧
    ∃ (q : σ → K) (P : A → MvPolynomial τ K), (∀ i, (P i).totalDegree ≤ D) ∧
      ∀ i j : A, eval (fun h => eval q (g i h)) (P j) = if i.val=j.val then 1 else 0
theorem small_graph_closure [Fintype σ] {g : Z → τ → MvPolynomial σ K}
    {U B : Finset Z} [DecidableEq Z] {k D : ℕ}
    (hlin : ∀ b ∈ B, ∀ j, (g b j).totalDegree ≤ 1) (hs : SingleFrameSplit g U k D) :
    ∃ C ⊆ U, C.card ≤ (k * (2*(Fintype.card σ+1)+1)^Fintype.card σ) * B.card ∧
      ∀ z ∈ U\C, ∃ W : MvPolynomial (σ ⊕ τ) K, W.totalDegree ≤ 2*D ∧
        (∀ b ∈ B, graph (g b) W = 0) ∧ graph (g z) W ≠ 0 := by
  classical
  let C := U.filter (Captured g B (2*D))
  refine ⟨C,Finset.filter_subset _ _,?_,?_⟩
  · obtain ⟨A,hA,hc,q,P,hdeg,he⟩ := hs C (Finset.filter_subset _ _)
    have cap (z) (hz : z ∈ A) : Captured g B (2*D) z := (Finset.mem_filter.mp (hA hz)).2
    have hA' := card_le_of_single_fiber hlin cap (q := q) (fun j => rename Sum.inr (P j))
      (fun j => (totalDegree_rename_le _ _).trans (hdeg j))
    have hd (i j : A) : eval q (graph (g i) (rename Sum.inr (P j))) = if i=j then 1 else 0 := by
      rw [eval_graph,eval_rename]
      change eval (fun h => eval q (g i h)) (P j) = _
      rw [he i j]
      by_cases h : i=j
      · simp only [h, if_true]
      · rw [if_neg h, if_neg (fun hh => h (Subtype.ext hh))]
    exact hc.trans ((Nat.mul_le_mul_left k (hA' hd)).trans_eq (Nat.mul_assoc _ _ _).symm)
  · intro z hz
    have h : ¬ Captured g B (2*D) z := fun h => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,h⟩)
    simpa only [Captured, not_forall, exists_prop] using h
end Erdos1083.PacketClosure
end
end File_PacketClosure

section File_MetricSelectors
/-
# Polynomial restrictions to a product of few-distance sets
The distance-interpolating polynomial and its degree/evaluation lemmas are adapted
from `LeanPool.BannaiBannaiStanton.BoundOnDistanceSet` (Apache 2.0, copyright
2026 Antoine du Fresne von Hohenesche). Using one such factor in each coordinate
gives degree at most `4 * q` for delta functions on the *product* of two
`q`-distance sets. In contrast the product may itself have `q^2` distances.
-/
open MvPolynomial
open scoped EuclideanGeometry
namespace Erdos1083.MetricSelectors
noncomputable section
variable {d : ℕ}
private def squareDist (y : ℝ^d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, (X i - C (y i)) ^ 2
private def kernelPoly (A : Finset (ℝ^d)) (y : ℝ^d) : MvPolynomial (Fin d) ℝ :=
  ∏ r ∈ distanceSet A, (C (r ^ 2) - squareDist y)
private theorem degree_squareDist (y : ℝ^d) : (squareDist y).totalDegree ≤ 2 := by
  apply (totalDegree_finsetSum _ _).trans
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
  intro i
  apply (totalDegree_pow _ _).trans
  rw [mul_le_iff_le_one_right Nat.zero_lt_two]
  apply (totalDegree_sub _ _).trans
  simp
private theorem degree_kernelPoly (A : Finset (ℝ^d)) (y : ℝ^d) :
    (kernelPoly A y).totalDegree ≤ 2 * distinctDistances A := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _r ∈ distanceSet A, 2 := by
      apply Finset.sum_le_sum
      intro r hr
      apply (totalDegree_sub _ _).trans
      simpa only [totalDegree_C, zero_le, sup_of_le_right] using degree_squareDist y
    _ = _ := by simp [distinctDistances, mul_comm]
private theorem kernelPoly_self (A : Finset (ℝ^d)) (y : ℝ^d) :
    eval y (kernelPoly A y) ≠ 0 := by
  have h : (0 : ℝ) ∉ distanceSet A := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨x,y⟩, hxy, hz⟩
    exact (Finset.mem_offDiag.mp hxy).2.2 (dist_eq_zero.mp hz)
  simpa [kernelPoly, squareDist, Finset.prod_eq_zero_iff] using h
private theorem kernelPoly_other (A : Finset (ℝ^d)) {x y : ℝ^d} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : eval x (kernelPoly A y) = 0 := by
  have hd : dist x y ∈ distanceSet A := Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  simp only [kernelPoly, squareDist, map_prod, map_sub, map_pow, eval_C, map_sum, eval_X,
    Finset.prod_eq_zero_iff]
  refine ⟨dist x y, hd, ?_⟩
  rw [PiLp.dist_sq_eq_of_L2, sub_eq_zero]
  congr with i
  rw [sq_eq_sq_iff_abs_eq_abs, abs_dist]; rfl
def Deltas {ι σ : Type*} (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    (x : ι → σ → Ω) (D : ℕ) : Prop :=
  ∀ i, ∃ p : MvPolynomial σ K, p.totalDegree ≤ D ∧ aeval (x i) p = 1 ∧
    ∀ j, i ≠ j → aeval (x j) p = 0
theorem Deltas.comp {K Ω ι ι' σ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {x : ι → σ → Ω} {D} (h : Deltas K x D) (f : ι' → ι) (hf : Function.Injective f) :
    Deltas K (x ∘ f) D := by
  intro i
  obtain ⟨p, hdeg, hone, hzero⟩ := h (f i)
  exact ⟨p, hdeg, hone, fun j hj => hzero (f j) (hf.ne hj)⟩
theorem euclidean (K : Type*) [Field K] [Algebra ℝ K] (P : Finset (ℝ^d)) :
    Deltas K (fun a : P => algebraMap ℝ K ∘ (a.1 : Fin d → ℝ)) (2 * distinctDistances P) := by
  intro a
  let e := algebraMap ℝ K
  let f := kernelPoly P a.1
  let p := (eval a.1 f)⁻¹ • f
  have hp : p.totalDegree ≤ 2 * distinctDistances P :=
    (totalDegree_smul_le _ _).trans (degree_kernelPoly _ _)
  refine ⟨MvPolynomial.map e p, (Finset.sup_mono (support_map_subset e p)).trans hp, ?_, ?_⟩
  · change eval (e ∘ (a.1 : Fin d → ℝ)) (MvPolynomial.map e p) = 1
    rw [← MvPolynomial.map_eval]
    simp [p, smul_eval, kernelPoly_self P a.1, f]
  · intro b hne
    change eval (e ∘ (b.1 : Fin d → ℝ)) (MvPolynomial.map e p) = 0
    rw [← MvPolynomial.map_eval]
    have hb := kernelPoly_other P b.2 a.2 (Subtype.coe_ne_coe.mpr hne.symm)
    simp [p, smul_eval, hb, f]
theorem Deltas.prod {K Ω ι ι' σ τ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {x : ι → σ → Ω} {y : ι' → τ → Ω} {D D'} (hx : Deltas K x D) (hy : Deltas K y D') :
    Deltas K (fun z : ι × ι' => Sum.elim (x z.1) (y z.2)) (D + D') := by
  intro a
  obtain ⟨p, hp, hone, hzero⟩ := hx a.1
  obtain ⟨q, hq, hone', hzero'⟩ := hy a.2
  refine ⟨rename Sum.inl p * rename Sum.inr q,
    (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le _ _).trans hp)
      ((totalDegree_rename_le _ _).trans hq)), ?_, ?_⟩
  · simp [aeval_rename, hone, hone', Function.comp_def]
  · intro b hb
    rcases not_and_or.mp (hb ∘ Prod.ext_iff.mpr) with h|h
    · simp [aeval_rename, hzero _ h, Function.comp_def]
    · simp [aeval_rename, hzero' _ h, Function.comp_def]
theorem euclidean_pairs (K : Type*) [Field K] [Algebra ℝ K] (P : Finset (ℝ^d))
    (E : Finset ((ℝ^d) × (ℝ^d))) (hE : E ⊆ P ×ˢ P) :
    Deltas K (fun e : E => Sum.elim (algebraMap ℝ K ∘ (e.1.1 : Fin d → ℝ))
      (algebraMap ℝ K ∘ (e.1.2 : Fin d → ℝ))) (4 * distinctDistances P) := by
  let f (e : E) : P × P := ⟨⟨_, (Finset.mem_product.mp (hE e.2)).1⟩, ⟨_, (Finset.mem_product.mp (hE e.2)).2⟩⟩
  have hf : Function.Injective f := by
    intro e e' h
    exact Subtype.ext <| Prod.ext (congrArg (fun z : P × P => z.1.1) h)
      (congrArg (fun z : P × P => z.2.1) h)
  rw [show 4 * distinctDistances P = 2 * distinctDistances P + 2 * distinctDistances P by omega]
  exact ((euclidean K P).prod (euclidean K P)).comp f hf
end
end Erdos1083.MetricSelectors
end File_MetricSelectors

section File_IntrinsicPointRank
/-  # Ordinary rank of a class of physical point pairs -/
namespace Erdos1083.IntrinsicPointRank
open MvPolynomial SphericalCoordinates
def rev {σ τ F : Type*} (v : σ ⊕ τ → F) : τ ⊕ σ → F :=
  Sum.elim (fun j => v (.inr j)) (fun i => v (.inl i))
private theorem rev_comp_swap {σ τ F : Type*} (v : σ ⊕ τ → F) : rev v ∘ Sum.swap = v := by
  funext i
  cases i <;> rfl
theorem selects_rev {α σ τ F : Type*} [Field F] {x : α → σ ⊕ τ → F} {Q : Finset α} {D : ℕ}
    (h : Selects x Q D) : Selects (fun q => rev (x q)) Q D := by
  intro a ha
  obtain ⟨f, hd, h1, h0⟩ := h a ha
  refine ⟨rename Sum.swap f, (totalDegree_rename_le _ _).trans hd, ?_, ?_⟩
  · simpa only [eval_rename, rev_comp_swap] using h1
  · intro b hb hba
    simpa only [eval_rename, rev_comp_swap] using h0 b hb hba
theorem selects_iff_deltas {α σ F : Type*} [Field F] {x : α → σ → F} {Q : Finset α}
    {D : ℕ} : Selects x Q D ↔ MetricSelectors.Deltas F (fun q : Q => x q.val) D := by
  constructor
  · intro h i
    obtain ⟨f, hd, h1, h0⟩ := h i.val i.property
    exact ⟨f, hd, h1, fun j hij => h0 j.val j.property (fun e => hij (Subtype.ext e.symm))⟩
  · intro h a ha
    obtain ⟨f, hd, h1, h0⟩ := h ⟨a, ha⟩
    exact ⟨f, hd, h1, fun b hb hba => h0 ⟨b, hb⟩ (fun e => hba (congrArg Subtype.val e).symm)⟩
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
theorem card_le_finrank_of_selects {α σ F : Type*} [Finite σ] [Field F] {x : α → σ → F}
    {Q : Finset α} {D : ℕ} (h : Selects x Q D) (ρ : F →+* K) (φ : MvPolynomial σ K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ x q) : MvPolynomial σ K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  apply (h.extend ρ).card_le_image φ
  intro f hf q hq
  exact RingHom.mem_ker.mp (hk q hq (RingHom.mem_ker.mpr hf))
variable {d : ℕ}
abbrev euclideanCoord (q : E d × E d) : Coord d → ℝ :=
  Sum.elim (q.2 : Fin d → ℝ) (q.1 : Fin d → ℝ)
noncomputable abbrev wittCoord (R : Frame d) (q : E (d+1) × E (d+1)) : Coord d → ℝ :=
  Sum.elim (affine R q).2 (affine R q).1
theorem euclidean (P : Finset (E d)) (Q : Finset (E d × E d)) (hQ : Q ⊆ P ×ˢ P)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ euclideanCoord q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K
      ((restrictTotalDegree (Coord d) K (4 * distinctDistances P)).map φ.toLinearMap) := by
  have h : Selects (fun q : E d × E d => Sum.elim q.1.ofLp q.2.ofLp) Q (4 * distinctDistances P) :=
    selects_iff_deltas.mpr (MetricSelectors.euclidean_pairs ℝ P Q hQ)
  exact card_le_finrank_of_selects (selects_rev h) ρ φ hk
theorem witt_of_pair_selects {R : Frame d} {Q : Finset (E (d+1) × E (d+1))} {D : ℕ}
    (h : Selects (pairPoint R) Q D) (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ wittCoord R q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K ((restrictTotalDegree (Coord d) K D).map φ.toLinearMap) :=
  card_le_finrank_of_selects (selects_rev h) ρ φ hk
theorem witt {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (Q : Finset (E (d+1) × E (d+1))) (hQ : Q ⊆ P ×ˢ P)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Q, RingHom.ker φ.toRingHom ≤
      RingHom.ker (aeval (ρ ∘ wittCoord R q) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom) :
    Q.card ≤ Module.finrank K
      ((restrictTotalDegree (Coord d) K (8 * distinctDistances P)).map φ.toLinearMap) := by
  have hn : NoAntipodes P := by
    intro x hx hneg
    apply hg.pair x hx (-x) hneg
    change (R x) 0 + (R (-x)) 0 = 0
    simp
  have hs := selects_site_metric hp hn R hg.site
  apply witt_of_pair_selects ?_ ρ φ hk
  simpa only [show 2 * (2 * distinctDistances P + 2 * distinctDistances P) =
    8 * distinctDistances P by omega] using
    selects_pair hp (fun _ h => h) (fun _ h => h) hg R R hg.site hg.site hs hs Q hQ
end Erdos1083.IntrinsicPointRank
end File_IntrinsicPointRank

section File_IntrinsicSphereRay
/-  # Rank of a bag of owned spherical rays -/
namespace Erdos1083.IntrinsicSphereRay
open MvPolynomial SphericalCoordinates AngularFieldRank
export IntrinsicPointRank (rev)
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
private theorem image_comp_rename_le {σ τ : Type*} (r : σ → τ)
    (φ : MvPolynomial τ K →ₐ[K] A) (D : ℕ) :
    (restrictTotalDegree σ K D).map (φ.comp (rename r)).toLinearMap ≤
      (restrictTotalDegree τ K D).map φ.toLinearMap := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨rename r f, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_rename_le r f).trans ((mem_restrictTotalDegree _ _ _).mp hf)), rfl⟩
private theorem eval_swap_zero {σ τ : Type*} (v : σ ⊕ τ → ℝ) (ρ : ℝ →+* K)
    (φ : MvPolynomial (τ ⊕ σ) K →ₐ[K] A)
    (hk : ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ rev v)) : MvPolynomial (τ ⊕ σ) K →ₐ[K] K).toRingHom)
    (f : MvPolynomial (σ ⊕ τ) K) (hf : (φ.comp (rename Sum.swap)) f = 0) (t : ℝ) :
    eval (ρ ∘ (t • v)) f = 0 := by
  have h := RingHom.mem_ker.mp (hk (ρ t) (show rename Sum.swap f ∈ RingHom.ker φ.toRingHom from
    RingHom.mem_ker.mpr hf))
  change eval (ρ t • (ρ ∘ rev v)) (rename Sum.swap f) = 0 at h
  rw [eval_rename] at h
  have e : (ρ t • (ρ ∘ rev v)) ∘ Sum.swap = ρ ∘ (t • v) := by
    funext i
    cases i <;> simp [Function.comp_def, rev]
  rwa [e] at h
variable {d : ℕ}
open Classical in
theorem rank {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ P ×ˢ P)
    (he : ∀ q ∈ Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q ∈ Z, q.1 ∈ B) {M : ℕ}
    (hcap : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Fin d ⊕ Fin d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ rev (pairPoint R q - pairPoint R p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  have H := angular_mark_rank hp hn hg ha Z hZ he hne B hB hcap hs ht ρ
    (φ.comp (rename Sum.swap)) (fun f hf q hq t => eval_swap_zero _ ρ φ (hk q hq) f hf t) k
  exact H.trans (Nat.mul_le_mul_left M (Submodule.finrank_mono (image_comp_rename_le Sum.swap φ _)))
theorem marginal_comp {ι ι' σ F : Type*} [Field F] {x : ι → σ → F} {D : ℕ}
    (h : Marginal x D) (e : ι' → ι) : Marginal (x ∘ e) D := by
  intro i
  obtain ⟨f, hd, h1, h0⟩ := h (e i)
  exact ⟨f, hd, h1, fun j => h0 (e j)⟩
open Classical in
theorem rank_of_subset {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    {Q : Finset (E (d+1) × E (d+1))} (hQ : Q ⊆ P ×ˢ P)
    (he : ∀ q ∈ Q, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Q, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q ∈ Q, q.1 ∈ B) {M : ℕ}
    (hcap : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Q => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Q => (radial p.2 q.val.2).ofLp) Dv)
    (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ Q)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Fin d ⊕ Fin d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ rev (pairPoint R q - pairPoint R p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  let e (q : Z) : Q := ⟨q.val, hZ q.property⟩
  exact rank hp hn hg ha Z (hZ.trans hQ) (fun q h => he q (hZ h)) (fun q h => hne q (hZ h)) B
    (fun q h => hB q (hZ h)) hcap (marginal_comp hs e) (marginal_comp ht e) ρ φ hk k
end Erdos1083.IntrinsicSphereRay
end File_IntrinsicSphereRay

section File_IntrinsicEuclideanRay
/-  # Intrinsic sample rank on Euclidean endpoint rays -/
namespace Erdos1083.IntrinsicEuclideanRay
open MvPolynomial SphericalCoordinates AngularFieldRank IntrinsicPointRank
open scoped RealInnerProductSpace
variable {d : ℕ}
noncomputable abbrev dir (p q : E d) : E d := ‖q - p‖⁻¹ • (q - p)
private noncomputable abbrev dirs (p q : E d × E d) := (dir p.1 q.1, dir p.2 q.2)
private theorem norm_eq {p q : E d × E d} (h : dist p.1 q.1 = dist p.2 q.2) :
    ‖q.1 - p.1‖ = ‖q.2 - p.2‖ := by simpa only [← dist_eq_norm, dist_comm] using h
private theorem reconstruct (p q : E d) : ‖q - p‖ • dir p q = q - p := by
  by_cases h : q = p
  · simp [h]
  · simp [dir, smul_smul, sub_ne_zero.mpr h]
private theorem dir_sum_sq {p q : E d} (h : p ≠ q) : ∑ j, (dir p q j)^2 = 1 := by
  have hnorm : ‖dir p q‖ = 1 := by simp [dir, norm_smul, sub_ne_zero.mpr h.symm]
  have hs := real_inner_self_eq_norm_sq (dir p q)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hnorm] at hs
  simpa [dotProduct, sq] using hs
open Classical in
private theorem mass (p : E d × E d) (Z : Finset (E d × E d))
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) (M : ℕ)
    (hc : ∀ u, (B.filter (fun x => dir p.1 x = u)).card ≤ M) :
    Z.card ≤ M * (Z.image (dirs p)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro u _
  apply le_trans (Finset.card_le_card_of_injOn Prod.fst _ _) (hc u.1)
  · intro q hq
    have h := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hB _ h.1, congrArg Prod.fst h.2⟩
  · intro q hq z hz h1
    obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    have hν : dir p.2 q.2 = dir p.2 z.2 := congrArg Prod.snd (hq'.trans hz'.symm)
    have hlength : ‖q.2-p.2‖ = ‖z.2-p.2‖ := by rw [← norm_eq (he q hq), ← norm_eq (he z hz), h1]
    exact Prod.ext h1 <| sub_left_inj.mp <| (reconstruct p.2 q.2).symm.trans (by rw [hlength,hν,reconstruct])
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
open Classical in
theorem rank (p : E d × E d) (Z : Finset (E d × E d))
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) {M : ℕ}
    (hc : ∀ u, (B.filter (fun x => dir p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (dir p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ (euclideanCoord q - euclideanCoord p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let W := Z.image (dirs p)
  have hchoice (i : W) : ∃ a : Z, dirs p a = i.1 := by
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp i.property
    exact ⟨⟨a,ha⟩,e⟩
  choose a ha using hchoice
  let ζ (i : W) := euclideanCoord (a i) - euclideanCoord p
  let c (i : W) := ‖(a i).val.1 - p.1‖⁻¹
  let u (i : W) := (dir p.1 (a i).val.1).ofLp
  let v (i : W) := (dir p.2 (a i).val.2).ofLp
  let U : (Coord d → ℝ) →ₗ[ℝ] V d := LinearMap.pi fun i => LinearMap.proj (.inr i)
  let V' : (Coord d → ℝ) →ₗ[ℝ] V d := LinearMap.pi fun j => LinearMap.proj (.inl j)
  have hU (i : W) : U (c i • ζ i) = u i := rfl
  have hV (i : W) : V' (c i • ζ i) = v i := by
    dsimp only [c]
    rw [norm_eq (he _ (a i).2)]
    rfl
  have hi : Function.Injective (fun i => (u i,v i)) := by
    intro i j eq
    apply Subtype.ext
    rw [← ha i, ← ha j]
    exact Prod.ext (WithLp.ofLp_injective _ (congrArg Prod.fst eq)) (WithLp.ofLp_injective _ (congrArg Prod.snd eq))
  have hK (f : MvPolynomial (Coord d) K) (hf : φ f = 0) (i : W) (t : ℝ) : eval (ρ ∘ (t • ζ i)) f = 0 := by
    have h := RingHom.mem_ker.mp <| hk _ (a i).property (ρ t) (RingHom.mem_ker.mpr hf)
    have eq : ρ ∘ (t • ζ i) = ρ t • (ρ ∘ (euclideanCoord (a i) - euclideanCoord p)) := by
      ext j
      simp [Function.comp_def, ζ]
    rw [eq]
    exact h
  have H := recovered_rank (ι := W) (σ := Coord d) (K := ℝ) ζ c u v U V' hU hV
    (fun i => dir_sum_sq (hne _ (a i).property)) hi (IntrinsicSphereRay.marginal_comp hs a)
    (IntrinsicSphereRay.marginal_comp ht a) ρ φ hK k
  refine (Nat.mul_le_mul_right _ (mass p Z he B hB M hc)).trans ?_
  rw [Nat.mul_assoc]
  simpa only [Fintype.card_coe] using Nat.mul_le_mul_left M H
open Classical in
theorem rank_of_subset (p : E d × E d) {Q : Finset (E d × E d)}
    (he : ∀ q∈Q, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Q, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Q, q.1 ∈ B) {M : ℕ}
    (hc : ∀ u, (B.filter (fun x => dir p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Q => (dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Q => (dir p.2 q.val.2).ofLp) Dv)
    (Z : Finset (E d × E d)) (hZ : Z ⊆ Q)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ (euclideanCoord q - euclideanCoord p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  let e (q : Z) : Q := ⟨q.val, hZ q.property⟩
  exact rank p Z (fun q h => he q (hZ h)) (fun q h => hne q (hZ h)) B (fun q h => hB q (hZ h)) hc
    (IntrinsicSphereRay.marginal_comp hs e) (IntrinsicSphereRay.marginal_comp ht e) ρ φ hk k
end Erdos1083.IntrinsicEuclideanRay
end File_IntrinsicEuclideanRay

section File_SampleRegular
/-  # Hereditary physical sample tests, independent of the candidate chart -/
namespace Erdos1083.SampleRegular
open MvPolynomial SphericalCoordinates AngularFieldRank
universe v
variable {α β σ τ K : Type*} [Field K]
noncomputable abbrev atIdeal (z : σ → K) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (aeval z : MvPolynomial σ K →ₐ[K] K).toRingHom
noncomputable abbrev hilb {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (s : ℕ) :=
  Module.finrank K ((restrictTotalDegree σ K s).map φ.toLinearMap)
def PointOn (Q : Finset α) (x : α → σ → K) (s : ℕ) : Prop :=
  ∀ U ⊆ Q, ∀ {A : Type v} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
    (∀ i ∈ U, RingHom.ker φ.toRingHom ≤ atIdeal (x i)) → U.card ≤ hilb φ s
def RayOn (Q : Finset α) (x : α → σ → K) (s toll mult : ℕ) : Prop :=
  ∀ U ⊆ Q, ∀ {A : Type v} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
    (∀ i ∈ U, ∀ t : K, RingHom.ker φ.toRingHom ≤ atIdeal (t • x i)) → U.card*toll ≤ mult*hilb φ s
variable {Q : Finset α} {x : α → σ → K} {s L M : ℕ}
theorem PointOn.recover [Finite τ] (h : PointOn.{v} Q x s) (y : α → τ → K)
    (back : σ → MvPolynomial τ K) (deg : ∀ j, (back j).totalDegree ≤ 1)
    (inv : ∀ i∈Q, ∀ j, aeval (y i) (back j) = x i j) : PointOn.{v} Q y s := by
  intro U hU A _ _ φ hk
  have H := h U hU (φ.comp (aeval back)) (fun i hi f hf => ?_)
  · exact H.trans <| Submodule.finrank_mono (fun _ ⟨f,hf,he⟩ =>
      ⟨aeval back f, (mem_restrictTotalDegree _ _ _).mpr ((FiberRank.subst_totalDegree_le back deg f).trans
        ((mem_restrictTotalDegree _ _ _).mp hf)), he⟩)
  · have h0 := (hk i hi) (show aeval back f ∈ RingHom.ker φ.toRingHom from hf)
    have e := comp_aeval back (aeval (R := K) (y i))
    simp only [inv i (hU hi)] at e
    exact RingHom.mem_ker.mpr <| (DFunLike.congr_fun e f).symm.trans (RingHom.mem_ker.mp h0)
def flip {n : ℕ} (b : Fin (n+1) → K) : Fin (n+1) → K := Fin.cons (-b 0) (Fin.tail b)
def flipTarget {n : ℕ} (z : Coord (n+1) → K) : Coord (n+1) → K :=
  Sum.elim (flip (z ∘ Sum.inl)) (z ∘ Sum.inr)
theorem PointOn.flip_target {d : ℕ} {y : α → Coord (d+1) → K} (h : PointOn.{v} Q y s) :
    PointOn.{v} Q (fun i => flipTarget (y i)) s := by
  let back : Coord (d+1) → MvPolynomial (Coord (d+1)) K := Sum.elim
    (Fin.cons (-X (.inl (0 : Fin (d+1)))) (fun j => X (.inl j.succ))) (fun i => X (.inr i))
  apply h.recover _ back
  · intro i
    cases i with
    | inr i => simp [back]
    | inl i => cases i using Fin.cases <;> simp [back]
  · intro q _ i
    cases i with
    | inr i => simp [back, flipTarget]
    | inl i => cases i using Fin.cases <;> simp [back, flipTarget, flip, Fin.tail]
@[simp] theorem map_flip {k : Type*} [Field k] (μ : k →+* K) {d : ℕ} (z : Fin (d+1) → k) :
    μ ∘ flip z = flip (μ ∘ z) := by funext i; cases i using Fin.cases <;> simp [flip, Function.comp_def, Fin.tail]
@[simp] theorem map_flipTarget {k : Type*} [Field k] (μ : k →+* K) {d : ℕ} (z : Coord (d+1) → k) :
    μ ∘ flipTarget z = flipTarget (μ ∘ z) := by
  rw [flipTarget, Sum.comp_elim, map_flip]
  rfl
variable {d : ℕ}
theorem euclidean_points (P : Finset (E d)) (ρ : ℝ →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => ρ ∘ IntrinsicPointRank.euclideanCoord i) (4*distinctDistances P) :=
  fun U hU {_} _ _ φ hk => IntrinsicPointRank.euclidean P U hU ρ φ hk
theorem spherical_points {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P) (ρ : ℝ →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => ρ ∘ IntrinsicPointRank.wittCoord R i) (8*distinctDistances P) :=
  fun U hU {_} _ _ φ hk => IntrinsicPointRank.witt hp hg U hU ρ φ hk
open Classical in
theorem euclidean_rays (p : E d × E d) {Z : Finset (E d × E d)}
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => IntrinsicEuclideanRay.dir p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (k : ℕ) :
    RayOn.{v} Z (fun q => ρ ∘ (IntrinsicPointRank.euclideanCoord q - IntrinsicPointRank.euclideanCoord p))
      (Du+Dv+2*k) k m := by
  intro U hU A _ _ φ hk
  exact (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans
    (IntrinsicEuclideanRay.rank_of_subset p he hne B hB hc hs ht U hU ρ φ hk k)
open Classical in
theorem spherical_rays {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    {Z : Finset (E (d+1) × E (d+1))} (hZ : Z ⊆ P ×ˢ P)
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (k : ℕ) :
    RayOn.{v} Z (fun q => ρ ∘ (IntrinsicPointRank.wittCoord R q - IntrinsicPointRank.wittCoord R p))
      (Du+Dv+2*k) k m := by
  intro U hU A _ _ φ hk
  apply (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans
  apply IntrinsicSphereRay.rank_of_subset hp hn hg ha hZ he hne B hB hc hs ht U hU ρ φ _ k
  intro q hq t
  have e : IntrinsicPointRank.rev (pairPoint R q - pairPoint R p) =
      IntrinsicPointRank.wittCoord R q - IntrinsicPointRank.wittCoord R p := by funext i; cases i <;> rfl
  rw [e]
  exact hk q hq t
theorem PointOn.bound (h : PointOn.{v} Q x s) (m : ℕ) (hm : 1 ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
      (∀ i∈U, RingHom.ker φ ≤ RingHom.ker (aeval (x i) : MvPolynomial σ K →ₐ[K] K)) →
        U.card ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  exact (h U hU φ hk).trans (Nat.le_mul_of_pos_left _ hm)
theorem RayOn.bound (h : RayOn.{v} Q x s L M) (m : ℕ) (hm : M ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
      (∀ i∈U, ∀ t : K, RingHom.ker φ ≤ RingHom.ker (aeval (t • x i) : MvPolynomial σ K →ₐ[K] K)) →
        U.card*L ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  exact (h U hU φ hk).trans (Nat.mul_le_mul_right _ hm)
variable {k : Type*} [Field k]
theorem RayOn.reg (h : RayOn.{v} Q x s L M) (μ : k →+* K) (u : α → σ → k)
    (match' : ∀ i∈Q, ∃ r : K, r ≠ 0 ∧ μ ∘ u i = r • x i)
    {m : ℕ} (hm : M ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
      (∀ i∈U, ∀ t : K, RingHom.ker φ ≤ RingHom.ker (aeval (t • (μ ∘ u i)) : MvPolynomial σ K →ₐ[K] K)) →
        U.card*L ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  apply h.bound m hm U hU A φ
  intro i hi t
  obtain ⟨r,hr,he⟩ := match' i (hU hi)
  simpa only [he, smul_smul, div_mul_cancel₀ _ hr] using hk i hi (t/r)
private theorem reflected {d : ℕ} {ρ : ℝ →+* k} {μ : k →+* K} (a b : Fin (d+1) → ℝ) :
    μ ∘ Sum.elim (flip (ρ ∘ b)) (ρ ∘ a) =
      flipTarget ((μ.comp ρ) ∘ Sum.elim b a) := by
  funext i
  cases i with
  | inr j => rfl
  | inl j => cases j using Fin.cases <;> simp [flipTarget, flip, Fin.tail, Function.comp_def]
theorem euclidean_root {d : ℕ} (P : Finset (E (d+1))) (ρ : ℝ →+* k) (μ : k →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => μ ∘ Sum.elim (flip (ρ ∘ i.2.ofLp)) (ρ ∘ i.1.ofLp)) (4*distinctDistances P) := by
  have he : (fun i : E (d+1) × E (d+1) => μ ∘ Sum.elim (flip (ρ ∘ i.2.ofLp)) (ρ ∘ i.1.ofLp)) =
      fun i => flipTarget ((μ.comp ρ) ∘ IntrinsicPointRank.euclideanCoord i) := funext fun i => reflected ..
  rw [he]
  exact (euclidean_points P (μ.comp ρ)).flip_target
theorem spherical_root {d : ℕ} {P : Finset (E ((d+1)+1))} (hp : UnitCloud P)
    {R : Frame (d+1)} (hg : Good R P) (ρ : ℝ →+* k) (μ : k →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => μ ∘ Sum.elim (flip (ρ ∘ (affine R i).2)) (ρ ∘ (affine R i).1))
      (8*distinctDistances P) := by
  have he : (fun i : E ((d+1)+1) × E ((d+1)+1) => μ ∘ Sum.elim (flip (ρ ∘ (affine R i).2))
      (ρ ∘ (affine R i).1)) = fun i => flipTarget ((μ.comp ρ) ∘ IntrinsicPointRank.wittCoord R i) :=
    funext fun i => reflected ..
  rw [he]
  exact (spherical_points hp hg (μ.comp ρ)).flip_target
theorem marginal_of_values {F : Type*} [Field F] (g : α → σ → F) (T : Finset α) (f : β → α)
    (hf : ∀ i, f i ∈ T)
    (h : ∀ c : α → F, ∃ p : MvPolynomial σ F, p.totalDegree ≤ s ∧ ∀ a ∈ T, eval (g a) p = c a) :
    Marginal (fun i => g (f i)) s := by
  classical
  intro i
  obtain ⟨p,hD,hp⟩ := h (fun a => if a = f i then (1:F) else 0)
  exact ⟨p, hD, by simpa using hp _ (hf i), fun j hn => by
    have hne : f j ≠ f i := fun he => hn (congrArg g he)
    simpa [hne] using hp _ (hf j)⟩
theorem marginal_tangent {δ : ℕ} {ι : Type*} [Fintype ι] (W : Submodule ℝ (E δ))
    (b : OrthonormalBasis ι ℝ W) (T : Finset W) (f : β → W) (hf : ∀ i, f i ∈ T)
    (h : ∀ c : W → ℝ, ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ s ∧
      ∀ a ∈ T, eval (b.repr a).ofLp p = c a) : Marginal (fun i => ((f i : E δ).ofLp)) s := by
  classical
  let L : (Fin δ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    (((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.comp b.repr.toLinearEquiv.toLinearMap).comp
      W.orthogonalProjectionOnto.toLinearMap).comp (WithLp.linearEquiv 2 ℝ (Fin δ → ℝ)).symm.toLinearMap
  let pol (j : ι) := ProjectiveTransport.linearForm ((LinearMap.proj j).comp L)
  have hL (w : W) : L (w : E δ).ofLp = (b.repr w).ofLp := by
    change (b.repr (W.orthogonalProjectionOnto (w:E δ))).ofLp = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  apply marginal_of_values (fun w : W => (w : E δ).ofLp) T f hf
  intro c
  obtain ⟨p,hp,he⟩ := h c
  refine ⟨ProjectiveTransport.subst pol p, (ProjectiveTransport.totalDegree_subst p (e := 1)
    (fun j => ProjectiveTransport.totalDegree_linearForm ((LinearMap.proj j).comp L))).trans (by simpa using hp), ?_⟩
  intro w hw
  rw [ProjectiveTransport.eval_subst]
  have e : (fun j => eval (w : E δ).ofLp (pol j)) = (b.repr w).ofLp := by
    funext j
    simpa [pol] using congrFun (hL w) j
  rw [e, he _ hw]
end Erdos1083.SampleRegular
end File_SampleRegular

section File_PhysicalCloudInputs
/-  # Literal intrinsic regularity inputs for the signed translated chart -/
namespace Erdos1083.PhysicalCloudInputs
open SampleRegular SphericalCoordinates CloudCharge MvPolynomial AngularFieldRank
open scoped Matrix
variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} {ι : Type*}
local notation "μ" => algebraMap k K
theorem ray {Q : Finset ι} {x : ι → Coord d → K} {s D M m : ℕ} (h : RayOn.{0} Q x s D M)
    (u : ι → Coord d → k) (hx : ∀ i∈Q, ∃ r : K, r ≠ 0 ∧ μ ∘ u i = r • x i) (hm : M ≤ m) :
    RayReg (K := K) Q u s D m := h.reg μ u hx hm
theorem euclidean_root_reg {d : ℕ} (P : Finset (E (d+1))) (ρ : ℝ →+* k) {m : ℕ} (hm : 1 ≤ m) :
    PointReg (K := K) (P ×ˢ P) (fun i => ρ ∘ i.1.ofLp) (fun i => flip (ρ ∘ i.2.ofLp))
      (4 * distinctDistances P) m := (euclidean_root P ρ μ).bound m hm
theorem spherical_root_reg {d : ℕ} {P : Finset (E ((d+1)+1))} (hp : UnitCloud P)
    {R : Frame (d+1)} (hg : Good R P) (ρ : ℝ →+* k) {m : ℕ} (hm : 1 ≤ m) :
    PointReg (K := K) (P ×ˢ P) (fun i => ρ ∘ (affine R i).1) (fun i => flip (ρ ∘ (affine R i).2))
      (8 * distinctDistances P) m := (spherical_root hp hg ρ μ).bound m hm
def secant (a b : ι → Fin d → k) (p q : ι) : Coord d → k := Sum.elim (b q - b p) (a q - a p)
open Classical in
theorem euclidean_ray_reg (p : E d × E d) {Z : Finset (E d × E d)}
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => IntrinsicEuclideanRay.dir p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* k) (L : ℕ) : RayReg (K := K) Z (secant (fun i => ρ ∘ i.1.ofLp) (fun i => ρ ∘ i.2.ofLp) p)
      (Du+Dv+2*L) L m := by
  apply ray (euclidean_rays p he hne B hB hc hs ht ((algebraMap k K).comp ρ) L) _ _ le_rfl
  intro q _
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  funext i
  cases i <;> simp [secant, IntrinsicPointRank.euclideanCoord, Function.comp_def]
open Classical in
theorem spherical_ray_reg {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    {Z : Finset (E (d+1) × E (d+1))} (hZ : Z ⊆ P ×ˢ P)
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* k) (L : ℕ) : RayReg (K := K) Z (secant (fun i => ρ ∘ (affine R i).1) (fun i => ρ ∘ (affine R i).2) p)
      (Du+Dv+2*L) L m := by
  apply ray (spherical_rays hp hn hg ha hZ he hne B hB hc hs ht ((algebraMap k K).comp ρ) L) _ _ le_rfl
  intro q _
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  funext i
  cases i <;> simp [secant, IntrinsicPointRank.wittCoord, Function.comp_def]
end Erdos1083.PhysicalCloudInputs
end File_PhysicalCloudInputs

section File_StudyPackets
/-  # Linear quaternion packets for Euclidean three-space and its unit-sphere counterpart -/
noncomputable section
open scoped Quaternion RealInnerProductSpace
namespace Erdos1083.StudyPackets
open PacketForcing
def SeparateDirs {E ι : Type*} [SMul ℝ E] (v : ι → E) : Prop :=
  ∀ i j, (∃ c : ℝ, v i = c • v j) → i = j
lemma proportional_of_inner_ker_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (hb : b ≠ 0) (h : ((innerₗ V) a).ker = ((innerₗ V) b).ker) :
    ∃ c : ℝ, a = c • b := by
  have hpos : ⟪b,b⟫ ≠ 0 := (real_inner_self_pos.mpr hb).ne'
  refine ⟨⟪a,b⟫ / ⟪b,b⟫, ext_inner_right ℝ fun w => ?_⟩
  let z := w - (⟪b,w⟫ / ⟪b,b⟫) • b
  have hz : z ∈ ((innerₗ V) b).ker := by
    change ⟪b, w - _ • b⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hpos, sub_self]
  rw [← h] at hz
  change ⟪a, w - _ • b⟫ = 0 at hz
  rw [inner_sub_right, real_inner_smul_right, sub_eq_zero] at hz
  rw [real_inner_smul_left, hz]
  ring
theorem ker_inner_injective {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ι → V} (hn : ∀ i, v i ≠ 0) (h : SeparateDirs v) :
    Function.Injective (fun i => ((innerₗ V) (v i)).ker) :=
  fun i j e => h i j (proportional_of_inner_ker_eq (hn j) e)
def reL : ℍ →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ _ _ _
def imL : ℍ →ₗ[ℝ] ℍ where
  toFun q := q.im
  map_add' := Quaternion.im_add
  map_smul' s q := Quaternion.im_smul q s
def starL : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' := Quaternion.star_smul
lemma re_mul_comm (p q : ℍ) : (p*q).re = (q*p).re := by
  simp only [Quaternion.re_mul]
  ring
lemma re_star_mul (p q : ℍ) : (star p * q).re = ⟪p,q⟫ := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring
lemma re_inv_mul (r q : ℍ) : (r⁻¹*q).re = (Quaternion.normSq r)⁻¹ * ⟪r,q⟫ := by
  rw [Quaternion.inv_def, smul_mul_assoc, Quaternion.re_smul, re_star_mul, smul_eq_mul]
lemma inner_inv_mul (a r q : ℍ) : ⟪a,r⁻¹*q⟫ = (Quaternion.normSq r)⁻¹ * ⟪r*a,q⟫ := by
  rw [Quaternion.inv_def, smul_mul_assoc, real_inner_smul_right]
  congr 1
  rw [← re_star_mul a, ← re_star_mul (r*a), star_mul, mul_assoc]
def euPacket (a b : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  LinearMap.id.prod (LinearMap.mulLeft ℝ b - LinearMap.mulRight ℝ a)
def euGen (r t : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  ((LinearMap.mulLeft ℝ r).comp imL).prod
    (((LinearMap.mulLeft ℝ (t*r)).comp imL) + reL.smulRight ((2:ℝ) • r))
@[simp] theorem euPacket_apply (a b q : ℍ) : euPacket a b q = (q,b*q-q*a) := rfl
@[simp] theorem euGen_apply (r t u : ℍ) : euGen r t u =
    (r*u.im,(t*r)*u.im + u.re • ((2 : ℝ) • r)) := rfl
lemma anticommutator_imag (a v : ℍ) (ha : a.re = 0) (hv : v.re = 0) :
    a*v + v*a = -(↑(2 * ⟪a,v⟫) : ℍ) := by
  have h := Quaternion.self_add_star' (a * star v)
  change a * star v + star (a * star v) = ↑(2 * ⟪a,v⟫) at h
  rw [star_mul, star_star, Quaternion.star_eq_neg.mpr ha, Quaternion.star_eq_neg.mpr hv,
    mul_neg, mul_neg] at h
  rw [← h]
  abel
lemma inner_im_of_pure (a u : ℍ) (ha : a.re = 0) : ⟪a,u.im⟫ = ⟪a,u⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_im, Quaternion.imI_im,
    Quaternion.imJ_im, Quaternion.imK_im, ha, zero_mul]
lemma inner_one_quat (u : ℍ) : ⟪1,u⟫ = u.re := by simp [Quaternion.inner_def]
theorem eu_incidence (a b r t u : ℍ) (ha : a.re = 0)
    (hmatch : b*r = t*r-r*a) (hplane : ⟪1-a,u⟫ = 0) :
    euPacket a b (r*u.im) = euGen r t u := by
  rw [inner_sub_left, inner_one_quat, sub_eq_zero] at hplane
  rw [← inner_im_of_pure a u ha] at hplane
  simp only [euPacket_apply, euGen_apply, Prod.mk.injEq, true_and]
  calc
    b * (r*u.im) - r*u.im*a = (t*r)*u.im - r*(a*u.im + u.im*a) := by
      rw [← mul_assoc, hmatch]; noncomm_ring
    _ = _ := by rw [anticommutator_imag _ _ ha (Quaternion.re_im _), mul_neg, sub_neg_eq_add,
                    Quaternion.mul_coe_eq_smul, smul_smul, hplane, mul_comm (2:ℝ)]
theorem euNormals_separate {ι : Type*} {a : ι → ℍ} (ha : ∀ i, (a i).re = 0)
    (hi : Function.Injective a) : SeparateDirs (fun i => 1 - a i) := by
  intro i j h
  obtain ⟨c,hc⟩ := h
  have hc1 := congrArg (fun z : ℍ => z.re) hc
  change (1-a i).re = (c • (1-a j)).re at hc1
  simp [ha] at hc1
  rw [← hc1, one_smul] at hc
  exact hi (sub_right_inj.mp hc)
theorem force_euGenerator {D : ℕ} {ι : Type*} [Fintype ι]
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ι → ℍ)
    (ha : ∀ i, (a i).re = 0) (hinj : Function.Injective a) (r t : ℍ)
    (hmatch : ∀ i, b i*r = t*r-r*a i) (hblue : ∀ i q, W (euPacket (a i) (b i) q) = 0)
    (hrich : D < Fintype.card ι) : ∀ u, W (euGen r t u) = 0 := by
  intro u
  by_contra h
  apply (not_le_of_gt hrich)
  apply hyperplane_card_le (W ∘ euGen r t) (hw.comp _) ⟨u,h⟩ (fun i => innerₗ ℍ (1-a i))
  · apply ker_inner_injective _ (euNormals_separate ha hinj)
    intro i eq
    have := congrArg (fun z : ℍ => z.re) eq
    simp [ha] at this
  · intro i v hP
    change W (euGen r t v) = 0
    rw [← eu_incidence (a i) (b i) r t v (ha i) (hmatch i) hP]
    exact hblue i _
lemma eu_red_incidence (a b r t q : ℍ) (ha : a.re=0) (hr : r≠0)
    (hmatch : b*r = t*r-r*a) (hP : ⟪r,q⟫ = 0) : ∃ u, euPacket a b q = euGen r t u := by
  let v := r⁻¹*q
  have hv : v.re = 0 := by simp only [v, re_inv_mul, hP, mul_zero]
  let u : ℍ := ↑(⟪a,v⟫) + v
  have huim : u.im = v := by simp [u, ← Quaternion.sub_re_self v, hv]
  have hure : u.re = ⟪a,v⟫ := by simp [u, hv]
  have hp : ⟪1-a,u⟫ = 0 := by
    rw [inner_sub_left, inner_one_quat, ← inner_im_of_pure a u ha, hure, huim, sub_self]
  refine ⟨u, ?_⟩
  simpa [huim,v, mul_inv_cancel_left₀ hr] using eu_incidence a b r t u ha hmatch hp
theorem eu_red_card_le {ι : Type*} [Fintype ι] {D : ℕ}
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ℍ) (ha : a.re=0)
    (hred : ∃ q, W (euPacket a b q) ≠ 0)
    (r t : ι → ℍ) (hr : ∀ i, r i ≠ 0) (hi : SeparateDirs r)
    (hmatch : ∀ i, b*(r i) = t i*r i-r i*a)
    (hforce : ∀ i u, W (euGen (r i) (t i) u) = 0) : Fintype.card ι ≤ D := by
  apply hyperplane_card_le (W ∘ euPacket a b) (hw.comp _) hred
    (fun i => innerₗ ℍ (r i)) (ker_inner_injective hr hi)
  intro i q hq
  obtain ⟨u,h⟩ := eu_red_incidence a b (r i) (t i) q ha (hr i) (hmatch i) hq
  exact (congrArg W h).trans (hforce i u)
def sphPacket (a b : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  (((LinearMap.mulRight ℝ (star a)).comp (LinearMap.mulLeft ℝ b))).prod LinearMap.id
def sphGen (l r : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  (-((LinearMap.mulLeft ℝ l).comp starL)).prod (LinearMap.mulLeft ℝ r)
@[simp] theorem sphPacket_apply (a b w : ℍ) : sphPacket a b w = (b*w*star a,w) := rfl
@[simp] theorem sphGen_apply (l r w : ℍ) : sphGen l r w = (-(l * star w),r*w) := rfl
theorem sph_incidence (a b l r w : ℍ) (ha : Quaternion.normSq a = 1)
    (hmatch : b*r = l*star a) (hplane : ⟪a,w⟫ = 0) :
    sphPacket a b (r*w) = sphGen l r w := by
  have hp : star w * a = -(star a * w) := by
    simpa only [star_mul, star_star] using
      (Quaternion.star_eq_neg.mpr ((re_star_mul a w).trans hplane))
  have hp' : star a * w = -(star w * a) := by rw [hp, neg_neg]
  simp only [sphPacket_apply, sphGen_apply, Prod.mk.injEq, and_true]
  rw [← mul_assoc b, hmatch, mul_assoc l, hp', mul_neg, neg_mul, mul_assoc l,
    mul_assoc (star w), Quaternion.self_mul_star, ha, Quaternion.coe_one, mul_one]
theorem force_sphGenerator {D : ℕ} {ι : Type*} [Fintype ι]
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ι → ℍ)
    (ha : ∀ i, Quaternion.normSq (a i) = 1) (hinj : SeparateDirs a) (l r : ℍ)
    (hmatch : ∀ i, b i*r = l*star (a i))
    (hblue : ∀ i w, W (sphPacket (a i) (b i) w) = 0)
    (hrich : D < Fintype.card ι) : ∀ w, W (sphGen l r w) = 0 := by
  intro w
  by_contra h
  apply (not_le_of_gt hrich)
  apply hyperplane_card_le (W ∘ sphGen l r) (hw.comp _) ⟨w,h⟩ (fun i => innerₗ ℍ (a i))
  · apply ker_inner_injective _ hinj
    intro i hi
    have := ha i
    simp [hi] at this
  · intro i v hP
    exact (congrArg W (sph_incidence (a i) (b i) l r v (ha i) (hmatch i) hP)).symm.trans
      (hblue i _)
lemma SeparateDirs.mulRight {ι : Type*} {r : ι → ℍ} (hi : SeparateDirs r) {a : ℍ}
    (ha : a ≠ 0) : SeparateDirs (fun i => r i*a) := by
  intro i j h
  obtain ⟨c,hc⟩ := h
  refine hi i j ⟨c, mul_right_cancel₀ ha ?_⟩
  simpa only [smul_mul_assoc] using hc
theorem sph_red_card_le {ι : Type*} [Fintype ι] {D : ℕ}
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ℍ) (ha : Quaternion.normSq a=1)
    (hred : ∃ q, W (sphPacket a b q) ≠ 0)
    (l r : ι → ℍ) (hr : ∀ i, r i ≠ 0) (hi : SeparateDirs r)
    (hmatch : ∀ i, b*r i = l i*star a)
    (hforce : ∀ i w, W (sphGen (l i) (r i) w) = 0) : Fintype.card ι ≤ D := by
  have ha' : a ≠ 0 := by rintro rfl; simp at ha
  apply hyperplane_card_le (W ∘ sphPacket a b) (hw.comp _) hred
    (fun i => innerₗ ℍ (r i*a)) (ker_inner_injective (fun i => mul_ne_zero (hr i) ha')
      (hi.mulRight ha'))
  intro i q hP
  let w := (r i)⁻¹*q
  have hwP : ⟪a,w⟫ = 0 := by
    change ⟪r i*a,q⟫ = 0 at hP
    rw [show w = _ from rfl, inner_inv_mul, hP, mul_zero]
  have h := sph_incidence a b (l i) (r i) w ha (hmatch i) hwP
  have he : r i*w = q := mul_inv_cancel_left₀ (hr i) q
  rw [he] at h
  exact (congrArg W h).trans (hforce i w)
def packetChart : (ℍ × ℍ) →ₗ[ℝ] (ℍ × ℍ) :=
  ((LinearMap.fst ℝ ℍ ℍ)+(LinearMap.snd ℝ ℍ ℍ)).prod
    ((LinearMap.fst ℝ ℍ ℍ)-(LinearMap.snd ℝ ℍ ℍ))
@[simp] theorem packetChart_apply (l v : ℍ) : packetChart (l,v) = (l+v,l-v) := rfl
lemma chart_compatibility_id (a b l v : ℍ) :
    (a.re + b.re) • (l-v) = (l*a - b*v) + (star b*l - v*star a) +
      (b.im*(l+v) - (l+v)*a.im) := by
  simp only [← Quaternion.sub_re_self, Quaternion.star_eq_two_re_sub,
    mul_sub, sub_mul, add_mul, mul_add, Quaternion.coe_mul_eq_smul,
    Quaternion.mul_coe_eq_smul, two_mul, add_smul, smul_sub]
  abel
def chartSrc (a b : ℍ) := (a.re + b.re)⁻¹ • a.im
def chartTgt (a b : ℍ) := (a.re + b.re)⁻¹ • b.im
theorem chart_sphPacket (a b v : ℍ) (ha : Quaternion.normSq a=1) (hb : Quaternion.normSq b=1)
    (hd : a.re+b.re ≠ 0) :
    packetChart (sphPacket a b v) = euPacket (chartSrc a b) (chartTgt a b) ((b*v*star a)+v) := by
  let l := b*v*star a
  have he1 : l*a=b*v := by
    dsimp [l]; rw [mul_assoc (b*v), Quaternion.star_mul_self, ha, Quaternion.coe_one, mul_one]
  have he2 : star b*l=v*star a := by
    dsimp [l]; rw [← mul_assoc, ← mul_assoc, Quaternion.star_mul_self, hb,
      Quaternion.coe_one, one_mul]
  have h := chart_compatibility_id a b l v
  rw [he1, he2, sub_self, sub_self, zero_add, zero_add] at h
  have h' := congrArg (fun e : ℍ => (a.re+b.re)⁻¹ • e) h
  rw [inv_smul_smul₀ hd] at h'
  change (l+v,l-v) = (l+v, _)
  rw [Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  change l-v = chartTgt a b * (l+v) - (l+v)* chartSrc a b
  simpa only [euPacket_apply, chartSrc, chartTgt, smul_sub, smul_mul_assoc, mul_smul_comm] using h'
theorem range_chart_sphPacket (a b : ℍ) (ha : Quaternion.normSq a=1) (hb : Quaternion.normSq b=1)
    (hd : a.re+b.re ≠ 0) :
    Set.range (fun v => packetChart (sphPacket a b v)) =
      Set.range (euPacket (chartSrc a b) (chartTgt a b)) := by
  let L : ℍ →ₗ[ℝ] ℍ := (LinearMap.fst ℝ ℍ ℍ).comp (packetChart.comp (sphPacket a b))
  have he (v : ℍ) : L v = (b*v*star a)+v := rfl
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro v hv
    have h := chart_sphPacket a b v ha hb hd
    rw [← he, hv, map_zero] at h
    have h2 := congrArg Prod.snd h
    change b*v*star a - v = 0 at h2
    rw [he, sub_eq_zero.mp h2, ← two_smul ℝ, smul_eq_zero] at hv
    exact hv.resolve_left (by norm_num)
  have hs := LinearMap.surjective_of_injective hi
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,(chart_sphPacket a b v ha hb hd).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨v,rfl⟩ := hs q
    exact ⟨v,chart_sphPacket a b v ha hb hd⟩
end Erdos1083.StudyPackets
end
end File_StudyPackets

section File_QuaternionMotions
noncomputable section
open scoped RealInnerProductSpace Quaternion
open Submodule
namespace Erdos1083.StudyPackets
theorem quaternion_reflection (w x : ℍ) (hw : w ≠ 0) :
    (ℝ ∙ w)ᗮ.reflection x = (-w)*star x*(star w)⁻¹ := by
  have hs : star w ≠ 0 := fun h => hw (star_injective (h.trans (star_zero ℍ).symm))
  have hnorm : ‖w‖^2 = Quaternion.normSq w := by rw [sq, Quaternion.normSq_eq_norm_mul_self]
  have hsw : w * star w = (↑(Quaternion.normSq w) : ℍ) := Quaternion.self_mul_star _
  have hc : x*star w + w*star x = (↑(2*⟪w,x⟫) : ℍ) := by
    rw [real_inner_comm x w, Quaternion.inner_def]
    simpa only [star_mul, star_star] using Quaternion.self_add_star' (x*star w)
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub]
  apply mul_right_cancel₀ hs
  rw [mul_assoc _ (star w)⁻¹, inv_mul_cancel₀ hs, mul_one, sub_mul, two_smul ℕ, add_mul,
    smul_mul_assoc, hsw, Quaternion.smul_coe]
  change x * star w - (↑(⟪w,x⟫ / ‖w‖^2 * Quaternion.normSq w) + ↑(⟪w,x⟫ / ‖w‖^2 * Quaternion.normSq w)) = _
  rw [hnorm, div_mul_cancel₀ _ (Quaternion.normSq_ne_zero.mpr hw)]
  rw [← Quaternion.coe_add, ← two_mul, ← hc, neg_mul]
  abel
private lemma top_reflection_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x:E) : (⊤ : Submodule ℝ E).reflection x = x :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_top)
theorem spherical_motion_repr (g : ℍ ≃ₗᵢ[ℝ] ℍ) :
    ∃ l r : ℍ, l ≠ 0 ∧ r ≠ 0 ∧
      ((∀ x, g x = l*x*r⁻¹) ∨ (∀ x, g x = l*(star x)*r⁻¹)) := by
  suffices ∃ l s : ℍ, l ≠ 0 ∧ s ≠ 0 ∧
      ((∀ x, g x = l*x*s) ∨ (∀ x, g x = l*(star x)*s)) by
    obtain ⟨l,s,hl,hs,h⟩ := this
    exact ⟨l,s⁻¹,hl,inv_ne_zero hs,by simpa using h⟩
  obtain ⟨ws,-,rfl⟩ := g.reflections_generate_dim
  induction ws with
  | nil => exact ⟨1,1,one_ne_zero,one_ne_zero,Or.inl (by simp)⟩
  | cons w ws ih =>
    let g₀ := (ws.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    obtain ⟨l,s,hl,hs,h⟩ := ih
    change ((∀ x, g₀ x = l*x*s) ∨ (∀ x, g₀ x = l*(star x)*s)) at h
    by_cases hw : w = 0
    · exact ⟨l,s,hl,hs,by simpa [hw,g₀,top_reflection_apply] using h⟩
    · have hn (q : ℍ) (hq : q≠0) : star q ≠ 0 := fun hh => hq (star_injective (hh.trans (star_zero ℍ).symm))
      refine ⟨(-w)*star s, star l*(star w)⁻¹, mul_ne_zero (neg_ne_zero.mpr hw) (hn s hs),
        mul_ne_zero (hn l hl) (inv_ne_zero (hn w hw)), ?_⟩
      rcases h with hp|hp
      · right; intro x
        change (ℝ ∙ w)ᗮ.reflection (g₀ x) = _
        rw [quaternion_reflection _ _ hw, hp x]; simp only [star_mul, mul_assoc]
      · left; intro x
        change (ℝ ∙ w)ᗮ.reflection (g₀ x) = _
        rw [quaternion_reflection _ _ hw, hp x]; simp only [star_mul, star_star, mul_assoc]
abbrev Pure := reL.ker
lemma pure_reflection_common (w x : Pure) :
    (((ℝ ∙ w)ᗮ.reflection x : Pure) : ℍ) = (ℝ ∙ (w : ℍ))ᗮ.reflection (x : ℍ) := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  rfl
theorem euclidean_motion_repr (g : Pure ≃ₗᵢ[ℝ] Pure) :
    ∃ r : ℍ, r ≠ 0 ∧ ((∀ x, (g x : ℍ) = r*(x:ℍ)*r⁻¹) ∨
                       (∀ x, (g x : ℍ) = -(r*(x:ℍ)*r⁻¹))) := by
  obtain ⟨ws,-,rfl⟩ := g.reflections_generate_dim
  induction ws with
  | nil => exact ⟨1,one_ne_zero,Or.inl (by simp)⟩
  | cons w ws ih =>
    let g₀ := (ws.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    obtain ⟨r,hr,h⟩ := ih
    change ((∀ x, (g₀ x : ℍ) = r*(x:ℍ)*r⁻¹) ∨
            (∀ x, (g₀ x : ℍ) = -(r*(x:ℍ)*r⁻¹))) at h
    by_cases hw : w = 0
    · exact ⟨r,hr,by simpa [hw,g₀,top_reflection_apply] using h⟩
    have hw' : (w:ℍ) ≠ 0 := fun hh => hw (Subtype.ext hh)
    have hwP : star (w:ℍ) = -(w:ℍ) := Quaternion.star_eq_neg.mpr w.prop
    have hgen (y : Pure) : (((ℝ ∙ w)ᗮ.reflection y : Pure):ℍ) = -((w:ℍ)*(y:ℍ)*(w:ℍ)⁻¹) := by
      rw [pure_reflection_common, quaternion_reflection _ _ hw', hwP,
        Quaternion.star_eq_neg.mpr (show (y:ℍ).re=0 from y.prop)]
      simp
    refine ⟨(w:ℍ)*r,mul_ne_zero hw' hr,?_⟩
    rcases h with hp|hp
    · right; intro x
      change (((ℝ ∙ w)ᗮ.reflection (g₀ x) : Pure):ℍ) = _
      rw [hgen, hp x]; simp only [mul_inv_rev, mul_assoc]
    · left; intro x
      change (((ℝ ∙ w)ᗮ.reflection (g₀ x) : Pure):ℍ) = _
      rw [hgen, hp x]; simp only [mul_inv_rev, mul_neg, neg_mul, neg_neg, mul_assoc]
lemma conjugate_eq_of_scale {r s : ℍ} (hr : r ≠ 0) (hs : s ≠ 0) {c : ℝ}
    (h : r = c • s) (x : ℍ) : r*x*r⁻¹ = s*x*s⁻¹ := by
  apply mul_right_cancel₀ hr
  rw [mul_assoc _ r⁻¹ r, inv_mul_cancel₀ hr, mul_one, h, mul_smul_comm,
    mul_assoc _ s⁻¹ s, inv_mul_cancel₀ hs, mul_one, smul_mul_assoc]
theorem eu_dirs_of_matches {ι : Type*} (r t : ι → ℍ) (hr : ∀ i, r i ≠ 0) (a b : ℍ)
    (hm : ∀ i, b*r i=t i*r i-r i*a)
    (hg : Function.Injective fun i => fun x : ℍ => t i-(r i*x*(r i)⁻¹)) : SeparateDirs r := by
  have ht (i) : t i=b+(r i*a*(r i)⁻¹) := by
    apply mul_right_cancel₀ (hr i)
    rw [add_mul, mul_assoc _ (r i)⁻¹ (r i), inv_mul_cancel₀ (hr i), mul_one, hm i]
    abel
  intro i j e
  obtain ⟨c,hc⟩ := e
  apply hg
  ext1 x
  exact congrArg₂ (· - ·)
    ((ht i).trans ((congrArg ((b : ℍ) + ·) (conjugate_eq_of_scale (hr i) (hr j) hc a)).trans (ht j).symm))
    (conjugate_eq_of_scale (hr i) (hr j) hc x)
theorem sph_dirs_of_matches {ι : Type*} (l r : ι → ℍ) (hr : ∀ i, r i ≠ 0) (a b : ℍ)
    (ha : Quaternion.normSq a=1) (hm : ∀ i, b*r i=l i*star a)
    (hg : Function.Injective fun i => fun x : ℍ => l i*star x*(r i)⁻¹) : SeparateDirs r := by
  have hl (i) : l i=b*r i*a := by
    rw [hm i, mul_assoc, Quaternion.star_mul_self, ha, Quaternion.coe_one, mul_one]
  have hact (i) (x : ℍ) : l i*star x*(r i)⁻¹ = b*(r i*(a*star x)*(r i)⁻¹) := by
    rw [hl i]; simp only [mul_assoc]
  intro i j e
  obtain ⟨c,hc⟩ := e
  apply hg
  funext x
  change l i*star x*(r i)⁻¹ = l j*star x*(r j)⁻¹
  rw [hact i x,hact j x,conjugate_eq_of_scale (hr i) (hr j) hc]
lemma sph_dirs_of_noAntipodes {ι : Type*} (a : ι → ℍ) (ha : ∀ i, Quaternion.normSq (a i)=1)
    (hi : Function.Injective a) (hanti : ∀ i j, a i ≠ -a j) : SeparateDirs a := by
  intro i j e
  obtain ⟨c,hc⟩ := e
  have h1 := congrArg Quaternion.normSq hc
  rw [ha i, Quaternion.normSq_smul, ha j, mul_one] at h1
  rcases sq_eq_one_iff.mp h1.symm with h|h
  · exact hi (by simpa [h] using hc)
  · exact False.elim <| hanti i j (by simpa [h] using hc)
abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)
def vecQ (x : Euclidean3) : ℍ := ⟨0,x 0,x 1,x 2⟩
def qVec (q : ℍ) : Euclidean3 := !₂[q.imI,q.imJ,q.imK]
def pureEuclideanEquiv : Euclidean3 ≃ₗᵢ[ℝ] Pure where
  toFun x := ⟨vecQ x,rfl⟩
  invFun x := qVec x
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by apply Subtype.ext; apply Quaternion.ext <;> first | exact x.prop.symm | rfl
  map_add' x y := by apply Subtype.ext; apply Quaternion.ext <;> first | rfl | exact (zero_add (0 : ℝ)).symm
  map_smul' r x := by apply Subtype.ext; apply Quaternion.ext <;> first | rfl | exact (smul_zero r : r • (0 : ℝ) = 0).symm
  norm_map' x := by
    change ‖vecQ x‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner x, Quaternion.inner_self,
      Quaternion.normSq_def', PiLp.inner_apply, Fin.sum_univ_three]
    simp [vecQ, sq]
@[simp] theorem pureEuclideanEquiv_apply (x : Euclidean3) : (pureEuclideanEquiv x : ℍ) = vecQ x := rfl
theorem euclidean3_motion_repr (g : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) :
    ∃ r : ℍ, r ≠ 0 ∧ ((∀ x, vecQ (g x) = r*(vecQ x)*r⁻¹) ∨
      (∀ x, vecQ (g x) = -(r*(vecQ x)*r⁻¹))) := by
  let h := (pureEuclideanEquiv.symm.trans g).trans pureEuclideanEquiv
  obtain ⟨r,hr,hp|hm⟩ := euclidean_motion_repr h
  · refine ⟨r,hr,Or.inl fun x => ?_⟩
    simpa only [h, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, pureEuclideanEquiv_apply] using hp (pureEuclideanEquiv x)
  · refine ⟨r,hr,Or.inr fun x => ?_⟩
    simpa only [h, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, pureEuclideanEquiv_apply] using hm (pureEuclideanEquiv x)
end Erdos1083.StudyPackets
end
end File_QuaternionMotions

