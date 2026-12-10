import Submission.WeightedDescent
import Submission.BaseSupport
import Submission.FiberRank31

/-!
# Recovering evaluation rank from weighted horizontal sections

With equations in the visible variables, the root components of the lifted system
are cylinders. Their Kummer-degree charge is their *visible* degree: no factor
is paid for the free hidden coordinates. The power of `D` gained from their extra
dimensions exactly cancels that in the terminal charge. This yields a single
bound for points and for the longer (entire-ray) angular samples.
-/
namespace Erdos1083.ProjectedCharge

open MvPolynomial Finset Hilbert BaseSupport WeightedDescent ComponentDescent

variable {K A σ υ τ B : Type*} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
variable (κ : A →ₐ[K] MvPolynomial σ K) (γ : Geometry κ)
local notation "V" => MvPolynomial υ K

/-- Structural facts about adjoining free hidden coordinates to the visible
system. The ring map `j` is typically `rename Sum.inl`; `hidden` is the number
of additional variables. -/
structure Cylinder (j : V →ₐ[K] A) where
  dim : Ideal V → ℕ
  deg : Ideal V → ℕ
  hidden : ℕ
  light : ∀ f : V, (κ (j f)).totalDegree ≤ f.totalDegree
  minpr : ∀ I : Ideal V, ∀ R : Ideal A, R ∈ (I.map j).minimalPrimes ↔
    ∃ P ∈ I.minimalPrimes, R = P.map j
  free_dim : ∀ P : Ideal V, P.IsPrime → γ.dim (P.map j) = dim P + hidden
  free_deg : ∀ P : Ideal V, P.IsPrime → γ.deg (P.map j) ≤ deg P
  dim_le : ∀ P : Ideal V, P.IsPrime → dim P ≤ Nat.card υ

/-- A terminal occupancy estimate for samples inside horizontal primes satisfying
some nonzero visible constraint, with the natural Kummer mass normalization. -/
def Charged {j : V →ₐ[K] A} (cy : Cylinder κ γ j) (s : Samples A τ) (D M b : ℕ) : Prop :=
  ∀ P : Ideal A, P.IsPrime → (∃ f : V, f ≠ 0 ∧ j f ∈ P) → s.horizontal P → ∀ U : Finset τ,
    (∀ z ∈ U, P ≤ s.ideal z) → (D^cy.hidden * M) * U.card ≤ b * D ^ γ.dim P * γ.deg P

/-- The lifted system from *all* bounded visible tests still admits a finite
presentation at the visible degree, even in the presence of other components. -/
lemma presented_cylinder [Fintype υ] [CommRing B] [Algebra K B] {j : V →ₐ[K] A} (cy : Cylinder κ γ j)
    (φ : V →ₐ[K] B) (D : ℕ) : Presented κ D ((baseIdeal φ D).map j) := by
  classical
  obtain ⟨E,hE,he⟩ := baseIdeal_generators φ D
  refine ⟨E.image j,by rw [he, Ideal.map_span, coe_image],?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  exact (cy.light g).trans (hE g hg).1

/-- Dimension-eligible bags upstairs include every eligible projected sample on
the associated cylinder. Bound certificates may be applied at intersections
without introducing an arbitrary geometric lifting of the sample ideals. -/
lemma owns_cylinder {j : V →ₐ[K] A} (cy : Cylinder κ γ j) (s : Samples A τ)
    {I P : Ideal V} (hP : P ∈ I.minimalPrimes) (E : Finset τ) {z : τ}
    (hz : z ∈ eligible I cy.dim E (fun z => (s.ideal z).comap j) P) :
    Owns γ.dim (I.map j) (P.map j) (s.ideal z) := by
  obtain ⟨_,hzP,hbig⟩ := (mem_eligible ..).1 hz
  refine ⟨Ideal.map_le_iff_le_comap.mpr hzP,?_⟩
  intro R hR hzR
  obtain ⟨Q,hQ,rfl⟩ := (cy.minpr _ _).1 hR
  rw [cy.free_dim _ hQ.isPrime, cy.free_dim _ hP.isPrime]
  exact Nat.add_le_add_right (hbig _ hQ (Ideal.map_le_iff_le_comap.mp hzR)) _

/-- Uniform dimension-dependent multiplicity from all nonterminal proper cuts. -/
def fee (d G : ℕ) : ℕ := (2*G^(d+1))^d

/-- All multiplicative losses in converting weighted charges back to projected rank. -/
def rankFee (a G d C b : ℕ) : ℕ := b * fee a G * (d+1) * d.factorial * (C*(d+1)+1)^d

/-- The mixed-family rank lower on a bounded ordinary system (holds even with
so-called excess components of a different dimension). -/
def FiberEstimate [Fintype υ] {j : V →ₐ[K] A} (cy : Cylinder κ γ j) (I : Ideal V) (C D : ℕ) : Prop :=
  ∀ r ≤ Fintype.card υ, (∑ P ∈ components I with cy.dim P = r, cy.deg P) * (D+r).choose r ≤
    imageHilbert (Ideal.Quotient.mkₐ K I) (C*D)

/-- When some nonzero bounded visible polynomial annihilates the samples, the
projected rank times a fixed constant pays for their full number. One extra `D`
on the left is possible for samples consisting of entire lines. -/
theorem rank_of_wall [Fintype υ] [Infinite K] [CommRing B] [Algebra K B] {j : V →ₐ[K] A}
    (cy : Cylinder κ γ j) (s : Samples A τ)
    {G D b M C : ℕ} (hg : 1 ≤ G) (hd : 0 < D) (cc : Certificates κ γ s G D)
    (ht : Charged κ γ cy s D M b) (φ : V →ₐ[K] B) (E : Finset τ)
    (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    (hwall : ∃ f : V, f ≠ 0 ∧ f ∈ baseIdeal φ D) :
    E.card * M ≤ rankFee γ.ambient G (Fintype.card υ) C b * imageHilbert φ D := by
  classical
  let I := baseIdeal φ D
  let m (z : τ) := (s.ideal z).comap j
  have hs (z : τ) : (m z).IsPrime := by
    let := s.prime z
    exact Ideal.comap_isPrime _ _
  have hterm (P : Ideal A) (hp : P.IsPrime) (hm : I.map j ≤ P) :=
    ht P hp (by obtain ⟨f,hf,h⟩ := hwall; exact ⟨f,hf,Ideal.map_le_iff_le_comap.mp hm h⟩)
  have hocc (P : Ideal V) (hP : P ∈ components I) :
      (eligible I cy.dim E m P).card * M ≤ b * fee γ.ambient G * (cy.deg P * D^cy.dim P) := by
    have hi := (mem_components I P).mp hP
    have hr : P.map j ∈ (I.map j).minimalPrimes := (cy.minpr _ _).mpr ⟨P,hi,rfl⟩
    let U := eligible I cy.dim E m P
    have hh := charge κ γ s (I.map j) hg cc hterm hr le_rfl
      ((presented_cylinder κ γ cy φ D).mono κ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hg))) U
      (fun _ hz => owns_cylinder κ γ cy s hi E hz)
    rw [cy.free_dim P hi.isPrime, pow_add D (cy.dim P) cy.hidden] at hh
    apply Nat.le_of_mul_le_mul_left (c := D^cy.hidden) _ (Nat.pow_pos hd)
    calc
      D^cy.hidden * (U.card*M) = (D^cy.hidden * M) * U.card := by ring
      _ ≤ _ := hh
      _ ≤ b * fee γ.ambient G * cy.deg P * (D^cy.dim P * D^cy.hidden) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cy.free_deg _ hi.isPrime))
      _ = _ := by ring
  exact base_rank_bound φ D C (Fintype.card υ) (b * fee γ.ambient G) M cy.dim cy.deg E m
    (fun z _ => hs z) hker (fun P hp => (cy.dim_le P ((mem_components I P).mp hp).isPrime).trans_eq
      (Nat.card_eq_fintype_card)) hfib hocc

section Full
variable [Fintype υ] [CommRing B] [Algebra K B]

/-- Without a proper bounded equation the whole ordinary polynomial slice is
injected, making any further descending sections unnecessary. -/
theorem hilbert_of_no_wall (φ : V →ₐ[K] B) (D : ℕ)
    (hh : ¬ ∃ f : V, f ≠ 0 ∧ f ∈ baseIdeal φ D) :
    imageHilbert φ D = (D + Fintype.card υ).choose (Fintype.card υ) := by
  let f := φ.toLinearMap.domRestrict (restrictTotalDegree υ K D)
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    by_contra hne
    exact hh ⟨_,hne,(mem_baseIdeal_iff φ ((mem_restrictTotalDegree ..).1 x.property)).mpr hx⟩
  change Module.finrank K ((restrictTotalDegree υ K D).map φ.toLinearMap) = _
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj,
    FiberRank.finrank_restrictTotalDegree, Nat.add_comm (Fintype.card υ) D, Nat.choose_symm_add]

theorem hilbert_le_ambient (φ : V →ₐ[K] B) (D : ℕ) :
    imageHilbert φ D ≤ (D + Fintype.card υ).choose (Fintype.card υ) := by
  calc
    _ ≤ Module.finrank K (restrictTotalDegree υ K D) := Submodule.finrank_map_le ..
    _ = _ := by rw [FiberRank.finrank_restrictTotalDegree, Nat.add_comm (Fintype.card υ) D, Nat.choose_symm_add]

end Full

/-- The projected rank bound for actual physical point labels, with the
ambient-size estimate used *only* in the case without a proper projected
constraint. Evaluation targets may be a product of arbitrary fields. -/
theorem rank [Fintype υ] [Infinite K] [CommRing B] [Algebra K B] {j : V →ₐ[K] A}
    (cy : Cylinder κ γ j) (s : Samples A τ) {G D b M C b₀ : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (cc : Certificates κ γ s G D) (ht : Charged κ γ cy s D M b) (φ : V →ₐ[K] B) (E : Finset τ)
    (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    (hsize : E.card * M ≤ b₀ * D^(Fintype.card υ)) :
    E.card * M ≤ max (rankFee γ.ambient G (Fintype.card υ) C b) (b₀ * (Fintype.card υ).factorial) *
      imageHilbert φ D := by
  by_cases hw : ∃ f : V, f ≠ 0 ∧ f ∈ baseIdeal φ D
  · exact (rank_of_wall κ γ cy s hg hd cc ht φ E hker hfib hw).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · rw [hilbert_of_no_wall φ D hw]
    apply (hsize.trans (Nat.mul_le_mul_left _ (pow_le_fac_choose _ _))).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_right ..)

/-- Angular consequence: after the terminal calculation has charged each full
line with an extra `D`, every proper wall carries at most `O(D^(d-1))` distinct
lines. This even works for nonhomogeneous intermediate components. -/
theorem angular [Fintype υ] [Infinite K] [CommRing B] [Algebra K B] {j : V →ₐ[K] A}
    (cy : Cylinder κ γ j) (s : Samples A τ) {G D b C : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (hv : 0 < Fintype.card υ) (cc : Certificates κ γ s G D) (ht : Charged κ γ cy s D D b)
    (φ : V →ₐ[K] B) (E : Finset τ) (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    {F : V} (hn : F ≠ 0) (hF : F.totalDegree ≤ D) (hw : φ F = 0) :
    E.card ≤ rankFee γ.ambient G (Fintype.card υ) C b * (Fintype.card υ + 1)^(Fintype.card υ) *
      D^(Fintype.card υ - 1) := by
  let d := Fintype.card υ
  let c := rankFee γ.ambient G d C b
  have hr := rank_of_wall κ γ cy s hg hd cc ht φ E hker hfib
    ⟨F,hn,(mem_baseIdeal_iff φ hF).2 hw⟩
  apply Nat.le_of_mul_le_mul_right (c := D) _ hd
  calc
    E.card * D ≤ c * imageHilbert φ D := hr
    _ ≤ c * (D+d).choose d := Nat.mul_le_mul_left _ (hilbert_le_ambient ..)
    _ ≤ c * (D+d)^d := Nat.mul_le_mul_left _ (Nat.choose_le_pow ..)
    _ ≤ c * ((d+1)*D)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = c * (d+1)^d * D^(d-1) * D := by
      rw [mul_pow, show D^d = D^(d-1) * D by rw [← pow_succ]; congr 1; dsimp [d]; omega]; ring

end Erdos1083.ProjectedCharge
