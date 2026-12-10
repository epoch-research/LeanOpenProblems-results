import Mathlib
/-!
# Two levels of generic motions

`I` indexes larger and larger spatial templates, `t : ℕ` indexes disjoint copies
within each template. The index `t` need only be valid eventually in `I` for
each fixed finite family of copy indices. A dot-product cap in the finite input
therefore gives coordinate functions over `E = Germ U k` that span a genuinely
three-dimensional space in the **second** copy-ultrapower over `E`.
-/
noncomputable section
namespace Erdos101.MotionGerm24
open Filter

variable {I T k : Type*}

@[simps! apply] def diagHom (l : Filter T) (k : Type*) [CommRing k] : k →+* Germ l k :=
  (Germ.coeRingHom l).comp (Pi.constRingHom T k)

instance germAlgebra (l : Filter T) [CommRing k] : Algebra k (Germ l k) where
  smul := (· • ·)
  algebraMap := diagHom l k
  commutes' := fun _ _ => mul_comm ..
  smul_def' c z := by induction z using Germ.inductionOn with | _ g => rfl

theorem rep (l : Filter T) (z : Germ l k) : ∃ f : T → k, Germ.ofFun f = z := Quotient.exists_rep z

section Closed
variable (U : Ultrafilter I) [Field k]

/-- The spatial ultrapower of `ℂ` can be treated as its own algebraically
closed field; no transfer theorem for a multi-sorted first-order language. -/
theorem algClosed [IsAlgClosed k] : IsAlgClosed (Germ (U : Filter I) k) := by
  classical
  let R := Germ (U : Filter I) k
  let φ : (I → k) →+* R := Germ.coeRingHom _
  apply IsAlgClosed.of_exists_root
  intro p hp hpI
  let d := p.natDegree
  have hpos : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr hpI.degree_pos
  have hlead : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpI.ne_zero
  obtain ⟨q,hq⟩ := Polynomial.map_surjective φ (rep _ ) p
  let Q (i : I) : Polynomial k := q.map (Pi.evalRingHom _ i)
  have hcoeff : Germ.ofFun (fun i => (Q i).coeff d) = (p.coeff d : R) := by
    rw [← hq, Polynomial.coeff_map]
    simp only [Q,Polynomial.coeff_map, Pi.evalRingHom_apply]; rfl
  have hne : ∀ᶠ i in U, (Q i).coeff d ≠ 0 := Ultrafilter.eventually_not.mpr <| by
    intro h
    exact hlead (hcoeff.symm.trans <| Germ.coe_eq.mpr h)
  have he : ∀ᶠ i in U, ∃ a : k, (Q i).eval a = 0 := hne.mono fun i hi =>
    IsAlgClosed.exists_root _ (Polynomial.natDegree_pos_iff_degree_pos.mp
      (lt_of_lt_of_le hpos (Polynomial.le_natDegree_of_ne_zero hi))).ne'
  let a (i : I) := if h : ∃ a : k, (Q i).eval a = 0 then h.choose else 0
  have ha : (fun i => (Q i).eval (a i)) =ᶠ[U] 0 := he.mono fun i hi => by simp only [a,dif_pos hi]; exact hi.choose_spec
  refine ⟨φ a, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  change Germ.ofFun (q.eval a) = (0 : R)
  apply Germ.coe_eq.mpr
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun i => ?_) ha

  apply (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ : I => k) i) a).symm.trans
  rw [Polynomial.eval_map]; rfl

instance germCharZero [CharZero k] : CharZero (Germ (U : Filter I) k) :=
  charZero_of_injective_algebraMap (algebraMap k (Germ (U : Filter I) k)).injective
end Closed

section Realization
variable [Field k] {D : Type*} [Fintype D] (U : Ultrafilter I)

/-- Equalities of scalar products pass exactly from finite configurations to
one spatial-ultraproduct copy. -/
theorem germSum (C V : D → I → k) :
    (∑ j, Germ.ofFun (C j) * Germ.ofFun (V j) : Germ (U : Filter I) k) =
      Germ.ofFun (fun i => ∑ j, C j i * V j i) := by
  let H : (I → k) →+* Germ (U : Filter I) k := Germ.coeRingHom _
  change (∑ j, H (C j) * H (V j)) = H _
  simp only [← map_mul, ← map_sum]
  congr 1; ext; simp

/-- No constant plane equation on a coordinate trajectory over the pseudofinite
spatial base, provided each given set of `cap+1` actual copies obeyed it in only
`cap` of them. The constraint is only eventual as the template grows. -/
theorem bad_copies_finite (x : I → ℕ → D → k) (cap : ℕ)
    (hcap : ∀ (s : Finset ℕ), s.card = cap+1 → ∀ᶠ i in U,
      ∀ c : D → k, c ≠ 0 → ∃ t ∈ s, ∑ j, c j*x i t j ≠ 0)
    (c : D → Germ (U : Filter I) k) (hc : c ≠ 0) :
    {t : ℕ | ∑ j, c j * Germ.ofFun (fun i => x i t j) = 0}.Finite := by
  classical
  choose C hC using fun j => rep _ (c j)
  have hne : ∀ᶠ i in U, (fun j => C j i) ≠ 0 := Ultrafilter.eventually_not.mpr <| by
    intro h
    apply hc
    funext j
    exact (hC j).symm.trans <| Germ.coe_eq.mpr (h.mono fun i hi => congrFun hi j)
  by_contra hinf
  obtain ⟨s,hs,hsN⟩ := (show Set.Infinite _ from hinf).exists_subset_card_eq (cap+1)
  have hzero : ∀ᶠ i in U, ∀ t ∈ s, ∑ j, C j i*x i t j = 0 := by
    rw [eventually_all_finset]
    intro t ht
    have h := hs ht
    change (∑ j, c j * Germ.ofFun (fun i => x i t j)) = 0 at h
    simp only [← hC] at h
    rw [germSum U] at h
    exact Germ.coe_eq.mp h
  obtain ⟨i, ⟨hci, hz⟩, hn⟩ := (((hcap s hsN).and hzero).and hne).exists
  obtain ⟨t,ht,he⟩ := hci _ hn
  exact he (hz t ht)

variable {E : Type*} [Field E]

/-- Second ultrafilter: a genuinely varying motion over ALL constant coefficients,
not just to a statement about a prescribed countable set of lines. -/
theorem generic_independent (x : ℕ → D → E)
    (h : ∀ c : D → E, c ≠ 0 → {t : ℕ | ∑ j, c j * x t j = 0}.Finite) :
    LinearIndependent E (fun j => (Germ.ofFun (fun t => x t j) : Germ (hyperfilter ℕ : Filter ℕ) E)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hz
  by_contra hn
  have hne : c ≠ 0 := fun h => hn (by simp [h])
  let c' (j : D) (_ : ℕ) := c j
  have hrel := germSum (hyperfilter ℕ) c' (fun j t => x t j)
  have he : ∀ᶠ t in hyperfilter ℕ, ∑ j, c j * x t j = 0 :=
    Germ.coe_eq.mp (hrel.symm.trans hz)
  have he' : ∀ᶠ t in hyperfilter ℕ, ∑ j, c j * x t j ≠ 0 := hyperfilter_le_cofinite (h c hne).compl_mem_cofinite
  exact (Ultrafilter.eventually_not.mp he') he

/-- Combining the two limits requires no model-theoretic saturation or simultaneous
enumeration of copies. Larger templates need only contain the eventual finite copies. -/
theorem two_level_independent (x : I → ℕ → D → k) (cap : ℕ)
    (hcap : ∀ (s : Finset ℕ), s.card = cap+1 → ∀ᶠ i in U,
      ∀ c : D → k, c ≠ 0 → ∃ t ∈ s, ∑ j, c j*x i t j ≠ 0) :
    LinearIndependent (Germ (U : Filter I) k) (fun j =>
      (Germ.ofFun (fun t => (Germ.ofFun (fun i => x i t j) : Germ (U : Filter I) k)) :
        Germ (hyperfilter ℕ : Filter ℕ) (Germ (U : Filter I) k))) :=
  generic_independent _ (bad_copies_finite U x cap hcap)
end Realization

section Specialize
variable {R E : Type*} [CommRing R] [IsNoetherianRing R] [CommRing E]

def germize (l : Filter T) (f : T → R →+* E) : R →+* Germ l E :=
  (Germ.coeRingHom l).comp (RingHom.pi f)

/-- All vanishing identities in a Noetherian ring specialize from the germ to a
SINGLE actual input, even an infinite family of identities of unbounded degree. -/
theorem kernels (l : Filter T) (f : T → R →+* E) :
    ∀ᶠ t in l, RingHom.ker (germize l f) ≤ RingHom.ker (f t) := by
  classical
  let K := RingHom.ker (germize l f)
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian K
  have he : ∀ᶠ t in l, ∀ p ∈ S, f t p = 0 := by
    rw [eventually_all_finset]
    intro p hp
    have h : p ∈ K := hS ▸ Ideal.subset_span hp
    exact Germ.coe_eq.mp h
  exact he.mono fun t ht => (show K ≤ _ by rw [← hS]; exact Ideal.span_le.mpr ht)

variable {σ : Type*} [Finite σ] [Field k]
open MvPolynomial

omit [Finite σ] in
theorem poly_germize (l : Filter T) (s : T → σ → k) :
    germize l (fun t => eval (s t)) = (aeval (fun j => (Germ.ofFun (fun t => s t j) : Germ l k))).toRingHom := by
  ext x
  · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
    change Germ.ofFun (fun t => eval (s t) (C x)) = Germ.ofFun (fun _ => x)
    simp
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,aeval_X]
    change Germ.ofFun (fun t => eval (s t) (X x)) = Germ.ofFun (fun t => s t x)
    simp

/-- Applies to any degree of holonomy/Vandermonde tests, with the obvious
caveat that denominators must remain nonzero in the actual samples being used. -/
theorem specialize_polys (l : Filter T) (s : T → σ → k) :
    ∀ᶠ t in l, ∀ p : MvPolynomial σ k,
      aeval (fun j => (Germ.ofFun (fun t => s t j) : Germ l k)) p = 0 → eval (s t) p = 0 := by
  have h := kernels l (fun t => eval (s t))
  rw [poly_germize] at h
  exact h
end Specialize

section PolyFamilies
open MvPolynomial
variable {σ : Type*} [Field k]

/-- Evaluation of a polynomial over a ring of sequences commutes with both
pointwise evaluation and passage to a germ. -/
theorem eval_family (l : Filter I) (q : MvPolynomial σ (I → k)) (x : I → σ → k) :
    eval (fun j => (Germ.ofFun (fun i => x i j) : Germ l k)) (map (Germ.coeRingHom l) q) =
    Germ.ofFun (fun i => eval (x i) (map (Pi.evalRingHom (fun _ : I => k) i) q)) := by
  let v : σ → I → k := Function.swap x
  have h := map_eval (Germ.coeRingHom l) v q
  change eval (Germ.ofFun ∘ v) _ = _
  refine h.symm.trans ?_
  apply congrArg Germ.ofFun
  funext i
  exact map_eval (Pi.evalRingHom (fun _ : I => k) i) v q

variable [Finite σ]

/-- A sequence of polynomials of fixed degree in fixed arity is one ordinary
polynomial over the germ of the coefficient field. NO constraint on the sizes
of the original coefficient arrays across input indices. -/
theorem uniform_poly (l : Filter I) (P : I → MvPolynomial σ k) (d : ℕ)
    (hd : ∀ i, (P i).totalDegree ≤ d) :
    ∃ p : MvPolynomial σ (Germ l k), p.totalDegree ≤ d ∧ ∀ x : I → σ → k,
      eval (fun j => Germ.ofFun fun i => x i j) p = Germ.ofFun (fun i => eval (x i) (P i)) := by
  classical
  let S : Set (σ →₀ ℕ) := {s | s.sum (fun _ e => e) ≤ d}
  have hfin : S.Finite := by
    have H : {s : σ →₀ ℕ | ∀ i, s i ≤ d}.Finite :=
      (Set.Finite.pi' fun _ => Set.finite_le_nat d).preimage DFunLike.coe_injective.injOn
    apply H.subset
    intro s hs i
    exact (eq_or_ne (s i) 0).elim (fun e => e.trans_le (Nat.zero_le _))
      fun e => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr e)).trans hs
  have hsupp (i) : (P i).support ⊆ hfin.toFinset := fun m hm => hfin.mem_toFinset.mpr <|
    (Finset.le_sup (f := fun a : σ →₀ ℕ => a.sum fun _ e => e) hm).trans (hd i)
  let Q : MvPolynomial σ (I → k) := ∑ m ∈ hfin.toFinset, monomial m (fun i => coeff m (P i))
  have Qfiber (i : I) : map (Pi.evalRingHom (fun _ : I => k) i) Q = P i := by
    simp only [Q,map_sum,map_monomial,Pi.evalRingHom_apply]
    apply Eq.trans _ (support_sum_monomial_coeff (P i))
    exact (Finset.sum_subset (hsupp i) (fun m _ hm => by simp [notMem_support_iff.mp hm])).symm
  refine ⟨map (Germ.coeRingHom l) Q, ?_, ?_⟩
  · simp only [Q,map_sum,map_monomial]
    refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le ..).trans (hfin.mem_toFinset.mp hm)
  · intro x
    simpa only [Qfiber] using eval_family l Q x

/-- Simultaneously realize all bounded-reconstruction trajectories by polynomials
in ONE finite seed tuple over the spatial ultrapower. All coordinates on each
specified row remain linearly independent over that base, even for uncountably
many rows. In applications spatial indices may themselves be sequences of row IDs. -/
theorem motion_model {J D : Type*} [Fintype D] (U : Ultrafilter I) (s : I → ℕ → σ → k)
    (P : J → D → I → MvPolynomial σ k) (d cap : ℕ) (hd : ∀ a j i, (P a j i).totalDegree ≤ d)
    (hcap : ∀ a (t : Finset ℕ), t.card = cap+1 → ∀ᶠ i in U,
      ∀ c : D → k, c ≠ 0 → ∃ u ∈ t, ∑ j, c j * eval (s i u) (P a j i) ≠ 0) :
    let E := Germ (U : Filter I) k
    let y : ℕ → σ → E := fun t j => Germ.ofFun fun i => s i t j
    let ξ : σ → Germ (hyperfilter ℕ : Filter ℕ) E := fun j => Germ.ofFun fun t => y t j
    ∃ q : J → D → MvPolynomial σ E, (∀ a j, (q a j).totalDegree ≤ d) ∧
      (∀ a j t, eval (y t) (q a j) = Germ.ofFun (fun i => eval (s i t) (P a j i))) ∧
      (∀ a, LinearIndependent E (fun j => aeval ξ (q a j))) ∧
      ∀ᶠ t in hyperfilter ℕ, ∀ p : MvPolynomial σ E, aeval ξ p = 0 → eval (y t) p = 0 := by
  dsimp only
  let E := Germ (U : Filter I) k
  let y (t : ℕ) (j : σ) : E := Germ.ofFun fun i => s i t j
  let l := (hyperfilter ℕ : Filter ℕ)
  let ξ (j : σ) : Germ l E := Germ.ofFun fun t => y t j
  choose q hq hxe using fun a j => uniform_poly (U : Filter I) (P a j) d (hd a j)
  have He a j t : eval (y t) (q a j) = Germ.ofFun (fun i => eval (s i t) (P a j i)) := hxe a j (fun i => s i t)
  refine ⟨q,hq,He,?_,specialize_polys l y⟩
  intro a
  have hx (j : D) : aeval ξ (q a j) = Germ.ofFun (fun t => eval (y t) (q a j)) :=
    DFunLike.congr_fun (poly_germize l y).symm _
  change LinearIndependent E (fun j => aeval ξ (q a j))
  simp only [hx, He]
  exact two_level_independent U _ cap (hcap a)
end PolyFamilies
end Erdos101.MotionGerm24
/-!
# Returning a generic moving polynomial incidence test to finite arrays

Internality means that a single family of tests on finite spatial arrays
represents the limiting test on *every* sequence of inputs. In particular the
chosen events form actual subfamilies in each finite template. This matters
for using an asymptotic density statement after introducing external algebraic
curves, external coefficients, or the comparison of curve equations.
-/
noncomputable section
namespace Erdos101.MotionGerm24
open Filter MvPolynomial Submodule
variable {E K σ : Type*} [Field E] [Field K]

/- Coefficient contraction as in f269 (CurveDescent20). Here we need the
*converse* implication as well and therefore use all linear functionals, then
replace the resulting family by finitely many using Noetherianity. -/
private def contract [Algebra E K] (f : K →ₗ[E] E) (p : MvPolynomial σ K) : MvPolynomial σ E :=
  ⟨Finsupp.mapRange f (map_zero _) (AddMonoidAlgebra.coeff p)⟩

private lemma contract_eval [Algebra E K] (f : K →ₗ[E] E) (p : MvPolynomial σ K) (v : σ → E) :
    eval v (contract f p) = f (eval (algebraMap E K ∘ v) p) := by
  classical
  have hs : (contract f p).support ⊆ p.support := Finsupp.support_mapRange (hf := map_zero f)
  rw [eval_eq, eval_eq, map_sum]
  calc
    _ = ∑ d ∈ p.support, coeff d (contract f p) * ∏ i ∈ d.support, v i ^ d i :=
      Finset.sum_subset hs fun d _ hd => by simp [notMem_support_iff.mp hd]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      change f (coeff d p) * _ = f (coeff d p * _)
      simp_rw [Function.comp_apply, ← map_pow, ← map_prod]
      rw [mul_comm (coeff d p), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A single polynomial vanishing test over an arbitrary extension, pulled back
to the ground field, is defined by a finite list of genuine polynomial tests
over the ground field. No elementary embedding assumed, fields need not be
algebraically closed. -/
theorem trace_equation [Finite σ] (φ : E →+* K) (p : MvPolynomial σ K) :
    ∃ F : Finset (MvPolynomial σ E), ∀ v : σ → E,
      eval (φ ∘ v) p = 0 ↔ ∀ q ∈ F, eval v q = 0 := by
  classical
  let _ := φ.toAlgebra
  let S := Set.range (fun f : K →ₗ[E] E => contract f p)
  obtain ⟨F,hF,hgen⟩ := (fg_span_iff_fg_span_finset_subset (R := MvPolynomial σ E) S).mp
    (IsNoetherian.noetherian _)
  refine ⟨F,fun v => ⟨?_, ?_⟩⟩
  · intro hv q hq
    obtain ⟨f,rfl⟩ := hF hq
    rw [contract_eval]
    exact (congrArg f hv).trans (map_zero _)
  · intro h
    refine (Module.forall_dual_apply_eq_zero_iff E _).mp fun f => ?_
    change f (eval (algebraMap E K ∘ v) p) = 0
    rw [← contract_eval]
    have hs : Ideal.span S ≤ RingHom.ker (eval v) := by
      rw [show Ideal.span S = Ideal.span (F : Set _) from hgen, Ideal.span_le]
      exact h
    exact hs (Ideal.subset_span (Set.mem_range_self f))

section Predicates
variable {I k : Type*} {U : Ultrafilter I}
abbrev Spatial (U : Ultrafilter I) (k : Type*) := Germ (U : Filter I) k

def Internal (U : Ultrafilter I) {k σ : Type*} (P : (σ → Spatial U k) → Prop) : Prop :=
  ∃ p : I → (σ → k) → Prop, ∀ x : I → σ → k,
    P (fun j => Germ.ofFun (fun i => x i j)) ↔ ∀ᶠ i in U, p i (x i)

namespace Internal
variable {P Q : (σ → Spatial U k) → Prop}
theorem congr (hp : Internal U P) (h : ∀ x, P x ↔ Q x) : Internal U Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p, fun x => (h _).symm.trans (hp x)⟩

theorem neg (h : Internal U P) : Internal U fun v => ¬ P v := by
  obtain ⟨p,hp⟩ := h
  exact ⟨fun i x => ¬p i x, fun x => (hp x).not.trans Ultrafilter.eventually_not.symm⟩

theorem both (h : Internal U P) (g : Internal U Q) : Internal U fun v => P v ∧ Q v := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨fun i x => p i x ∧ q i x, fun x => ((hp x).and (hq x)).trans eventually_and.symm⟩

theorem either (h : Internal U P) (g : Internal U Q) : Internal U fun v => P v ∨ Q v := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨fun i x => p i x ∨ q i x, fun x => ((hp x).or (hq x)).trans Ultrafilter.eventually_or.symm⟩

theorem all {D : Type*} [Finite D] {p : D → (σ → Spatial U k) → Prop} (h : ∀ i, Internal U (p i)) :
    Internal U (fun x => ∀ i, p i x) := by
  choose q hq using h
  refine ⟨fun n x => ∀ i, q i n x, fun x => ?_⟩
  simp only [hq, eventually_all]

theorem ex {D : Type*} [Finite D] {p : D → (σ → Spatial U k) → Prop} (h : ∀ i, Internal U (p i)) :
    Internal U (fun x => ∃ i, p i x) :=
  (all fun i => (h i).neg).neg.congr fun x => by simp

variable [Field k]

/-- Internal polynomial coefficients may vary with the spatial template, but
all evaluation tests are represented by ordinary finite polynomials. -/
theorem poly (U : Ultrafilter I) (p : MvPolynomial σ (Spatial U k)) :
    Internal U fun x => eval x p = 0 := by
  have sur : Function.Surjective (Germ.coeRingHom (U : Filter I) : (I → k) →+* _) := fun z => rep _ z
  obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective (Germ.coeRingHom (U : Filter I)) sur p
  refine ⟨fun i x => eval x ((MvPolynomial.map (Pi.evalRingHom (fun _ : I => k) i)) q) = 0, fun x => ?_⟩
  dsimp only
  rw [eval_family (U : Filter I) q x]
  exact Germ.coe_eq

theorem external [Finite σ] {L : Type*} [Field L] (φ : Spatial U k →+* L) (p : MvPolynomial σ L) :
    Internal U (fun x => eval (φ ∘ x) p = 0) := by
  classical
  obtain ⟨F,H⟩ := trace_equation φ p
  have h : Internal U (fun x : σ → Spatial U k => ∀ q : F, eval x (q : MvPolynomial σ (Spatial U k)) = 0) :=
    all (p := fun q : F => fun x => eval x (q : MvPolynomial σ (Spatial U k)) = 0) (fun q => poly U q.val)
  exact h.congr fun x => (Subtype.forall.trans (H x).symm)
end Internal

section Pivot
variable {L D : Type*} [Field L] (a : D → L) (j : D)
def clear : (D → L) →ₗ[L] (D → L) :=
  a j • LinearMap.id - (LinearMap.proj j).smulRight a

@[simp] lemma clear_apply (v : D → L) (w : D) : clear a j v w = a j * v w - v j * a w := rfl

lemma pivot_mem {b : D → L} (W : Submodule L (D → L)) (h : a j ≠ 0) :
    b ∈ L ∙ a ⊔ W ↔ clear a j b ∈ W.map (clear a j) := by
  constructor
  · rintro hb
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hb
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    have h0 : clear a j a = 0 := by ext w; simp
    exact ⟨v,hv,by simp [h0]⟩
  · rintro ⟨v,hv,he⟩
    let c : L := (b j - v j) / a j
    refine mem_sup.mpr ⟨c • a, mem_span_singleton.mpr ⟨c,rfl⟩, v,hv, ?_⟩
    ext w
    have hw := congrFun he w
    change a j * v w - v j * a w = a j * b w - b j * a w at hw
    change (b j - v j)/a j * a w + v w = b w
    field_simp
    linear_combination hw
end Pivot

variable {L D : Type*} [Field k] [Field L]
def value (φ : Spatial U k →+* L) (v : D → MvPolynomial σ L) (x : σ → Spatial U k) : D → L :=
  fun j => eval (φ ∘ x) (v j)

def Fit {m : ℕ} (φ : Spatial U k →+* L) (A : Fin m → D → MvPolynomial σ L)
    (b : D → MvPolynomial σ L) (x : σ → Spatial U k) : Prop :=
  value φ b x ∈ span L (Set.range fun i => value φ (A i) x)

private def transform (a : D → MvPolynomial σ L) (j : D) (b : D → MvPolynomial σ L) : D → MvPolynomial σ L :=
  fun d => a j*b d-b j*a d
private lemma transform_eval (φ : Spatial U k →+* L) (a b : D → MvPolynomial σ L) (j : D) (x : σ → Spatial U k) :
    value φ (transform a j b) x = clear (value φ a x) j (value φ b x) := by
  ext d; simp [value,transform]

/-- Internal rank tests with genuinely external coefficients. Proof uses
fraction-free row elimination, so no special choice of pivot or rank order is
part of the input. -/
theorem internal_span [Finite D] [Finite σ] (φ : Spatial U k →+* L) (m : ℕ) (A : Fin m → D → MvPolynomial σ L)
    (b : D → MvPolynomial σ L) : Internal U (Fit φ A b) := by
  classical
  induction m generalizing b with
  | zero =>
    apply (Internal.all fun j => Internal.external φ (b j)).congr
    intro x
    simp only [Fit,Set.range_eq_empty,span_empty,Submodule.mem_bot,_root_.funext_iff,value,Pi.zero_apply]
  | succ n ih =>
    let a := A 0
    let T := fun i : Fin n => A i.succ
    have iz := Internal.all (fun j => Internal.external φ (a j))
    have is := ih T b
    have ip := Internal.ex (fun j => (Internal.external φ (a j)).neg.both <|
      ih (fun i => transform a j (T i)) (transform a j b))
    apply ((iz.both is).either ip).congr
    intro x
    let v := value φ a x
    let W := span L (Set.range fun i => value φ (T i) x)
    have hfit : Fit φ A b x ↔ value φ b x ∈ L ∙ v ⊔ W := by
      unfold Fit
      rw [Fin.range_fin_succ, span_insert]
      rfl
    have h0 : (∀ j, eval (φ ∘ x) (a j) = 0) ↔ v = 0 := ⟨fun h => funext h, fun h j => congrFun h j⟩
    have hj (j : D) : Fit φ (fun i => transform a j (T i)) (transform a j b) x ↔
        clear v j (value φ b x) ∈ W.map (clear v j) := by
      simp only [Fit, transform_eval, W, map_span, ← Set.range_comp]
      rfl
    rw [hfit]
    simp only [h0, hj]
    by_cases hv : v = 0
    · simp [show Fit φ T b x ↔ value φ b x ∈ W from Iff.rfl, ← show ∀ j, v j = eval (φ ∘ x) (a j) from fun _ => rfl, hv]
    · obtain ⟨j,hjv⟩ := Function.ne_iff.mp hv
      have hjv' : v j ≠ 0 := hjv
      constructor
      · rintro (⟨z,_⟩ | ⟨w,hw,hy⟩)
        · exact (hv z).elim
        · exact (pivot_mem v w W hw).mpr hy
      · intro h
        exact Or.inr ⟨j,hjv',(pivot_mem v j W hjv').mp h⟩
/-- Linear dual description of the test, for visiting by a trajectory whose
homogeneous defining equations are expressed as their coefficient kernel. -/
private theorem kernel_test {J : Type*} [Fintype D] (a : J → D → L) (b : D → L) :
    (∀ c : D → L, (∀ i, ∑ d, c d * a i d = 0) → ∑ d, c d * b d = 0) ↔
      b ∈ span L (Set.range a) := by
  classical
  constructor
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    let c (d : D) := f ((Pi.basisFun L D) d)
    have hc (w : D → L) : ∑ d, c d * w d = f w := by
      have h := congrArg f ((Pi.basisFun L D).sum_repr w)
      simpa [c, map_sum, map_smul, Pi.basisFun_repr, mul_comm] using h
    rw [← hc]
    exact h c fun i => (hc _).trans ((mem_dualAnnihilator f).mp hf _ (subset_span (Set.mem_range_self i)))
  · intro hb c hc
    let f := Fintype.linearCombination L c
    have he (w : D → L) : ∑ d, c d * w d = f w := by simp [f, Fintype.linearCombination_apply, mul_comm]
    have h : span L (Set.range a) ≤ f.ker := span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ (he _).symm.trans (hc i)
    exact (he b).trans (h hb)

/-- Resolve any finite list of extension-field polynomial function values into a
single finite coordinate matrix of polynomial functions over the base. -/
theorem coordinates {M : Type*} [Field M] [Algebra L M] [Fintype D]
    (f : D → MvPolynomial σ M) :
    ∃ n : ℕ, ∃ A : Fin n → D → MvPolynomial σ L, ∀ c : D → L, ∀ x : σ → L,
      (∑ d, c d • eval (algebraMap L M ∘ x) (f d)) = 0 ↔
      ∀ i, ∑ d, c d * eval x (A i d) = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace L M
  let S := Finset.univ.biUnion (fun d : D => (f d).support.biUnion fun m => (B.repr (coeff m (f d))).support)
  let A (j : Module.Basis.ofVectorSpaceIndex L M) (d : D) := contract (B.coord j) (f d)
  have hA {j} (hj : j ∉ S) (d : D) : A j d = 0 := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_zero]
    change (B.repr (coeff m (f d))) j = 0
    apply Finsupp.notMem_support_iff.mp
    intro h
    apply hj (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ d,Finset.mem_biUnion.mpr ⟨m,?_,h⟩⟩)
    by_contra hm
    simp [notMem_support_iff.mp hm] at h
  let e := (Finite.equivFin S).symm
  refine ⟨Nat.card S,fun i => A (e i),fun c x => ?_⟩
  let z (d : D) := eval (algebraMap L M ∘ (x)) (f d)
  have he (j) (d : D) : eval x (A j d) = B.coord j (z d) := contract_eval ..
  change (∑ d, c d • z d) = 0 ↔ (∀ i, ∑ d, c d * eval x (A (e i) d) = 0)
  have Heq (j) : (∑ d, c d * eval x (A j d)) = B.coord j (∑ d, c d • z d) := by
    simp [map_sum, he, map_smul]
  constructor
  · intro h i
    simp only [Heq,h,map_zero]
  · intro h
    apply B.repr.injective
    ext j
    rw [map_zero,Finsupp.zero_apply]
    change B.coord j _ = 0
    rw [← Heq]
    by_cases hj : j ∈ S
    · obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      simpa [hi] using h i
    · simp only [hA hj, map_zero, mul_zero, Finset.sum_const_zero]

/-- Generic visiting/equation-containment. Suppose a test parameter tuple `x`
belongs to the spatial ultrapower `E`. Compute finitely many trajectory
monomials `f_d(x)` using coefficients in the FUNCTION field `M` and static
monomials `g_d(x)` with coefficients in its CONSTANT field `L`, with any
E→L→M. Ask if **every L-linear relation among the f_d** also vanishes on the
g_d. Returns actual tests on each original array, representing the property
for every sequence x, with no bound on trdeg or [M:L]. Used for containment
of a static center in a degree-bounded dynamic curve by taking monomial powers
for d; works for kernel/row rank tests more generally. -/
theorem internal_visiting {M : Type*} [Field M] [Algebra L M] [Fintype D] [Finite σ]
    (φ : Spatial U k →+* L) (f : D → MvPolynomial σ M) (g : D → MvPolynomial σ L) :
    Internal U fun x => ∀ c : D → L,
      (∑ d, c d • eval (algebraMap L M ∘ (φ ∘ x)) (f d)) = 0 →
      ∑ d, c d * eval (φ ∘ x) (g d) = 0 := by
  classical
  obtain ⟨n,A,hA⟩ := coordinates (L := L) f
  apply (internal_span φ n A g).congr
  intro x
  simp only [hA,Fit]
  exact (kernel_test _ _).symm

/-- Compare the entire spaces of equations on two moving rows; their
function fields may be unrelated extensions of the same coefficient field. -/
theorem internal_inclusion {M N : Type*} [Field M] [Field N] [Algebra L M] [Algebra L N]
    [Fintype D] [Finite σ] (φ : Spatial U k →+* L) (f : D → MvPolynomial σ M) (g : D → MvPolynomial σ N) :
    Internal U fun x => ∀ c : D → L,
      (∑ d, c d • eval (algebraMap L M ∘ (φ ∘ x)) (f d)) = 0 →
      (∑ d, c d • eval (algebraMap L N ∘ (φ ∘ x)) (g d)) = 0 := by
  classical
  obtain ⟨n,A,hA⟩ := coordinates (L := L) g
  apply (Internal.all (fun i => internal_visiting φ f (A i))).congr
  intro x
  simp only [hA]
  exact ⟨fun h c hc i => h i c hc, fun h i c hc => h c hc i⟩

theorem internal_eq_relations {M N : Type*} [Field M] [Field N] [Algebra L M] [Algebra L N]
    [Fintype D] [Finite σ] (φ : Spatial U k →+* L) (f : D → MvPolynomial σ M) (g : D → MvPolynomial σ N) :
    Internal U fun x => ∀ c : D → L,
      (∑ d, c d • eval (algebraMap L M ∘ (φ ∘ x)) (f d)) = 0 ↔
      (∑ d, c d • eval (algebraMap L N ∘ (φ ∘ x)) (g d)) = 0 := by
  exact ((internal_inclusion φ f g).both (internal_inclusion φ g f)).congr
    fun _ => ⟨fun h c => ⟨h.1 c, h.2 c⟩, fun h => ⟨fun c => (h c).mp,fun c => (h c).mpr⟩⟩
end Predicates
end Erdos101.MotionGerm24
#print axioms Erdos101.MotionGerm24.algClosed
#print axioms Erdos101.MotionGerm24.two_level_independent
#print axioms Erdos101.MotionGerm24.specialize_polys
#print axioms Erdos101.MotionGerm24.motion_model
#print axioms Erdos101.MotionGerm24.trace_equation
#print axioms Erdos101.MotionGerm24.internal_span
#print axioms Erdos101.MotionGerm24.internal_visiting
#print axioms Erdos101.MotionGerm24.internal_eq_relations
