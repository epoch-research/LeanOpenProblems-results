import Submission.NamedCall24
import Submission.VisitPair24

/-! # The actual register mask split

Each role in a panel reads the same row catalogue through its own map. Name
implicit curves on *quotient* row IDs, without identifying distinct rows on
the same curve. Both arms keep a genuinely internal, quadratically dense
family of events, and retain the original chart and seed specializations.
-/
noncomputable section
namespace Erdos101.CurveData24.Register
open Filter MvPolynomial VisitMask24 MaskTest24 MotionCommon24 Trajectory31
open scoped Classical
variable {I k σ : Type*} {R A E : I → Type*} [Field k] [Finite σ]
variable {U : Ultrafilter I} {s : I → ℕ → σ → k} {d : ℕ}

/-- The true row ID, common to the projection, bad lists and curve name.
No row representative has to be chosen after the split. -/
abbrev key24 (U : Ultrafilter I) (row : Fin 3 → ∀ i, E i → R i) (j : Fin 3) (e : ∀ i, E i) : (U : Filter I).Product R :=
  ((fun i => row j i (e i)) : (U : Filter I).Product R)

abbrev center24 (G : Register U s d) (site : ∀ i, A i → k × k) (pin : ∀ i, E i → A i) (e : ∀ i, E i) : G.L × G.L :=
  (G.κ (Germ.ofFun (fun i => (site i (pin i (e i))).1)), G.κ (Germ.ofFun (fun i => (site i (pin i (e i))).2)))

/-- Point meets no projective trajectory, in the exact constant form used by
`Seeded.nonvisiting_flat`. Not a leaky affine certificate. -/
abbrev Miss24 {L M : Type*} [Field L] [Field M] [Algebra L M] (a : L × L) (q : Fin 3 → M) :=
  ∃ (m : ℕ) (f : MvPolynomial (Fin 3) L), f.IsHomogeneous m ∧ eval₂ (algebraMap L M) q f = 0 ∧ eval ![a.1,a.2,1] f ≠ 0

abbrev Branches24 (G : Register U s d) (p : ∀ i, R i → Fin 3 → MvPolynomial σ k)
    (site : ∀ i, A i → k × k) (pin : ∀ i, E i → A i) (row : Fin 3 → ∀ i, E i → R i)
    {N : Type*} (nm : (U : Filter I).Product R → N) (form : N → Bi G.L)
    (n : I → ℕ) (full : ∀ i, Finset (E i)) (K : ℕ) : Prop :=
  ∃ u v : Fin 3, u ≠ v ∧ ∃ keep : ∀ i, Finset (E i),
    (∀ᶠ i in U, keep i ⊆ full i ∧ n i^2 ≤ (16*(8*K)^2)*(keep i).card) ∧
    ((∀ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ keep i) → ∀ j ∈ ({u,v} : Set (Fin 3)),
      Miss24 (G.center24 site pin e) (G.mover p (fun i => row j i (e i)))) ∨
     (∃ w : (U : Filter I).Product R, ∀ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ keep i) →
       Polynomial.evalEval (G.center24 site pin e).1 (G.center24 site pin e).2 (form (nm w)) = 0 ∧
       nm (key24 U row u e) = nm w ∧ nm (key24 U row v e) = nm w))

/-- The concrete named-implicit output of `namedCall24` connects to both arm
interfaces at once. The projective room and finite packet hypotheses stay
outside this lemma. -/
theorem branches [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, Nonempty (R i)]
    (G : Register U s d) (p : ∀ i, R i → Fin 3 → MvPolynomial σ k)
    (site : ∀ i, A i → k × k) (hs : ∀ᶠ i in U, Function.Injective (site i))
    (pin : ∀ i, E i → A i) (row : Fin 3 → ∀ i, E i → R i)
    {B D : ℕ} {N : Type*} (nm : (U : Filter I).Product R → N) (form : N → Bi G.L)
    (qLI : ∀ b : ∀ i, R i, LinearIndependent G.L (G.mover p b))
    (per : ∀ b, let q := movingID U G.κ d G.z p b
      Implicit (q 0/q 2) (q 1/q 2) B (form (nm b)))
    (hD : Overlap (fun name => {z : G.L × G.L | Polynomial.evalEval z.1 z.2 (form name) = 0}) D)
    (n : I → ℕ) (full : ∀ i, Finset (E i)) {K : ℕ} (hK : 0<K)
    (hn : Tendsto n U atTop) (hd : ∀ᶠ i in U, n i^2 ≤ K*(full i).card)
    (hA : ∀ᶠ i in U, Fintype.card (A i) ≤ n i)
    (hR : ∀ᶠ i in U, ∀ j, ((full i).image (row j i)).card ≤ n i)
    (hI : ∀ᶠ i in U, ∀ j, ((full i):Set _).InjOn (fun e => (pin i e,row j i e))) :
    G.Branches24 p site pin row nm form n full K := by
  let Z := fun name => {z : G.L × G.L | Polynomial.evalEval z.1 z.2 (form name)=0}
  let H := points U G.κ site hs
  let name := fun (b : ∀ i, R i) => nm ((b : (U : Filter I).Product R))
  have nz (b : ∀ i, R i) : G.mover p b 2 ≠ 0 := (qLI b).ne_zero 2
  have degree (b : ∀ i, R i) := (per (b : (U : Filter I).Product R)).bounded
  have ideal (b : ∀ i, R i) := (per (b : (U : Filter I).Product R)).ideal
  obtain ⟨C,hC⟩ := exact_mask U G.κ d B G.z p site hs form name nz
    (fun b => ⟨(degree b).1, fun j _ => (degree b).2 j⟩) ideal
  have hnum : ∀ᶠ i in U, D*(4*(8*K))^2 < n i := hn.eventually_gt_atTop _
  obtain ⟨u,v,huv,T,hT,h⟩ := VisitPair24.dichotomy (R := fun _ => R) H Z (fun _ => C) hK hD n full pin row hnum hd hA hR hI
  refine ⟨u,v,huv,T,hT,?_⟩
  rw [hC] at h
  rcases h with hm | ⟨w, hw⟩
  · left
    intro e he j hj
    have hm' := hm e he
    have hmiss : G.center24 site pin e ∉ Z (name (fun i => row j i (e i))) := by
      rcases hj with (rfl | hj)
      · exact hm'.1
      · obtain rfl : j=v := hj; exact hm'.2
    let a := G.center24 site pin e
    let b := fun i => row j i (e i)
    have ht := covers_iff (G.mover p b) (nz b) a.1 a.2 (form (name b)) (degree b).1 (fun j _ => (degree b).2 j) (ideal b)
    obtain ⟨f,h1,h2,h3⟩ := miss _ _ _ (ht.not.mpr hmiss)
    exact ⟨B+B,f,h1,h2,h3⟩
  · exact Or.inr ⟨(w : (U : Filter I).Product R),hw⟩

end Erdos101.CurveData24.Register
#print axioms Erdos101.CurveData24.Register.branches
