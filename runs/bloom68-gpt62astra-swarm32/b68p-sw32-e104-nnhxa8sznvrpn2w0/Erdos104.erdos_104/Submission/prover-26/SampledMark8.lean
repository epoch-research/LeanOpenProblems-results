import Submission.LensAlgebraicity8
import Submission.CircleCollisions8

/-! # Forward algebraic wires on sampled true marks

The model of the sampled points is *literally* the ring of germs on the witness
ultrafilter, with center and all primaries read from an actual retained mark.
The scope includes the f456 sigma sampler and its product-filter counterpart;
only the commuting coefficient embedding is needed. -/

noncomputable section
namespace Erdos104.SampledMark8
open Filter ESCapture ScalarProjection8 SamplerPolynomial8 CircleCollisions8
open scoped IntermediateField

variable {I J : Type*} {E : I → Type*} {U : Ultrafilter I} {V : Ultrafilter J}

abbrev pt (M : (i : I) → Marks (E i)) (π : J → I) (e : (j : J) → E (π j)) (r : Fin 3) (j : J) : Pt :=
  (M (π j)).p r (e j)
abbrev center (M : (i : I) → Marks (E i)) (π : J → I) (e : (j : J) → E (π j)) (j : J) : Pt :=
  (M (π j)).center (e j)

/-- Split length identity on a finite true mark, oriented primary minus center. -/
theorem split_unit {p q : Pt} (h : IsUnitFrom p q) : (z p-z q)*(w p-w q)=1 := by
  have h' : ((q.1 : ℂ) - (p.1 : ℂ))^2 + ((q.2 : ℂ)-(p.2 : ℂ))^2 = 1 := by
    exact_mod_cast (h : (q.1-p.1)^2+(q.2-p.2)^2=1)
  unfold z w
  linear_combination h' - ((q.2 : ℂ)-(p.2 : ℂ))^2 * Complex.I_sq

/-- Incidence and role separation at the *same* sampled mark. -/
theorem geometry {M : (i : I) → Marks (E i)} {π : J → I} {e : (j : J) → E (π j)}
    (hm : ∀ᶠ j in V, e j ∈ (M (π j)).sites) :
    (∀ r, (zGerm V (pt M π e r) - zGerm V (center M π e)) *
      (wGerm V (pt M π e r) - wGerm V (center M π e)) = 1) ∧
    Function.Injective (fun r => zGerm V (pt M π e r)) ∧
    Function.Injective (fun r => wGerm V (pt M π e r)) := by
  refine ⟨fun r => Germ.coe_eq.mpr (hm.mono fun j hj => split_unit ((M (π j)).unit r _ hj)), ?_, ?_⟩
  · intro r s h
    obtain ⟨j,hj,hjs⟩ := (hm.and (Germ.coe_eq.mp h)).exists
    exact (M (π j)).proper (e j) hj (z_injective hjs)
  · intro r s h
    obtain ⟨j,hj,hjs⟩ := (hm.and (Germ.coe_eq.mp h)).exists
    exact (M (π j)).proper (e j) hj (w_injective hjs)

/-- Interface accepting exactly the last component of f468's scalar-projection
conclusion (hence no degree uniformization or additional regularity of supports).
No estimates or structural results about the sampler have been assumed in `mark_forward`:
only the listed transcendentality tests, independently supplied by cubic sampling.
- Distinct roles `r,s` determine both coordinates of the lens up to algebraicity.
- The transcendental first coordinate of that lens forces the third point into a
  finite section of the (possibly reducible and singular) named support. -/
theorem mark_forward {M : (i : I) → Marks (E i)} {π : J → I} {e : (j : J) → E (π j)}
    (hπ : Tendsto π V U) [Algebra (FieldAt U ℂ) (FieldAt V ℂ)] (D : ℕ)
    {τ : I → ℝ} {F : I → Fin 3 → MvPolynomial (Fin 2) ℝ}
    (H : ∀ᶠ i in U, ∀ r, PrimaryEquationsOn (τ i) (F i r) D ((M i).sites.image ((M i).p r) : Set Pt))
    (hm : ∀ᶠ j in V, e j ∈ (M (π j)).sites) (r s t : Fin 3) (hrs : r ≠ s)
    (hr : Transcendental (FieldAt U ℂ) (ellGerm V π τ (pt M π e r)))
    (hs : Transcendental (FieldAt U ℂ) (ellGerm V π τ (pt M π e s)))
    (ht : Transcendental (FieldAt U ℂ) (zGerm V (pt M π e t)))
    (hq : Transcendental (FieldAt U ℂ) (zGerm V (center M π e)))
    (hc : Compatible ℂ U V π := by intro f; rfl) :
    IsAlgebraic (FieldAt U ℂ)⟮ellGerm V π τ (pt M π e r),ellGerm V π τ (pt M π e s)⟯
      (ellGerm V π τ (pt M π e t)) := by
  have W (i : Fin 3) : PrimaryAt U D τ (F · i) (ellGerm V π τ (pt M π e i))
      (zGerm V (pt M π e i)) (wGerm V (pt M π e i)) :=
    sampledRoles hπ H _ (hm.mono fun _ hj => Finset.mem_image_of_mem _ hj) hc
  obtain ⟨hinc, hz, _⟩ := geometry hm
  apply LensAlgebraicity8.shared_scalar ((W r).over_scalar hr) ((W s).over_scalar hs)
    ((W t).lz.isAlgebraic_left ht) hq (hz.ne hrs) _ (W t).zw.ne_zero (W t).zw.aeval_zero
    (hinc r) (hinc s) (hinc t)

/-! A convenience for common-third sigma records with arbitrary, already-thinned true
collision sets. No class, interpolation relation or multiplicity bound is needed here. -/
section Sigma
variable (M : (i : I) → Marks (E i)) (A : (i:I) → Finset (E i × E i))

abbrev pick (side : Fin 2) (j : (i : I) × (A i : Type _)) : E j.1 :=
  ![j.2.val.1,j.2.val.2] side

theorem pick_mem {U : Ultrafilter I} {N : I → ℕ} (S : Sampler U N (fun i => ↥(A i)))
    (ha : ∀ᶠ i in U, A i ⊆ (M i).collisions) (side : Fin 2) :
    ∀ᶠ j in S.V, pick A side j ∈ (M j.1).sites := by
  filter_upwards [S.toStage.eventually ha] with j hj
  obtain ⟨h₁,h₂,_⟩ := CollisionPairs8.mem_hits.mp (hj j.2.property)
  fin_cases side <;> assumption

/-- One forward witness over either side of an f456 sampler's *own* ordered pairs of
marks. `side=0/1` uses the first/second mark. The order of the other three arguments
is exactly the order of the requested scalar coordinates, so this specializes also to
other two-point inputs/outputs by reordering the roles. -/
theorem forward_sigma {U : Ultrafilter I} {N : I → ℕ} (S : Sampler U N (fun i => ↥(A i)))
    (ha : ∀ᶠ i in U, A i ⊆ (M i).collisions) {D : ℕ} {τ : I → ℝ}
    {F : I → Fin 3 → MvPolynomial (Fin 2) ℝ}
    (H : ∀ᶠ i in U, ∀ r, PrimaryEquationsOn (τ i) (F i r) D ((M i).sites.image ((M i).p r) : Set Pt))
    (side : Fin 2) (r s t : Fin 3) (hrs : r ≠ s) :
    letI := S.baseTop ℂ
    let p := pt M Sigma.fst (pick A side)
    let c := center M Sigma.fst (pick A side)
    let x := fun i => ellGerm S.V Sigma.fst τ (p i)
    Transcendental (FieldAt U ℂ) (x r) → Transcendental (FieldAt U ℂ) (x s) →
    Transcendental (FieldAt U ℂ) (zGerm S.V (p t)) → Transcendental (FieldAt U ℂ) (zGerm S.V c) →
    IsAlgebraic (FieldAt U ℂ)⟮x r,x s⟯ (x t) := by
  let := S.baseTop ℂ
  dsimp only
  exact mark_forward S.toStage D H (pick_mem M A S ha side) r s t hrs

end Sigma
end Erdos104.SampledMark8
