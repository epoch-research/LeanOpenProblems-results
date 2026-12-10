import Submission.E101.Additive.Incid
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # A finite faithful slope-offset chart

Choose two linear functionals over the input field. The first separates the
points and makes every tested direction nonvertical. The second separates
the finitely many normalized transverse differences. The chart therefore
reflects both proportionality and equality of offsets on the tested lists.
The construction does not require an ambient dimension or a line cap.
-/
noncomputable section
open Finset Function Submodule
open scoped Classical
namespace E101.Incid

/-- Two scalar readings, in the same field as the original vector table. -/
structure Chart (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  x : V →ₗ[k] k
  y : V →ₗ[k] k

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
namespace Chart
variable (L : Chart k V)

def point : V →ₗ[k] k × k := L.x.prod L.y

def slope (d : V) : k := L.y d / L.x d

/-- The scalar offset is a linear map, also on point differences. -/
def intercept (d : V) : V →ₗ[k] k := L.y - L.slope d • L.x

theorem intercept_apply (d p : V) : L.intercept d p = offset (L.slope d) (L.point p) := rfl

theorem intercept_self {d : V} (h : L.x d ≠ 0) : L.intercept d d = 0 := by
  change L.y d - (L.y d/L.x d)*L.x d = 0
  rw [div_mul_cancel₀ _ h,sub_self]

structure FaithfulOn (X D : Finset V) : Prop where
  points : (X : Set V).InjOn L.point
  nonvertical : ∀ d ∈ D, L.x d ≠ 0
  slopes : ∀ d ∈ D, ∀ e ∈ D, L.slope d = L.slope e ↔ d ∈ span k {e}
  offsets : ∀ d ∈ D, ∀ p ∈ X, ∀ q ∈ X, L.intercept d p = L.intercept d q ↔ p-q ∈ span k {d}

end Chart

private theorem avoid_zeros [Infinite k] (S : Finset V) :
    ∃ f : V →ₗ[k] k, ∀ v ∈ S, v ≠ 0 → f v ≠ 0 := by
  let A := S.filter (· ≠ 0)
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := k)
    (fun i : A => (i : V)) (fun i => (mem_filter.mp i.2).2)
  exact ⟨f, fun v hv hn => hf ⟨v,mem_filter.mpr ⟨hv,hn⟩⟩⟩

/-- A **single** linear chart works simultaneously for the finite point
and direction lists. Proportional direction representatives are allowed;
only the zero vector is excluded. Include any further finite differences
whose values must remain distinct in `X` when choosing this chart. -/
theorem exists_chart [Infinite k] (X D : Finset V) (nz : ∀ d ∈ D, d ≠ 0) :
    ∃ L : Chart k V, L.FaithfulOn X D := by
  let T := D ∪ (X ×ˢ X).image (fun p => p.1-p.2)
  have dif {p q : V} (hp : p ∈ X) (hq : q ∈ X) : p-q ∈ T :=
    mem_union_right _ (mem_image_of_mem _ (mk_mem_product hp hq))
  obtain ⟨f,hf⟩ := avoid_zeros (k := k) T
  have nv (d) (hd : d ∈ D) : f d ≠ 0 := hf d (mem_union_left _ hd) (nz d hd)
  let transverse (z : V × V) := z.2 - (f z.2 / f z.1) • z.1
  obtain ⟨g,hg⟩ := avoid_zeros (k := k) ((D ×ˢ T).image transverse)
  let L : Chart k V := ⟨f,g⟩
  have test {d v : V} (hd : d ∈ D) (hv : v ∈ T) : L.intercept d v = 0 ↔ v ∈ span k {d} := by
    constructor
    · intro h
      have he : g (transverse (d,v)) = L.intercept d v := by
        change g (v - (f v / f d) • d) = g v - (g d / f d)*f v
        rw [map_sub,map_smul,smul_eq_mul]; ring
      have z : transverse (d,v) = 0 := by
        by_contra hn
        exact hg _ (mem_image_of_mem _ (mk_mem_product hd hv)) hn (he.trans h)
      exact mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp z).symm⟩
    · intro hm
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hm
      rw [map_smul,L.intercept_self (nv d hd),smul_zero]
  refine ⟨L,⟨?_,nv,?_,?_⟩⟩
  · intro p hp q hq eq
    have e : f p = f q := congrArg Prod.fst eq
    by_contra ne
    exact hf _ (dif hp hq) (sub_ne_zero.mpr ne) (by rw [map_sub,e,sub_self])
  · intro d hd e he
    change g d/f d = g e/f e ↔ _
    rw [div_eq_iff (nv d hd), ← sub_eq_zero]
    exact test he (mem_union_left _ hd)
  · intro d hd p hp q hq
    rw [← sub_eq_zero, ← map_sub]
    exact test hd (dif hp hq)

/-- In a faithful chart the number of planar scalar offsets is **exactly**
the number of original cosets of the direction, not just bounded by it. -/
theorem Chart.FaithfulOn.offset_card [DecidableEq k] {L : Chart k V} {X D : Finset V}
    (H : L.FaithfulOn X D) {d : V} (hd : d ∈ D) :
    ((X.image L.point).image (offset (L.slope d))).card = (X.image (span k {d}).mkQ).card := by
  let g := liftQSpanSingleton d (L.intercept d) (L.intercept_self (H.nonvertical d hd))
  have eq : (X.image L.point).image (offset (L.slope d)) = (X.image (span k {d}).mkQ).image g := by
    rw [image_image,image_image]; rfl
  rw [eq]; apply card_image_of_injOn
  intro a ha b hb he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  exact (Submodule.Quotient.eq _).mpr ((H.offsets d hd p hp q hq).mp he)

/-- Vector-space client: offsets may be counted directly in the quotient
by each direction. No scalar extension, dimension bound, genericity
hypothesis, or supply of nonvertical input vectors is needed. -/
theorem projection_bound_quotients [LinearOrder k] [IsStrictOrderedRing k]
    (X D : Finset V) {K C n : ℕ}
    (nz : ∀ d ∈ D, d ≠ 0) (distinct : ∀ d ∈ D, ∀ e ∈ D, d ∈ span k {e} → d = e)
    (hK : 0 < K) (large : 2*K ≤ n) (many : n ≤ K*D.card)
    (cover : ∀ d ∈ D, (X.image (span k {d}).mkQ).card ≤ C*n) :
    X.card ≤ (72*C + 288*K*C^2)*n := by
  obtain ⟨L,H⟩ := exists_chart (k := k) X D nz
  have sd : (D.image L.slope).card = D.card := card_image_of_injOn fun d hd e he eq =>
    distinct d hd e he ((H.slopes d hd e he).mp eq)
  have px : (X.image L.point).card = X.card := card_image_of_injOn H.points
  rw [← px]
  apply projection_bound _ (D.image L.slope) hK large (sd.symm ▸ many)
  intro s hs
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  exact (H.offset_card hd).le.trans (cover d hd)

end E101.Incid
