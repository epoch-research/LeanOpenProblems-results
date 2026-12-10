import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic

/-!
# A generic split unit circle from a cofinite simple-fiber test

`ThreeFiberBound` and `SimpleRootParity` are the only geometric inputs, for an **oriented**
pair `(z,w)` with maximal-height pivot `z`. The first tests arbitrary bidegree-(1,1) forms,
not a preselected graph; the second tests simple roots of polynomials over the original
constant field. There is no requirement to lift a chosen Möbius map or descend its center.

* `unitCircle_flagged` uses those inputs at either pivot; `threeFiberBound_of_fibers`
  constructs the bound from cardinalities on an abstract set of places.
* `goodPivot_of_mutual_mem` instead constructs the bound from equality of the two rational
  function fields and cofinite simple-root parity, using Mathlib's rational-function degree.
* The companion `GenericLensField104` discharges **all** geometric inputs using the
  `PinField104` reduced-fiber package; its `unitCircle_finitelyGenerated_flagged` takes the
  original field and flag hypotheses only.
-/

namespace Erdos104.GenericLens

open Function Filter Polynomial
open scoped Polynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- The split lens discriminant evaluated in the fixed extension. -/
def disc (z w : L) (u v : K) : L :=
  let D := (z - algebraMap K L u) * (w - algebraMap K L v)
  D * (D - 4)

/-- Coefficients of `a*x*y + b*y + c*x + d`. A form, not its projective class. -/
structure Form (K : Type*) where
  a : K
  b : K
  c : K
  d : K

def Form.eval (F : Form K) (x y : K) : K := (F.a*x + F.b)*y + (F.c*x + F.d)

def Form.evalAt (F : Form K) (z w : L) : L :=
  (algebraMap K L F.a*z + algebraMap K L F.b)*w +
    (algebraMap K L F.c*z + algebraMap K L F.d)

def Form.det (F : Form K) : K := F.a * F.d - F.b * F.c

/-- Simple-root parity at good scalars. A simple root already contradicts squareness;
there is no need to formalize valuations of arbitrary rational expressions here. -/
def SimpleRootParity (z : L) (Good : K → Prop) : Prop :=
  ∀ x, Good x → ∀ p : K[X], p.eval x = 0 → p.derivative.eval x ≠ 0 →
    ¬ IsSquare (aeval z p)

/-- Three full good fibers supply more zeros than a nonzero bilinear form can have. -/
def ThreeFiberBound (z w : L) (Good : K → Prop) : Prop :=
  ∀ (F : Form K) (u v : Fin 3 → K), Injective u → (∀ j, Good (u j)) →
    (∀ j, IsSquare (disc z w (u j) (v j))) → (∀ j, F.eval (u j) (v j) = 0) →
    F.evalAt z w = 0

/-- A version of the degree bound in terms of disjoint finite fibers and the zero set
of a nonzero evaluated form. Only distinct zeros need be counted. `zeros` can be junk at
forms that vanish identically; the containment hypothesis is only for nonzero evaluations. -/
theorem threeFiberBound_of_fibers {P : Type*} {z w : L} {Good : K → Prop}
    {hz hw : ℕ} (hpos : 0 < hz) (hmax : hw ≤ hz)
    (fiber : K → Finset P) (zeros : Form K → Finset P)
    (hsize : ∀ x, Good x → hz ≤ (fiber x).card)
    (hdisj : ∀ x y, x ≠ y → Disjoint (fiber x) (fiber y))
    (hcontain : ∀ (F : Form K), F.evalAt z w ≠ 0 → ∀ x y, Good x →
      IsSquare (disc z w x y) → F.eval x y = 0 → fiber x ⊆ zeros F)
    (hdeg : ∀ (F : Form K), F.evalAt z w ≠ 0 → (zeros F).card ≤ hz + hw) :
    ThreeFiberBound z w Good := by
  classical
  intro F u v hu hg hs he
  by_contra hn
  let s : Finset (Fin 3) := Finset.univ
  have hsub : s.biUnion (fun j ↦ fiber (u j)) ⊆ zeros F := by
    intro p hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact hcontain F hn _ _ (hg j) (hs j) (he j) hj
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (fun j _ k _ hjk ↦ hdisj _ _ (hu.ne hjk))] at hc
  have hlow : ∑ j ∈ s, hz ≤ ∑ j ∈ s, (fiber (u j)).card :=
    Finset.sum_le_sum fun j _ ↦ hsize _ (hg j)
  simp [s] at hlow
  change (∑ j, (fiber (u j)).card) ≤ (zeros F).card at hc
  have := hdeg F hn
  omega

/-- Cross-multiplication of two pencils gives a nonsingular bidegree-(1,1) form through
three pins. The two injectivities, separately, are what ensure its determinant is nonzero. -/
theorem interpolate_three (u v : Fin 3 → K) (hu : Injective u) (hv : Injective v) :
    ∃ F : Form K, F.det ≠ 0 ∧ ∀ j, F.eval (u j) (v j) = 0 := by
  let p := (u 2 - u 1) * (v 2 - v 0)
  let q := (u 2 - u 0) * (v 2 - v 1)
  let F : Form K := ⟨p - q, -p*u 0 + q*u 1, -p*v 1 + q*v 0, p*u 0*v 1 - q*u 1*v 0⟩
  have hd : F.det = p*q*(u 1 - u 0)*(v 1 - v 0) := by dsimp [Form.det, F]; ring
  have diff (f : Fin 3 → K) (hf : Injective f) {i j : Fin 3} (h : i ≠ j) :
      f i - f j ≠ 0 := sub_ne_zero.mpr (hf.ne h)
  refine ⟨F, ?_, ?_⟩
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (diff u hu (by decide)) (diff v hv (by decide)))
      (mul_ne_zero (diff u hu (by decide)) (diff v hv (by decide))))
      (diff u hu (by decide))) (diff v hv (by decide))
  · intro j
    have h (x y : K) : F.eval x y = p*(x-u 0)*(y-v 1) - q*(x-u 1)*(y-v 0) := by
      dsimp [Form.eval, F]; ring
    rw [h]
    fin_cases j <;> dsimp [p, q] <;> ring

/-- The two normal forms of a nonsingular Möbius graph. All coefficients remain in `K`,
although the point `(z,w)` is tested in `L`. -/
theorem Form.normalForm (F : Form K) {z w : L} (hd : F.det ≠ 0) (he : F.evalAt z w = 0) :
    (∃ s t : K, s ≠ 0 ∧ w = algebraMap K L s * z + algebraMap K L t) ∨
    (∃ a b r : K, r ≠ 0 ∧ (z - algebraMap K L a)*(w - algebraMap K L b) = algebraMap K L r) := by
  by_cases ha : F.a = 0
  · have hb : F.b ≠ 0 := fun h ↦ hd (by simp [Form.det, ha, h])
    have hc : F.c ≠ 0 := fun h ↦ hd (by simp [Form.det, ha, h])
    refine Or.inl ⟨-F.c/F.b, -F.d/F.b, div_ne_zero (neg_ne_zero.mpr hc) hb, ?_⟩
    simp [Form.evalAt, ha] at he
    simp only [map_div₀, map_neg]
    field_simp [show algebraMap K L F.b ≠ 0 from (_root_.map_ne_zero _).mpr hb]
    linear_combination he
  · refine Or.inr ⟨-F.b/F.a, -F.c/F.a, -F.det/F.a^2,
        div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ ha), ?_⟩
    simp only [Form.det, map_div₀, map_pow, map_neg, map_sub, map_mul]
    field_simp [show algebraMap K L F.a ≠ 0 from (_root_.map_ne_zero _).mpr ha]
    unfold Form.evalAt at he
    linear_combination (algebraMap K L F.a) * he

/-- Pick a triple in any cofinite set of indices; no countability is required. -/
theorem exists_good_three [Infinite ι] {P : ι → Prop} (hp : ∀ᶠ i in cofinite, P i) :
    ∃ f : Fin 3 → ι, Injective f ∧ ∀ j, P (f j) := by
  have hi : {i | P i}.Infinite := frequently_cofinite_iff_infinite.mp hp.frequently
  let inst : Infinite {i // P i} := hi.to_subtype
  let e := Infinite.natEmbedding {i // P i}
  exact ⟨fun j ↦ (e j.val).val, Subtype.val_injective.comp (e.injective.comp Fin.val_injective),
    fun j ↦ (e j.val).property⟩

/-- Rigidity step independent of parity: the three-fiber bound forces the unknown point
onto one nonsingular graph over the original constant field. -/
theorem graph_of_threeFiberBound [Infinite ι] {z w : L} {Good : K → Prop}
    (bound : ThreeFiberBound z w Good) (u v : ι → K) (hu : Injective u) (hv : Injective v)
    (hg : ∀ᶠ i in cofinite, Good (u i)) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    (∃ s t : K, s ≠ 0 ∧ w = algebraMap K L s * z + algebraMap K L t) ∨
    (∃ a b r : K, r ≠ 0 ∧ (z - algebraMap K L a)*(w - algebraMap K L b) = algebraMap K L r) := by
  obtain ⟨f, hf, hgood⟩ := exists_good_three hg
  obtain ⟨F, hd, he⟩ := interpolate_three (u ∘ f) (v ∘ f) (hu.comp hf) (hv.comp hf)
  exact F.normalForm hd (bound F (u ∘ f) (v ∘ f) (hu.comp hf) hgood (fun j ↦ hs (f j)) he)

/-- In a product which becomes a square, a good root of just the first factor is not
simple. This is the only use of a ``valuation'' argument in the algebraic core. -/
theorem SimpleRootParity.factor {z : L} {Good : K → Prop} (par : SimpleRootParity z Good)
    {x : K} (hx : Good x) {p q : K[X]} (hs : IsSquare (aeval z (p*q)))
    (hp : p.eval x = 0) (hq : q.eval x ≠ 0) : p.derivative.eval x = 0 := by
  by_contra hn
  exact par x hx (p*q) (by simp [hp]) (by simp [derivative_mul, hp, hn, hq]) hs

/-- Clear the *square* of a denominator. No nonvanishing requirement on the denominator
is needed for this implication. `E/T` represents the split squared distance. -/
theorem isSquare_cleared {z w : L} {u v : K} {E T : K[X]}
    (he : aeval z E = ((z - algebraMap K L u)*(w - algebraMap K L v))*aeval z T)
    (hs : IsSquare (disc z w u v)) : IsSquare (aeval z (E*(E-C 4*T))) := by
  have h : aeval z (E*(E-C 4*T)) = disc z w u v * (aeval z T)^2 := by
    simp [disc, he, map_ofNat]; ring
  rw [h]
  exact hs.mul (.sq _)

/-- Reverse specialization is a consequence rather than an assumption: if `w=N(z)/T(z)`
and `u` is good and not a pole, squareness forces the scalar pin to satisfy the graph. -/
theorem pin_of_rationalGraph [CharZero K] {z w : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) {T N : K[X]} (hgraph : w * aeval z T = aeval z N)
    {u v : K} (hu : Good u) (hs : IsSquare (disc z w u v)) (ht : T.eval u ≠ 0) :
    N.eval u = v * T.eval u := by
  let E := (X-C u)*(N-C v*T)
  have he : aeval z E = ((z - algebraMap K L u)*(w - algebraMap K L v))*aeval z T := by
    simp only [E, map_mul, map_sub, aeval_X, aeval_C, ← hgraph]; ring
  have h0 : E.eval u = 0 := by simp [E]
  have h1 : (E-C 4*T).eval u ≠ 0 := by simp [h0, ht]
  have hD := par.factor hu (isSquare_cleared he hs) h0 h1
  simpa [E, derivative_mul, derivative_X_sub_C, sub_eq_zero] using hD

/-- Incidence at every good pin for an affine graph. -/
theorem affine_pin [CharZero K] {z w : L} {Good : K → Prop} (par : SimpleRootParity z Good)
    {s t u v : K} (hzw : w = algebraMap K L s*z + algebraMap K L t) (hu : Good u)
    (hs : IsSquare (disc z w u v)) : v = s*u+t := by
  have h := pin_of_rationalGraph par (T := 1) (N := C s*X+C t) (by simpa using hzw) hu hs
    (by simp)
  simpa using h.symm

/-- Incidence at every good nonpole pin for a reciprocal graph. -/
theorem reciprocal_pin [CharZero K] {z w : L} {Good : K → Prop} (par : SimpleRootParity z Good)
    {a b r u v : K} (hzw : (z - algebraMap K L a)*(w - algebraMap K L b) = algebraMap K L r)
    (hu : Good u) (hs : IsSquare (disc z w u v)) (hua : u ≠ a) : (u-a)*(v-b) = r := by
  let T := X-C a
  let N := C b*T+C r
  have hgraph : w * aeval z T = aeval z N := by
    simp [T, N]; linear_combination hzw
  have h := pin_of_rationalGraph par hgraph hu hs (by simpa [T, sub_ne_zero] using hua)
  simp [T, N] at h
  linear_combination -h

/-- The cofinite pin conclusion already holds for the possibly nonunit radius `r`. -/
theorem eventually_reciprocal_pin [CharZero K] {z w : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) (hg : ∀ᶠ x in cofinite, Good x) {a b r : K}
    (hzw : (z - algebraMap K L a)*(w - algebraMap K L b) = algebraMap K L r)
    (u v : ι → K) (hu : Injective u) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    ∀ᶠ i in cofinite, (u i-a)*(v i-b) = r := by
  filter_upwards [hu.tendsto_cofinite.eventually hg,
    hu.tendsto_cofinite.eventually (eventually_cofinite_ne a)] with i hi hia
  exact reciprocal_pin par hzw hi (hs i) hia

/-- Test the *other* branch divisor, `E=4T`. If it does not meet `T=0`, a square forces
tangency rather than a simple crossing. -/
theorem SimpleRootParity.at_four [CharZero K] {z : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) {E T : K[X]} (hs : IsSquare (aeval z (E*(E-C 4*T))))
    {x : K} (hx : Good x) (ht : T.eval x ≠ 0) (he : E.eval x = 4*T.eval x) :
    E.derivative.eval x = 4*T.derivative.eval x := by
  have h1 : (E-C 4*T).eval x = 0 := by simp [he]
  have h2 : E.eval x ≠ 0 := he ▸ mul_ne_zero (by norm_num) ht
  have hs' : IsSquare (aeval z ((E-C 4*T)*E)) := mul_comm E _ ▸ hs
  have h := par.factor hx hs' h1 h2
  simpa [derivative_sub, derivative_C_mul, sub_eq_zero] using h

/-- No nonconstant affine graph survives the `D=4` simple-root test at a translate of a pin. -/
theorem not_affine [IsAlgClosed K] [CharZero K] [Infinite ι] {z w : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) (hg : ∀ᶠ x in cofinite, Good x) (u v : ι → K)
    (hu : Injective u) (hs : ∀ i, IsSquare (disc z w (u i) (v i)))
    {s t : K} (hs0 : s ≠ 0) (hzw : w = algebraMap K L s*z + algebraMap K L t) : False := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (4/s) (n := 2) (by decide)
  have hc4 : s*c^2 = 4 := by rw [hc]; field_simp
  have hcn : c ≠ 0 := by rintro rfl; norm_num at hc4
  have hinj : Injective (fun i ↦ u i + c) := fun _ _ h ↦ hu (add_right_cancel h)
  obtain ⟨i, hi, hx⟩ := ((hu.tendsto_cofinite.eventually hg).and
    (hinj.tendsto_cofinite.eventually hg)).exists
  have hp := affine_pin par hzw hi (hs i)
  let E := C s*(X-C (u i))^2
  have he : aeval z E = ((z - algebraMap K L (u i))*(w - algebraMap K L (v i)))*aeval z (1 : K[X]) := by
    simp [E, hp, hzw]; ring
  have hD := par.at_four (isSquare_cleared he (hs i)) hx (by simp) (by simpa [E] using hc4)
  simp [E, derivative_X_sub_C_sq, hs0, hcn] at hD

/-- The two branch multipliers of a reciprocal graph coalesce only at radius one.
We exhibit one nonzero *simple* multiplier for every other nonzero radius. -/
theorem exists_simple_radius_root [IsAlgClosed K] [CharZero K] {r : K} (hr : r ≠ 0) (h1 : r ≠ 1) :
    ∃ l : K, l ≠ 0 ∧ r*(l-1)^2+4*l = 0 ∧ 2*r*(l-1)+4 ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1-r) (n := 2) (by decide)
  have hsn : s ≠ 0 := by rintro rfl; apply h1; linear_combination hs
  let l := 1 + 2*(s-1)/r
  have hl : r*(l-1) = 2*(s-1) := by dsimp [l]; field_simp; ring
  have hroot : r*(l-1)^2+4*l = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination (r*(l-1)+2*(s-1)+4)*hl + 4*hs
  refine ⟨l, ?_, hroot, ?_⟩
  · intro h; apply hr; simpa [h] using hroot
  · have he : 2*r*(l-1)+4 = 4*s := by linear_combination 2*hl
    rw [he]; exact mul_ne_zero (by norm_num) hsn

/-- The algebraic radius test. The witness pin automatically avoids both the pole and the
bad set after the nonzero affine rescaling `x = a + l*(u-a)`. -/
theorem radius_eq_one [IsAlgClosed K] [CharZero K] [Infinite ι] {z w : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) (hg : ∀ᶠ x in cofinite, Good x) (u v : ι → K)
    (hu : Injective u) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) {a b r : K} (hr : r ≠ 0)
    (hzw : (z - algebraMap K L a)*(w - algebraMap K L b) = algebraMap K L r) : r = 1 := by
  by_contra h1
  obtain ⟨l, hl, hroot, hsimple⟩ := exists_simple_radius_root hr h1
  have hinj : Injective (fun i ↦ a + l*(u i-a)) := fun _ _ h ↦
    hu (sub_left_inj.mp (mul_left_cancel₀ hl (add_left_cancel h)))
  have hmem := eventually_reciprocal_pin par hg hzw u v hu hs
  obtain ⟨i, hp, hua, hx⟩ := (hmem.and ((hu.tendsto_cofinite.eventually
    (eventually_cofinite_ne a)).and (hinj.tendsto_cofinite.eventually hg))).exists
  let x := a+l*(u i-a)
  have hx1 : x-a = l*(u i-a) := by dsimp [x]; ring
  have hx2 : x-u i = (l-1)*(u i-a) := by dsimp [x]; ring
  let T := X-C a
  let E := C (-(v i-b))*(X-C (u i))^2
  have hpl := congrArg (algebraMap K L) hp
  simp only [map_mul, map_sub] at hpl
  have he : aeval z E = ((z - algebraMap K L (u i))*(w - algebraMap K L (v i)))*aeval z T := by
    simp only [E, T, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_neg]
    linear_combination (z - algebraMap K L (u i))*(hpl - hzw)
  have ht : T.eval x ≠ 0 := by simpa [T, hx1] using mul_ne_zero hl (sub_ne_zero.mpr hua)
  have h4 : E.eval x = 4*T.eval x := by
    simp only [E, T, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hx1, hx2]
    linear_combination -(l-1)^2*(u i-a)*hp - (u i-a)*hroot
  have hD := par.at_four (isSquare_cleared he (hs i)) (x := x) hx ht h4
  simp only [E, T, derivative_C_mul, derivative_X_sub_C_sq, derivative_X_sub_C, eval_mul,
    eval_C, eval_sub, eval_X, hx2, eval_one, mul_one] at hD
  apply hsimple
  linear_combination -hD - 2*(l-1)*hp

/-- Parity/classification endpoint for other interpolation proofs: start directly with either
normal form. Neither pin incidence nor a special pin triple is an input here. -/
theorem unitCircle_of_graph [IsAlgClosed K] [CharZero K] [Infinite ι] {z w : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) (hg : ∀ᶠ x in cofinite, Good x) (u v : ι → K)
    (hu : Injective u) (hs : ∀ i, IsSquare (disc z w (u i) (v i)))
    (hgraph : (∃ s t : K, s ≠ 0 ∧ w = algebraMap K L s*z + algebraMap K L t) ∨
      (∃ a b r : K, r ≠ 0 ∧ (z - algebraMap K L a)*(w - algebraMap K L b) = algebraMap K L r)) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      ∀ᶠ i in cofinite, (u i-a)*(v i-b) = 1 := by
  rcases hgraph with ⟨s, t, hn, he⟩ | ⟨a, b, r, hn, he⟩
  · exact (not_affine par hg u v hu hs hn he).elim
  · obtain rfl := radius_eq_one par hg u v hu hs hn he
    exact ⟨a, b, by simpa using he, eventually_reciprocal_pin par hg he u v hu hs⟩

/-- Main oriented theorem. All finite exceptional sets may depend on the chosen extension,
pivot, and good locus, but the center is common to the point and to cofinitely many pins. -/
theorem unitCircle [IsAlgClosed K] [CharZero K] [Infinite ι] {z w : L} {Good : K → Prop}
    (hbad : {x | ¬ Good x}.Finite) (par : SimpleRootParity z Good) (bound : ThreeFiberBound z w Good)
    (u v : ι → K) (hu : Injective u) (hv : Injective v) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      ∀ᶠ i in cofinite, (u i-a)*(v i-b) = 1 := by
  have hg := eventually_cofinite.mpr hbad
  exact unitCircle_of_graph par hg u v hu hs (graph_of_threeFiberBound bound u v hu hv
    (hu.tendsto_cofinite.eventually hg) hs)

/-- All abstract requirements for a choice of pivot. -/
def HasGoodPivot (z w : L) : Prop :=
  ∃ Good : K → Prop, {x | ¬ Good x}.Finite ∧ SimpleRootParity z Good ∧ ThreeFiberBound z w Good

/-- Symmetry of the lens test, so that no order on the pole heights is required downstream. -/
theorem disc_swap (z w : L) (u v : K) : disc w z v u = disc z w u v := by
  unfold disc; rw [mul_comm (w - algebraMap K L v) (z - algebraMap K L u)]

/-- Symmetric entry from an abstract input at either pivot. -/
theorem unitCircle_of_either [IsAlgClosed K] [CharZero K] [Infinite ι] {z w : L}
    (input : HasGoodPivot (K := K) z w ∨ HasGoodPivot (K := K) w z)
    (u v : ι → K) (hu : Injective u) (hv : Injective v) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      ∀ᶠ i in cofinite, (u i-a)*(v i-b) = 1 := by
  rcases input with ⟨_, hb, par, bound⟩ | ⟨_, hb, par, bound⟩
  · exact unitCircle hb par bound u v hu hv hs
  · obtain ⟨b, a, hzw, hp⟩ := unitCircle hb par bound v u hv hu
      (fun i ↦ (disc_swap z w (u i) (v i)).symm ▸ hs i)
    exact ⟨a, b, (mul_comm ..).trans hzw, hp.mono fun _ hi ↦ (mul_comm ..).trans hi⟩

/-- Turn a cofinite result on the subtype of actual flags into a finite exceptional set
of original labels. No condition at all is imposed outside the flags. -/
theorem finite_flag_exceptions {S : Set ι} {P : ι → Prop} (h : ∀ᶠ i : S in cofinite, P i) :
    {i | i ∈ S ∧ ¬ P i}.Finite := by
  refine ((eventually_cofinite.mp h).image Subtype.val).subset ?_
  rintro i ⟨hi, hni⟩
  exact ⟨⟨i, hi⟩, hni, rfl⟩

/-- Direct flagged statement. Both coordinate injections are needed only on `S`. -/
theorem unitCircle_flagged [IsAlgClosed K] [CharZero K] {z w : L}
    (input : HasGoodPivot (K := K) z w ∨ HasGoodPivot (K := K) w z)
    {S : Set ι} (hS : S.Infinite) (u v : ι → K) (hu : S.InjOn u) (hv : S.InjOn v)
    (hs : ∀ i ∈ S, IsSquare (disc z w (u i) (v i))) :
    ∃ a b : K, (z - algebraMap K L a)*(w - algebraMap K L b) = 1 ∧
      {i | i ∈ S ∧ (u i-a)*(v i-b) ≠ 1}.Finite := by
  let inst : Infinite S := hS.to_subtype
  obtain ⟨a, b, hzw, hp⟩ := unitCircle_of_either input (S.domRestrict u) (S.domRestrict v)
    hu.injective hv.injective (fun i ↦ hs i i.property)
  exact ⟨a, b, hzw, finite_flag_exceptions hp⟩

/-! ### Alternative to supplying heights: mutually generating rational functions -/

open IntermediateField

/-- An inverse rational pair has a linear-fractional presentation. Mathlib's one-variable
degree/extension-degree equality applies over the original field `K` via `X ↦ z`. -/
theorem linear_presentation_of_mutual_mem {z w : L} (hz : Transcendental K z)
    (hwz : w ∈ K⟮z⟯) (hzw : z ∈ K⟮w⟯) :
    ∃ p q : K[X], q ≠ 0 ∧ p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 ∧ w * aeval z q = aeval z p := by
  let e := RatFunc.algEquivOfTranscendental z hz
  let φ : RatFunc K →ₐ[K] L := K⟮z⟯.val.comp e.toAlgHom
  let f : RatFunc K := e.symm ⟨w,hwz⟩
  have hf : φ f = w := congrArg Subtype.val (e.apply_symm_apply ⟨w,hwz⟩)
  have hx : φ RatFunc.X = z := RatFunc.algEquivOfTranscendental_X z hz
  have hfield : K⟮f⟯ = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X, adjoin_simple_le_iff, ← map_mem_map _ φ, adjoin_map,
      Set.image_singleton, hx, hf]
    exact hzw
  have hmax := f.finrank_eq_max_natDegree.symm
  rw [hfield, IntermediateField.finrank_top] at hmax
  have hpq := max_le_iff.mp hmax.le
  have hq : aeval z f.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
  have he : w = aeval z f.num / aeval z f.denom :=
    hf.symm.trans (RatFunc.algEquivOfTranscendental_apply z hz f)
  exact ⟨f.num, f.denom, f.denom_ne_zero, hpq.1, hpq.2, (eq_div_iff hq).mp he⟩

/-- The polynomial version of the three-fiber bound: clear the degree-one denominator.
The resulting polynomial has degree at most two, so three distinct roots make it zero. -/
theorem threeFiberBound_of_linear_presentation [CharZero K] {z w : L} {Good : K → Prop}
    (par : SimpleRootParity z Good) {p q : K[X]} (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (hqz : aeval z q ≠ 0) (hgraph : w * aeval z q = aeval z p) :
    ThreeFiberBound z w (fun x ↦ Good x ∧ q.eval x ≠ 0) := by
  intro F u v hu hg hs he
  let g := (C F.a*X+C F.b)*p + (C F.c*X+C F.d)*q
  have hdeg : g.natDegree ≤ 2 := by
    dsimp [g]
    compute_degree; omega
  have hg0 : g = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu _ (by simpa using Nat.lt_succ_of_le hdeg)
    intro i
    have ht := pin_of_rationalGraph par hgraph (hg i).1 (hs i) (hg i).2
    simp only [g, eval_add, eval_mul, eval_X, eval_C, ht]
    have hF := he i
    unfold Form.eval at hF
    linear_combination q.eval (u i)*hF
  have hh := congrArg (aeval z) hg0
  simp only [g, map_add, map_mul, aeval_X, aeval_C, map_zero, ← hgraph] at hh
  apply mul_right_cancel₀ hqz
  unfold Form.evalAt
  linear_combination hh

/-- Direct bridge from rational mutual containment and a cofinite simple-root obstruction
to the input of the main theorem; no function-field height machinery is necessary. -/
theorem goodPivot_of_mutual_mem {z w : L} [CharZero K] (hz : Transcendental K z)
    (hwz : w ∈ K⟮z⟯) (hzw : z ∈ K⟮w⟯)
    (hsimple : ∀ᶠ x : K in cofinite, ∀ p : K[X], p.eval x = 0 → p.derivative.eval x ≠ 0 →
      ¬ IsSquare (aeval z p)) : HasGoodPivot (K := K) z w := by
  obtain ⟨p, q, hq0, hp, hq, he⟩ := linear_presentation_of_mutual_mem hz hwz hzw
  let Good := fun x : K ↦ ∀ p : K[X], p.eval x = 0 → p.derivative.eval x ≠ 0 → ¬ IsSquare (aeval z p)
  have hf : ∀ᶠ x in cofinite, q.eval x ≠ 0 := eventually_cofinite.mpr (by
    simpa only [not_not, IsRoot] using finite_setOfPred_isRoot hq0)
  have hqz := (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr hq0
  refine ⟨fun x ↦ Good x ∧ q.eval x ≠ 0, eventually_cofinite.mp (hsimple.and hf), fun _ h ↦ h.1, ?_⟩
  exact threeFiberBound_of_linear_presentation (Good := Good) (fun _ h ↦ h) hp hq hqz he

/-- One transcendental pivot suffices. Under cofinite parity, an algebraic `w` would be a
single constant and would force cofinitely many injectively indexed `v`'s to equal it. -/
theorem transcendental_other_coordinate [IsAlgClosed K] [CharZero K] [Infinite ι] {z w : L}
    {Good : K → Prop} (par : SimpleRootParity z Good) (hg : ∀ᶠ x in cofinite, Good x)
    (u v : ι → K) (hu : Injective u) (hv : Injective v) (hs : ∀ i, IsSquare (disc z w (u i) (v i))) :
    Transcendental K w := by
  intro hw
  have : Algebra.IsAlgebraic K K⟮w⟯ := isAlgebraic_adjoin_simple hw.isIntegral
  have hb := eq_bot_of_isAlgClosed_of_isAlgebraic K⟮w⟯
  have hw' := mem_adjoin_simple_self K w
  rw [hb] at hw'
  obtain ⟨t, ht⟩ := hw'
  have hzw : w = algebraMap K L 0 * z + algebraMap K L t := by simpa using ht.symm
  obtain ⟨i, hi, hn⟩ := ((hu.tendsto_cofinite.eventually hg).and
    (hv.tendsto_cofinite.eventually (eventually_cofinite_ne t))).exists
  exact hn (by simpa using affine_pin par hzw hi (hs i))

/-- Two split unit circles with a common point of transcendental first coordinate have
the same center: eliminating the second coordinate gives a polynomial of degree ≤ 2. -/
theorem center_eq_of_transcendental {z w : L} (hz : Transcendental K z) {a b c d : K}
    (h₁ : (z - algebraMap K L a)*(w - algebraMap K L b) = 1)
    (h₂ : (z - algebraMap K L c)*(w - algebraMap K L d) = 1) : a = c ∧ b = d := by
  let p := C (d-b)*(X-C a)*(X-C c)+C (c-a)
  have he : aeval z p = 0 := by
    simp [p]
    linear_combination (z-algebraMap K L c)*h₁ - (z-algebraMap K L a)*h₂
  have hp : p = 0 := (map_eq_zero_iff _ (transcendental_iff_injective.mp hz)).mp he
  have hca : c = a := by simpa [p, sub_eq_zero] using congrArg (Polynomial.eval a) hp
  subst c
  have hn : z - algebraMap K L a ≠ 0 := by intro h; simp [h] at h₁
  exact ⟨rfl, (algebraMap K L).injective (sub_right_inj.mp (mul_left_cancel₀ hn (h₁.trans h₂.symm)))⟩

/-- Sharpness: lying on the same split unit circle explicitly gives a square, in the
very same extension. This direction needs no parity input or transcendence hypothesis. -/
theorem isSquare_of_common_unitCircle {z w : L} {a b u v : K}
    (hzw : (z - algebraMap K L a)*(w - algebraMap K L b) = 1) (hp : (u-a)*(v-b) = 1) :
    IsSquare (disc z w u v) := by
  let A := z - algebraMap K L a
  let B := w - algebraMap K L b
  let U := algebraMap K L u - algebraMap K L a
  let V := algebraMap K L v - algebraMap K L b
  have hpL : U*V = 1 := by simpa only [U, V, map_sub, map_one, map_mul] using congrArg (algebraMap K L) hp
  have he : (z-algebraMap K L u)*(w-algebraMap K L v) = 2 - A*V - B*U := by
    dsimp [A, B, U, V] at *; linear_combination hzw + hpL
  have hmul : (A*V)*(B*U) = 1 := calc
    _ = (A*B)*(U*V) := by ring
    _ = 1 := by rw [show A*B = 1 from hzw, hpL, one_mul]
  refine ⟨A*V-B*U, ?_⟩
  unfold disc; rw [he]; linear_combination 4*hmul

end Erdos104.GenericLens
