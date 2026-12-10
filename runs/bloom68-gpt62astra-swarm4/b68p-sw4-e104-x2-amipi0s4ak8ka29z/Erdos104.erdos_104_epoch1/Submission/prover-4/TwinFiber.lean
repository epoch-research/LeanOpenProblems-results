import FormalConjecturesUtil

/-!
# The real planar correspondence of a twinned unit-circle mark

`Marked p q b c z` means that `p,b,c` lie on the chosen unit circle at `z`,
while `q` lies on the unit circle at the opposite center `b+c-z`. There is no
arithmetic hypothesis and the two circles are initially allowed to coincide.

For a fixed row `(p,q)`, `mates p q b` is an explicit set of at most four
possible outputs, provided `b ≠ p,q`. The same formula bounds the inverse
fiber. Excluding `b=q`, `c=q`, and diameters loses at most two **distinct
chosen centers** per row when `p ≠ q` (not necessarily only two triples).

`link_iff_polynomials` gives an exact quantifier-free test on the complement
of the coordinate diagonals, using real polynomials in `(bₓ,bᵧ,cₓ,cᵧ)` of
total degrees at most 6 and 4. `five_centers_identify_row` identifies the
unordered row from a list witnessing five distinct centers of each kind.
These are local statements, not a global little-o bound.
-/

open scoped EuclideanGeometry

namespace Erdos104.TwinFiber

noncomputable section

/-- Chord midpoint reflection, defined even on a diameter. -/
def opp (b c z : ℝ²) : ℝ² := b + c - z

/-- The actual distances at one chosen center and its prescribed opposite. -/
structure Marked (p q b c z : ℝ²) : Prop where
  pin : dist z p = 1
  left : dist z b = 1
  right : dist z c = 1
  twin : dist (opp b c z) q = 1

theorem Marked.swap {p q b c z : ℝ²} (h : Marked p q b c z) : Marked p q c b z :=
  ⟨h.pin, h.right, h.left, by simpa only [opp, add_comm c b] using h.twin⟩

theorem opp_dist_left (b c z : ℝ²) : dist (opp b c z) b = dist z c := by
  rw [dist_eq_norm, dist_eq_norm, show opp b c z - b = -(z-c) by unfold opp; abel, norm_neg]

theorem opp_dist_right (b c z : ℝ²) : dist (opp b c z) c = dist z b := by
  simpa only [opp, add_comm b c] using opp_dist_left c b z

/-- Opposing the center is equivalent to opposing the fourth pin. -/
theorem opp_dist (b c z q : ℝ²) : dist (opp b c z) q = dist z (opp b c q) := by
  rw [dist_eq_norm, dist_eq_norm, show opp b c z - q = -(z - opp b c q) by unfold opp; abel,
    norm_neg]

theorem opp_opp (b c z : ℝ²) : opp b c (opp b c z) = z := by unfold opp; abel

private theorem plane_ext {p q : ℝ²} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> assumption

def dx (a b : ℝ²) : ℝ := b 0 - a 0

def dy (a b : ℝ²) : ℝ := b 1 - a 1

/-- Use the same expressions for coordinates and for honest multivariate polynomials. -/
def normSq {R : Type*} [CommRing R] (x y : R) : R := x^2 + y^2

def cross {R : Type*} [CommRing R] (x y v w : R) : R := x*w-y*v

def dSq (a b : ℝ²) : ℝ := normSq (dx a b) (dy a b)

theorem dSq_eq (a b : ℝ²) : dSq a b = dist b a ^ 2 := by
  simp [dSq, normSq, dx, dy, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem dSq_ne_zero {a b : ℝ²} (h : a ≠ b) : dSq a b ≠ 0 := by
  rw [dSq_eq]; exact pow_ne_zero _ (dist_ne_zero.mpr h.symm)

private theorem unit_of_dSq {a z : ℝ²} (h : dSq a z = 1) : dist z a = 1 := by
  rw [dSq_eq] at h
  nlinarith only [h, (@dist_nonneg ℝ² _ z a)]

private theorem dSq_unit {a z : ℝ²} (h : dist z a = 1) : dSq a z = 1 := by rw [dSq_eq, h, one_pow]

private theorem bisect {a b z : ℝ²} (h : dist z a = dist z b) :
    2 * (dx a b * dx a z + dy a b * dy a z) = dSq a b := by
  have hh := congrArg (· ^ 2) h
  rw [← dSq_eq, ← dSq_eq] at hh
  dsimp [dSq, normSq, dx, dy] at hh ⊢
  linear_combination hh

/- Explicit two-center and four-mate covers -/

/-- `t` is the signed square root of `D*(4-D)`, with `D = |b-a|²`. -/
def chordCenter (a b : ℝ²) (t : ℝ) : ℝ² :=
  !₂[a 0 + (dSq a b * dx a b - t * dy a b) / (2 * dSq a b),
     a 1 + (dSq a b * dy a b + t * dx a b) / (2 * dSq a b)]

def twoCenters (a b : ℝ²) : Finset ℝ² :=
  let t := Real.sqrt (dSq a b * (4 - dSq a b))
  {chordCenter a b t, chordCenter a b (-t)}

theorem twoCenters_card (a b : ℝ²) : (twoCenters a b).card ≤ 2 := Finset.card_le_two

theorem mem_twoCenters {a b z : ℝ²} (hab : a ≠ b) (ha : dist z a = 1)
    (hb : dist z b = 1) : z ∈ twoCenters a b := by
  let t := 2 * cross (dx a b) (dy a b) (dx a z) (dy a z)
  have hden : 2 * dSq a b ≠ 0 := mul_ne_zero (by norm_num) (dSq_ne_zero hab)
  have H := bisect (ha.trans hb.symm)
  have he : z = chordCenter a b t := by
    apply plane_ext
    · change z 0 = a 0 + _ / _
      apply (sub_eq_iff_eq_add'.mp ?_)
      apply (eq_div_iff hden).2
      change dx a z * (2 * dSq a b) = _
      dsimp only [t, cross]
      unfold dSq normSq at H ⊢
      linear_combination dx a b * H
    · change z 1 = a 1 + _ / _
      apply (sub_eq_iff_eq_add'.mp ?_)
      apply (eq_div_iff hden).2
      change dy a z * (2 * dSq a b) = _
      dsimp only [t, cross]
      unfold dSq normSq at H ⊢
      linear_combination dy a b * H
  have ht : t^2 = dSq a b * (4 - dSq a b) := by
    have hunit := dSq_unit ha
    let dot := 2 * (dx a b * dx a z + dy a b * dy a z)
    have hid : t^2 + dot^2 = 4 * dSq a b * dSq a z := by dsimp [t, dot, dSq, normSq, cross]; ring
    change dot = _ at H
    rw [H, hunit, mul_one] at hid
    linarith only [hid, show dSq a b * (4-dSq a b) = 4 * dSq a b - dSq a b ^ 2 by ring]
  have hr := Real.sq_sqrt (ht ▸ sq_nonneg t)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (ht.trans hr.symm) with h | h
  · simp [twoCenters, he, h]
  · simp [twoCenters, he, h]

/-- Two choices at `(p,b)`, independently two at `(q,b)`; the second neighbor
is `z+w-b`. This cover is allowed to have extraneous values for infeasible chords. -/
def mates (p q b : ℝ²) : Finset ℝ² :=
  (twoCenters p b ×ˢ twoCenters q b).image (fun zw => zw.1 + zw.2 - b)

theorem mates_card (p q b : ℝ²) : (mates p q b).card ≤ 4 := by
  calc
    _ ≤ (twoCenters p b ×ˢ twoCenters q b).card := Finset.card_image_le
    _ = (twoCenters p b).card * (twoCenters q b).card := Finset.card_product ..
    _ ≤ 2*2 := Nat.mul_le_mul (twoCenters_card ..) (twoCenters_card ..)

theorem Marked.mem_mates {p q b c z : ℝ²} (h : Marked p q b c z) (hpb : p ≠ b) (hqb : q ≠ b) :
    c ∈ mates p q b := by
  refine Finset.mem_image.mpr ⟨(z, opp b c z), Finset.mem_product.mpr ⟨
    mem_twoCenters hpb h.pin h.left, mem_twoCenters hqb h.twin ((opp_dist_left b c z).trans h.right)⟩, ?_⟩
  change z + opp b c z - b = c
  unfold opp; abel

theorem Marked.mem_mates_reverse {p q b c z : ℝ²} (h : Marked p q b c z) (hpc : p ≠ c)
    (hqc : q ≠ c) : b ∈ mates p q c := h.swap.mem_mates hpc hqc

/-- Noncollisions for the two-sided correspondence (the original mark already
uses three distinct pins). No separation in angle, scale or position is required. -/
def Separated (p q b c : ℝ²) : Prop := p ≠ b ∧ q ≠ b ∧ p ≠ c ∧ q ≠ c ∧ b ≠ c

def Link (p q b c : ℝ²) : Prop := Separated p q b c ∧ ∃ z, Marked p q b c z

theorem bidirectional_cover (p q : ℝ²) :
    (∀ x, (mates p q x).card ≤ 4) ∧
    ∀ b c, Link p q b c → c ∈ mates p q b ∧ b ∈ mates p q c := by
  refine ⟨mates_card p q, ?_⟩
  rintro b c ⟨hs, z, hz⟩
  exact ⟨hz.mem_mates hs.1 hs.2.1, hz.mem_mates_reverse hs.2.2.1 hs.2.2.2.1⟩

/-- The potential failures `q=b`, `q=c`, and a coincident opposite all cost
*the same* set of at most two distinct original centers at the row. -/
theorem exceptional_center {p q b c z : ℝ²} (hpq : p ≠ q) (h : Marked p q b c z)
    (bad : q = b ∨ q = c ∨ opp b c z = z) : z ∈ twoCenters p q := by
  apply mem_twoCenters hpq h.pin
  rcases bad with rfl | rfl | he
  · exact h.left
  · exact h.right
  · simpa only [he] using h.twin

/- Quantifier-free elimination in the original coordinates -/

/-- Cramer numerators for twice the displacement of the circumcenter times `cross`. -/
def numX {R : Type*} [CommRing R] (x y v w : R) := normSq x y * w - normSq v w * y

def numY {R : Type*} [CommRing R] (x y v w : R) := x * normSq v w - v * normSq x y

/-- With `u=(x,y)=b-p` and `v'=(v,w)=c-p`, the radius-one sextic. -/
def radiusExpr {R : Type*} [CommRing R] (x y v w : R) : R :=
  normSq x y * normSq v w * normSq (v-x) (w-y) - 4 * cross x y v w ^ 2

/-- With `(s,t)=q-p`, impose that `b+c-q` is on the *same* circumcircle.
This quartic, unlike just imposing another radius-one sextic at `q`, selects
the opposite branch even when both original and opposite centers are feasible. -/
def pencilExpr {R : Type*} [CommRing R] (x y v w s t : R) : R :=
  cross x y v w * normSq (x+v-s) (y+w-t) -
    (numX x y v w * (x+v-s) + numY x y v w * (y+w-t))

/-- Alternative quartic with no Cramer numerators: `cross(h(b),h(c))`, where
`h(X)=(X-p)(X-q)` in complex Cartesian coordinates. -/
theorem pencilExpr_eq_cross_products {R : Type*} [CommRing R] (x y v w s t : R) :
    pencilExpr x y v w s t = cross (x*(x-s)-y*(y-t)) (x*(y-t)+y*(x-s))
      (v*(v-s)-w*(w-t)) (v*(w-t)+w*(v-s)) := by
  unfold pencilExpr cross normSq numX numY normSq
  ring

private theorem norm_numerators {R : Type*} [CommRing R] (x y v w : R) :
    normSq (numX x y v w) (numY x y v w) =
      normSq x y * normSq v w * normSq (v-x) (w-y) := by
  dsimp [normSq, numX, numY]; ring

private def LocalTest (x y v w s t i j : ℝ) : Prop :=
  normSq i j = 1 ∧ normSq (i-x) (j-y) = 1 ∧ normSq (i-v) (j-w) = 1 ∧
    normSq (i-(x+v-s)) (j-(y+w-t)) = 1

private theorem local_linear {a b i j : ℝ} (h : normSq i j = 1) :
    normSq (i-a) (j-b) = 1 ↔ 2*(a*i+b*j) = normSq a b := by
  unfold normSq at *
  constructor <;> intro he
  · linear_combination h-he
  · linear_combination h-he

private theorem expressions_of_test {x y v w s t i j : ℝ} (h : LocalTest x y v w s t i j) :
    radiusExpr x y v w = 0 ∧ pencilExpr x y v w s t = 0 := by
  obtain ⟨hu, hb, hc, hd⟩ := h
  have lb := (local_linear hu).mp hb
  have lc := (local_linear hu).mp hc
  have ld := (local_linear hu).mp hd
  have hx : 2 * cross x y v w * i = numX x y v w := by
    dsimp only [cross, numX]; linear_combination w*lb - y*lc
  have hy : 2 * cross x y v w * j = numY x y v w := by
    dsimp only [cross, numY]; linear_combination x*lc - v*lb
  constructor
  · unfold radiusExpr
    rw [← norm_numerators, ← hx, ← hy]
    unfold normSq at hu ⊢
    linear_combination 4 * cross x y v w ^ 2 * hu
  · unfold pencilExpr
    rw [← hx, ← hy]
    linear_combination -(cross x y v w)*ld

private theorem test_of_expressions {x y v w s t : ℝ} (hn : cross x y v w ≠ 0)
    (hr : radiusExpr x y v w = 0) (hp : pencilExpr x y v w s t = 0) :
    ∃ i j, LocalTest x y v w s t i j := by
  let D := cross x y v w
  let A := numX x y v w
  let B := numY x y v w
  change D ≠ 0 at hn
  have hrad : normSq A B = 4 * D ^ 2 := (norm_numerators ..).trans (sub_eq_zero.mp hr)
  have h₁ : x*A+y*B = D*normSq x y := by dsimp [A,B,D,numX,numY,cross]; ring
  have h₂ : v*A+w*B = D*normSq v w := by dsimp [A,B,D,numX,numY,cross]; ring
  have h₃ : (x+v-s)*A+(y+w-t)*B = D*normSq (x+v-s) (y+w-t) := by
    change D*normSq (x+v-s) (y+w-t) - (A*(x+v-s)+B*(y+w-t)) = 0 at hp
    linear_combination -hp
  let i := A / (2*D)
  let j := B / (2*D)
  have hu : normSq i j = 1 := by
    dsimp only [normSq, i, j] at hrad ⊢
    field_simp [hn]
    linear_combination hrad
  have key (a b : ℝ) (h : a*A+b*B = D*normSq a b) : normSq (i-a) (j-b) = 1 := by
    apply (local_linear hu).mpr
    dsimp only [i,j]
    field_simp [hn]
    linear_combination h
  exact ⟨i, j, hu, key x y h₁, key v w h₂, key _ _ h₃⟩

private theorem norm_shift (o a z : ℝ²) :
    normSq (dx o z - dx o a) (dy o z - dy o a) = dSq a z := by
  dsimp [normSq, dSq, dx, dy]; ring

private theorem dx_opp (p b c q : ℝ²) : dx p (opp b c q) = dx p b + dx p c - dx p q := by
  change b 0 + c 0 - q 0 - p 0 = _
  unfold dx; ring

private theorem dy_opp (p b c q : ℝ²) : dy p (opp b c q) = dy p b + dy p c - dy p q := by
  change b 1 + c 1 - q 1 - p 1 = _
  unfold dy; ring

private theorem marked_iff_local (p q b c z : ℝ²) :
    Marked p q b c z ↔ LocalTest (dx p b) (dy p b) (dx p c) (dy p c) (dx p q) (dy p q)
      (dx p z) (dy p z) := by
  unfold LocalTest
  rw [← dx_opp, ← dy_opp, norm_shift, norm_shift, norm_shift]
  change _ ↔ dSq p z = 1 ∧ _
  let unit_iff (a : ℝ²) : dSq a z = 1 ↔ dist z a = 1 := ⟨unit_of_dSq, dSq_unit⟩
  simp only [unit_iff, ← opp_dist]
  exact ⟨fun h => ⟨h.pin,h.left,h.right,h.twin⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

/-- Exact double-chord elimination, with no spuriously admitted branch and no
choice of square roots. Pairwise distinctness of the original three points
excludes the zero-area locus from the sextic automatically. -/
theorem exists_marked_iff {p q b c : ℝ²} (hpb : p ≠ b) (hpc : p ≠ c) (hbc : b ≠ c) :
    (∃ z, Marked p q b c z) ↔
    radiusExpr (dx p b) (dy p b) (dx p c) (dy p c) = 0 ∧
    pencilExpr (dx p b) (dy p b) (dx p c) (dy p c) (dx p q) (dy p q) = 0 := by
  constructor
  · rintro ⟨z,hz⟩; exact expressions_of_test ((marked_iff_local ..).mp hz)
  · rintro ⟨hr,hp⟩
    have hn : cross (dx p b) (dy p b) (dx p c) (dy p c) ≠ 0 := by
      intro he
      unfold radiusExpr at hr
      rw [norm_shift, he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hr
      exact mul_ne_zero (mul_ne_zero (dSq_ne_zero hpb) (dSq_ne_zero hpc)) (dSq_ne_zero hbc) hr
    obtain ⟨i,j,hij⟩ := test_of_expressions hn hr hp
    let z : ℝ² := !₂[p 0+i,p 1+j]
    refine ⟨z, (marked_iff_local ..).mpr ?_⟩
    have hx : dx p z = i := by change p 0 + i - p 0 = i; abel
    have hy : dy p z = j := by change p 1 + j - p 1 = j; abel
    rwa [hx, hy]

/- The actual four-variable polynomial family and its certified total degrees -/

open MvPolynomial

/-- Coordinates of the input and output, in this order: `bₓ,bᵧ,cₓ,cᵧ`. -/
abbrev RowPoly := MvPolynomial (Fin 4) ℝ

def coordinates (b c : ℝ²) : Fin 4 → ℝ := ![b 0,b 1,c 0,c 1]

private def shifted (i : Fin 4) (a : ℝ) : RowPoly := X i - C a

def radiusPoly (p : ℝ²) : RowPoly := radiusExpr
  (shifted 0 (p 0)) (shifted 1 (p 1)) (shifted 2 (p 0)) (shifted 3 (p 1))

def pencilPoly (p q : ℝ²) : RowPoly := pencilExpr
  (shifted 0 (p 0)) (shifted 1 (p 1)) (shifted 2 (p 0)) (shifted 3 (p 1))
  (C (dx p q)) (C (dy p q))

theorem eval_radiusPoly (p b c : ℝ²) : eval (coordinates b c) (radiusPoly p) =
    radiusExpr (dx p b) (dy p b) (dx p c) (dy p c) := by
  simp [radiusPoly, radiusExpr, coordinates, shifted, cross, normSq, dx, dy]

theorem eval_pencilPoly (p q b c : ℝ²) : eval (coordinates b c) (pencilPoly p q) =
    pencilExpr (dx p b) (dy p b) (dx p c) (dy p c) (dx p q) (dy p q) := by
  simp [pencilPoly, pencilExpr, coordinates, shifted, cross, normSq, numX, numY, dx, dy]

private theorem td_sub {f g : RowPoly} {k : ℕ} (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ k) :
    (f-g).totalDegree ≤ k := (totalDegree_sub ..).trans (max_le hf hg)

private theorem td_add {f g : RowPoly} {k : ℕ} (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ k) :
    (f+g).totalDegree ≤ k := (totalDegree_add ..).trans (max_le hf hg)

private theorem td_mul {f g : RowPoly} {k l : ℕ} (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ l) :
    (f*g).totalDegree ≤ k+l := (totalDegree_mul ..).trans (Nat.add_le_add hf hg)

private theorem td_sq {f : RowPoly} {k : ℕ} (hf : f.totalDegree ≤ k) :
    (f^2).totalDegree ≤ 2*k := (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hf)

private theorem td_norm {f g : RowPoly} {k : ℕ} (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ k) :
    (normSq f g).totalDegree ≤ 2*k := td_add (td_sq hf) (td_sq hg)

private theorem td_cross {a b c d : RowPoly} {k l : ℕ} (ha : a.totalDegree ≤ k)
    (hb : b.totalDegree ≤ k) (hc : c.totalDegree ≤ l) (hd : d.totalDegree ≤ l) :
    (cross a b c d).totalDegree ≤ k+l := td_sub (td_mul ha hd) (td_mul hb hc)

private theorem td_shift (i : Fin 4) (a : ℝ) : (shifted i a).totalDegree ≤ 1 := by
  simpa only [shifted, totalDegree_X] using (totalDegree_sub_C_le (X i : RowPoly) a)

/-- The radius polynomial has total degree at most six, uniformly in `p`. -/
theorem radiusPoly_totalDegree (p : ℝ²) : (radiusPoly p).totalDegree ≤ 6 := by
  have radius_bound (x y v w : RowPoly) (a : x.totalDegree ≤ 1) (b : y.totalDegree ≤ 1)
      (c : v.totalDegree ≤ 1) (d : w.totalDegree ≤ 1) : (radiusExpr x y v w).totalDegree ≤ 6 := by
    have four : (4 : RowPoly).totalDegree ≤ 0 := by
      rw [← (map_ofNat (C : ℝ →+* RowPoly) 4), totalDegree_C]
    apply td_sub
    · exact td_mul (td_mul (td_norm a b) (td_norm c d)) (td_norm (td_sub c a) (td_sub d b))
    · exact (td_mul four (td_sq (td_cross a b c d))).trans (by decide)
  exact radius_bound _ _ _ _ (td_shift ..) (td_shift ..) (td_shift ..) (td_shift ..)

/-- The extra opposite-branch polynomial has total degree at most four. -/
theorem pencilPoly_totalDegree (p q : ℝ²) : (pencilPoly p q).totalDegree ≤ 4 := by
  have pencil_bound (x y v w s t : RowPoly) (a : x.totalDegree ≤ 1) (b : y.totalDegree ≤ 1)
      (c : v.totalDegree ≤ 1) (d : w.totalDegree ≤ 1) (e : s.totalDegree ≤ 1)
      (f : t.totalDegree ≤ 1) : (pencilExpr x y v w s t).totalDegree ≤ 4 := by
    rw [pencilExpr_eq_cross_products]
    exact td_cross (td_sub (td_mul a (td_sub a e)) (td_mul b (td_sub b f)))
      (td_add (td_mul a (td_sub b f)) (td_mul b (td_sub a e)))
      (td_sub (td_mul c (td_sub c e)) (td_mul d (td_sub d f)))
      (td_add (td_mul c (td_sub d f)) (td_mul d (td_sub c e)))
  exact pencil_bound _ _ _ _ _ _ (td_shift ..) (td_shift ..) (td_shift ..) (td_shift ..)
    (by simp) (by simp)

/-- Quantifier-free description of the same relation that has `bidirectional_cover`.
`Separated` is just the complement of the indicated coordinate diagonals. -/
theorem link_iff_polynomials (p q b c : ℝ²) : Link p q b c ↔ Separated p q b c ∧
    eval (coordinates b c) (radiusPoly p) = 0 ∧ eval (coordinates b c) (pencilPoly p q) = 0 := by
  rw [eval_radiusPoly, eval_pencilPoly]
  exact and_congr_right fun hs => exists_marked_iff hs.1 hs.2.2.1 hs.2.2.2.2

/- Finite counting consequences. These concern *pairs* of rows or tests;
   they do not bound the sum of single-row incidences by little-o(n²). -/

/-- One explicit cover of all exceptional chosen centers for a whole system of rows. -/
theorem exceptional_centers_cover (A : Finset ℝ²) (alt : ℝ² → ℝ²)
    (hne : ∀ p ∈ A, p ≠ alt p) :
    ∃ T : Finset ℝ², T.card ≤ 2*A.card ∧ ∀ p ∈ A, ∀ b c z, Marked p (alt p) b c z →
      (alt p = b ∨ alt p = c ∨ opp b c z = z) → z ∈ T := by
  refine ⟨A.biUnion (fun p => twoCenters p (alt p)), ?_, ?_⟩
  · simpa only [mul_comm A.card 2] using
      Finset.card_biUnion_le_card_mul A _ 2 (fun p _ => twoCenters_card p (alt p))
  · intro p hp b c z h bad
    exact Finset.mem_biUnion.mpr ⟨p,hp,exceptional_center (hne p hp) h bad⟩

/-- At most eight possible row pins pass two prescribed nondegenerate chords
on **distinct chosen centers**, regardless of the alternates. With one `q` per
`p`, this is also a bound on the number of such rows. -/
theorem two_test_rows_cover (b c d e : ℝ²) (hbc : b ≠ c) (hde : d ≠ e) :
    ∃ T : Finset ℝ², T.card ≤ 8 ∧ ∀ p q z w, z ≠ w →
      Marked p q b c z → Marked p q d e w → p ∈ T := by
  let S := twoCenters b c ×ˢ twoCenters d e
  let f : ℝ² × ℝ² → Finset ℝ² := fun v => twoCenters v.1 v.2
  refine ⟨S.biUnion f, ?_, ?_⟩
  · have hS : S.card ≤ 4 := (Finset.card_product ..).le.trans
        (Nat.mul_le_mul (twoCenters_card b c) (twoCenters_card d e))
    exact (Finset.card_biUnion_le_card_mul S _ 2 (fun v _ => twoCenters_card v.1 v.2)).trans
      (Nat.mul_le_mul_right 2 hS)
  · intro p q z w hzw h₁ h₂
    refine Finset.mem_biUnion.mpr ⟨(z,w),Finset.mem_product.mpr ⟨
      mem_twoCenters hbc h₁.left h₁.right, mem_twoCenters hde h₂.left h₂.right⟩, ?_⟩
    exact mem_twoCenters hzw ((dist_comm ..).trans h₁.pin) ((dist_comm ..).trans h₂.pin)

/-- The possible assignments of a pair of common centers to two rows. -/
private def centerAssignments (p q r s : ℝ²) : Finset (ℝ² × ℝ²) :=
  (twoCenters p r ×ˢ twoCenters q s) ∪ (twoCenters p s ×ˢ twoCenters q r)

private def orderedChords (zw : ℝ² × ℝ²) : Finset (ℝ² × ℝ²) :=
  (twoCenters zw.1 zw.2).image (fun b => (b,zw.1+zw.2-b))

private theorem orderedChords_card (zw : ℝ² × ℝ²) : (orderedChords zw).card ≤ 2 :=
  Finset.card_image_le.trans (twoCenters_card ..)

/-- Two rows with disjoint endpoint sets have at most sixteen common ordered
neighbor pairs away from diameters. This is an *ambient* codegree, not
requiring that marks were selected only once per center. -/
theorem two_rows_chords_cover (p q r s : ℝ²) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) : ∃ T : Finset (ℝ² × ℝ²), T.card ≤ 16 ∧ ∀ b c z z', b ≠ c →
    z ≠ opp b c z → Marked p q b c z → Marked r s b c z' → (b,c) ∈ T := by
  let S := centerAssignments p q r s
  refine ⟨S.biUnion orderedChords, ?_, ?_⟩
  · have hprod (a b d e : ℝ²) : (twoCenters a b ×ˢ twoCenters d e).card ≤ 4 := by
      rw [Finset.card_product]; exact Nat.mul_le_mul (twoCenters_card ..) (twoCenters_card ..)
    have hS : S.card ≤ 8 := (Finset.card_union_le ..).trans
      (Nat.add_le_add (hprod p r q s) (hprod p s q r))
    exact (Finset.card_biUnion_le_card_mul S _ 2 (fun v _ => orderedChords_card v)).trans
      (Nat.mul_le_mul_right 2 hS)
  · intro b c z z' hbc hzw h₁ h₂
    let w := opp b c z
    have hwb : dist w b = 1 := (opp_dist_left ..).trans h₁.right
    have hwc : dist w c = 1 := (opp_dist_right ..).trans h₁.left
    have hz' : z' = z ∨ z' = w := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := ℝ²) finrank_euclideanSpace_fin hbc hzw h₁.left hwb h₂.left h₁.right hwc h₂.right
    have has : (z,w) ∈ S := by
      rcases hz' with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨mem_twoCenters hpr h₁.pin h₂.pin, mem_twoCenters hqs h₁.twin h₂.twin⟩)
      · have hs : dist z s = 1 := by simpa only [w, opp_opp] using h₂.twin
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨mem_twoCenters hps h₁.pin hs, mem_twoCenters hqr h₁.twin h₂.pin⟩)
    refine Finset.mem_biUnion.mpr ⟨(z,w),has,Finset.mem_image.mpr ⟨b,?_,?_⟩⟩
    · exact mem_twoCenters hzw ((dist_comm ..).trans h₁.left) ((dist_comm ..).trans hwb)
    · change (b,z+w-b) = (b,c)
      congr 1
      dsimp [w,opp]; abel

/-- Suppose each participating row uses at least `k` tests from a *common*
list `E` of ordered chords, on distinct chosen centers within the row. Count
ordered pairs of distinct tests. This is useful for small test menus, not a
little-o estimate for an unrestricted product `E = B ×ˢ C`. -/
theorem rich_rows_bound (A : Finset ℝ²) (E : Finset (ℝ² × ℝ²)) (k : ℕ)
    (alt : ℝ² → ℝ²) (N : ℝ² → Finset (ℝ² × ℝ²)) (center : ℝ² → ℝ² × ℝ² → ℝ²)
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (hN : ∀ p ∈ A, N p ⊆ E) (hk : ∀ p ∈ A, k ≤ (N p).card)
    (hmark : ∀ p ∈ A, ∀ e ∈ N p, Marked p (alt p) e.1 e.2 (center p e))
    (hinj : ∀ p ∈ A, Set.InjOn (center p) (N p : Set (ℝ² × ℝ²))) :
    A.card * (k*(k-1)) ≤ 8 * (E.card*(E.card-1)) := by
  classical
  let inc (p : ℝ²) (e : (ℝ² × ℝ²) × (ℝ² × ℝ²)) := e.1 ∈ N p ∧ e.2 ∈ N p
  have above (p : ℝ²) (hp : p ∈ A) : E.offDiag.bipartiteAbove inc p = (N p).offDiag := by
    ext e
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, inc]
    exact ⟨fun ⟨⟨_,_,hne⟩,ha,hb⟩ => ⟨ha,hb,hne⟩,
      fun ⟨ha,hb,hne⟩ => ⟨⟨hN p hp ha,hN p hp hb,hne⟩,ha,hb⟩⟩
  have below (t) (ht : t ∈ E.offDiag) : (A.bipartiteBelow inc t).card ≤ 8 := by
    obtain ⟨he,hf,hef⟩ := Finset.mem_offDiag.mp ht
    obtain ⟨T,hT,hcover⟩ := two_test_rows_cover _ _ _ _ (hE t.1 he) (hE t.2 hf)
    apply (Finset.card_le_card ?_).trans hT
    intro p hp
    obtain ⟨ha,h₁,h₂⟩ := (Finset.mem_bipartiteBelow _).mp hp
    exact hcover p (alt p) _ _ (fun h => hef (hinj p ha h₁ h₂ h))
      (hmark p ha t.1 h₁) (hmark p ha t.2 h₂)
  have count (s : Finset (ℝ² × ℝ²)) :
      s.offDiag.card = s.card * (s.card-1) := by rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
  calc
    _ = ∑ _p ∈ A, k*(k-1) := by simp
    _ ≤ ∑ p ∈ A, (E.offDiag.bipartiteAbove inc p).card := Finset.sum_le_sum fun p hp => by
      rw [above p hp, count]; exact Nat.mul_le_mul (hk p hp) (Nat.sub_le_sub_right (hk p hp) 1)
    _ = ∑ e ∈ E.offDiag, (A.bipartiteBelow inc e).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
    _ ≤ ∑ _e ∈ E.offDiag, 8 := Finset.sum_le_sum below
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, count, Nat.mul_comm]; norm_cast

/-- A limitation of using the extra quartic alone. With both neighbor roles
on the horizontal line and `q` the mirror of `p` in that line, the quartic
vanishes identically. The remaining *exact* test is a reciprocal relation
between the two squared distances to `p`. -/
theorem horizontal_mirror_iff (a h x y : ℝ) (hh : h ≠ 0) (hxy : x ≠ y) :
    Link !₂[a,h] !₂[a,-h] !₂[x,0] !₂[y,0] ↔
      ((x-a)^2+h^2)*((y-a)^2+h^2) = 4*h^2 := by
  have first (v : ℝ) : (!₂[a,h] : ℝ²) ≠ !₂[v,0] := fun e => hh (congrArg (· 1) e)
  have other (v : ℝ) : (!₂[a,-h] : ℝ²) ≠ !₂[v,0] := fun e => (neg_ne_zero.mpr hh) (congrArg (· 1) e)
  have sep : Separated !₂[a,h] !₂[a,-h] !₂[x,0] !₂[y,0] :=
    ⟨first _,other _,first _,other _,fun e => hxy (congrArg (· 0) e)⟩
  rw [Link, and_iff_right sep, exists_marked_iff (first x) (first y) sep.2.2.2.2]
  change radiusExpr (x-a) (0-h) (y-a) (0-h) = 0 ∧
    pencilExpr (x-a) (0-h) (y-a) (0-h) (a-a) (-h-h) = 0 ↔ _
  have hp : pencilExpr (x-a) (0-h) (y-a) (0-h) (a-a) (-h-h) = 0 := by
    rw [pencilExpr_eq_cross_products]; unfold cross; ring
  rw [and_iff_left hp]
  have hf : radiusExpr (x-a) (0-h) (y-a) (0-h) =
      (x-y)^2 * (((x-a)^2+h^2)*((y-a)^2+h^2)-4*h^2) := by unfold radiusExpr normSq cross; ring
  rw [hf, mul_eq_zero, or_iff_right (pow_ne_zero 2 (sub_ne_zero.mpr hxy)), sub_eq_zero]

/-- Interchanging the two row labels interchanges the centers. -/
theorem Marked.flip {p q b c z : ℝ²} (h : Marked p q b c z) : Marked q p b c (opp b c z) :=
  ⟨h.twin, (opp_dist_left ..).trans h.right, (opp_dist_right ..).trans h.left,
    by simpa only [opp_opp] using h.pin⟩

private theorem chordCenter_neg {a b : ℝ²} (hab : a ≠ b) (t : ℝ) :
    chordCenter a b (-t) = opp a b (chordCenter a b t) := by
  have hn := dSq_ne_zero hab
  apply plane_ext
  · change a 0 + (dSq a b * dx a b - -t * dy a b)/(2*dSq a b) =
      a 0 + b 0 - (a 0 + (dSq a b * dx a b - t * dy a b)/(2*dSq a b))
    field_simp [hn]; unfold dx; ring
  · change a 1 + (dSq a b * dy a b + -t * dx a b)/(2*dSq a b) =
      a 1 + b 1 - (a 1 + (dSq a b * dy a b + t * dx a b)/(2*dSq a b))
    field_simp [hn]; unfold dy; ring

/-- A second true center at the same distinct endpoints is the same or the
prescribed opposite. The assertion includes the diameter case. -/
theorem same_or_opposite {b c z v : ℝ²} (hbc : b ≠ c) (hb : dist z b = 1)
    (hc : dist z c = 1) (vb : dist v b = 1) (vc : dist v c = 1) :
    v = z ∨ v = opp b c z := by
  have hz := mem_twoCenters hbc hb hc
  have hv := mem_twoCenters hbc vb vc
  simp only [twoCenters, Finset.mem_insert, Finset.mem_singleton, chordCenter_neg hbc] at hz hv
  rcases hz with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [opp_opp, or_true, true_or]

theorem center_on_rival {p q r s b c z v : ℝ²} (hbc : b ≠ c) (h : Marked p q b c z)
    (h' : Marked r s b c v) : dist z r = 1 ∨ dist z s = 1 := by
  rcases same_or_opposite hbc h.left h.right h'.left h'.right with rfl | rfl
  · exact Or.inl h'.pin
  · exact Or.inr (by simpa only [opp_opp] using h'.twin)

/-- No conditions on intersections of the other row labels. If a rival uses
neither occurrence of `p`, *all* shared tests on the first row come from a
specific set of at most four original centers. -/
theorem rival_center_cover {p r s : ℝ²} (hpr : p ≠ r) (hps : p ≠ s) :
    ∃ T : Finset ℝ², T.card ≤ 4 ∧ ∀ q b c z v, b ≠ c → Marked p q b c z →
    Marked r s b c v → z ∈ T := by
  refine ⟨twoCenters p r ∪ twoCenters p s, (Finset.card_union_le ..).trans
    (Nat.add_le_add (twoCenters_card ..) (twoCenters_card ..)), ?_⟩
  intro q b c z v hbc h h'
  rcases center_on_rival hbc h h' with hr | hs
  · exact Finset.mem_union_left _ (mem_twoCenters hpr h.pin hr)
  · exact Finset.mem_union_right _ (mem_twoCenters hps h.pin hs)

/-- Five distinct chosen centers **and** five distinct opposite centers in
the same list identify `{p,q}` exactly among all feasible real twin rows.
There is no requirement that the five positions witnessing the two thresholds
agree. There is deliberately no claim for a list with only one opposite. -/
theorem five_centers_identify_row {ι : Type*} (I : Finset ι) (b c z : ι → ℝ²)
    {p q r s : ℝ²} (hpq : p ≠ q) (hbc : ∀ i ∈ I, b i ≠ c i)
    (hm : ∀ i ∈ I, Marked p q (b i) (c i) (z i))
    (hZ : 4 < (I.image z).card) (hW : 4 < (I.image (fun i => opp (b i) (c i) (z i))).card)
    (hr : ∀ i ∈ I, ∃ v, Marked r s (b i) (c i) v) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  classical
  have key (a d : ℝ²) (u : ι → ℝ²) (hu : 4 < (I.image u).card)
      (h : ∀ i ∈ I, Marked a d (b i) (c i) (u i)) : a = r ∨ a = s := by
    by_contra! bad
    obtain ⟨T,hT,hall⟩ := rival_center_cover bad.1 bad.2
    have sub : I.image u ⊆ T := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v,hv⟩ := hr i hi
      exact hall d _ _ _ v (hbc i hi) (h i hi) hv
    exact (not_lt_of_ge ((Finset.card_le_card sub).trans hT)) hu
  have ha := key p q z hZ hm
  have hd := key q p _ hW (fun i hi => (hm i hi).flip)
  rcases ha with a | a <;> rcases hd with d | d
  · exact (hpq (a.trans d.symm)).elim
  · exact Or.inl ⟨a,d⟩
  · exact Or.inr ⟨a,d⟩
  · exact (hpq (a.trans d.symm)).elim

end
end Erdos104.TwinFiber
