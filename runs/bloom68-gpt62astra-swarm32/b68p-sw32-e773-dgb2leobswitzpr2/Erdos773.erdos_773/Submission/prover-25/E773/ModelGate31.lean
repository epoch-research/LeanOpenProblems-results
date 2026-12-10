import FormalConjecturesUtil

/-!
# Exact horizontal slices of boxed rotation gates

All coordinates of a lattice point are integers. The model square is `[-2N,2N]²`;
rotated coordinates are real and are tested in `(0,N]`. `rotDomain N R` imposes
**every** gate listed in `R`. Thus combining two lists of gates intersects the two
point sets. A union of point sets need not have interval fibers.

`HorizontalConvex.row_Icc` applies to *any* finite horizontally convex set, even on
empty rows. `HorizontalConvex.steps_Icc` gives the interval in the integer parameter
of `x = r + q*n`, not in the sparse set of original `x`'s. No sign or orthogonality
hypothesis on rotation coefficients is needed for these geometric statements.
-/

namespace E773.Model31Gate

noncomputable section

/-- A lattice predicate holds between any two of its points on a horizontal row. -/
def RowConvex (P : ℤ × ℤ → Prop) : Prop :=
  ∀ ⦃a b x y : ℤ⦄, P (a, y) → P (b, y) → a ≤ x → x ≤ b → P (x, y)

/-- The finite-set version, with the endpoint arguments in the order used by GramMinor29. -/
def HorizontalConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ {a b x y : ℤ}, (a, y) ∈ S → (b, y) ∈ S → a ≤ x → x ≤ b → (x, y) ∈ S

variable {P Q : ℤ × ℤ → Prop} {S : Finset (ℤ × ℤ)}

theorem RowConvex.congr (hP : RowConvex P) (h : ∀ z, P z ↔ Q z) : RowConvex Q :=
  fun ⦃_ _ _ _⦄ ha hb hax hxb => (h _).mp (hP ((h _).mpr ha) ((h _).mpr hb) hax hxb)

theorem RowConvex.and (hP : RowConvex P) (hQ : RowConvex Q) : RowConvex (fun z => P z ∧ Q z) :=
  fun ⦃_ _ _ _⦄ ha hb hax hxb => ⟨hP ha.1 hb.1 hax hxb, hQ ha.2 hb.2 hax hxb⟩

theorem rowConvex_const (p : Prop) : RowConvex (fun _ => p) := fun ⦃_ _ _ _⦄ ha _ _ _ => ha

theorem rowConvex_all {ι : Type*} (I : Finset ι) {G : ι → ℤ × ℤ → Prop}
    (h : ∀ i ∈ I, RowConvex (G i)) : RowConvex (fun z => ∀ i ∈ I, G i z) :=
  fun ⦃_ _ _ _⦄ ha hb hax hxb i hi => h i hi (ha i hi) (hb i hi) hax hxb

theorem HorizontalConvex.filter (hS : HorizontalConvex S) {P : ℤ × ℤ → Prop}
    [DecidablePred P] (hP : RowConvex P) : HorizontalConvex (S.filter P) := by
  intro a b x y ha hb hax hxb
  obtain ⟨ha, ga⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, gb⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hS ha hb hax hxb, hP ga gb hax hxb⟩

/-- A horizontal fiber, as a finset of first coordinates. -/
def row (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  S.preimage (fun x => (x, y)) (Prod.mk_left_injective y).injOn

@[simp] theorem mem_row {x y : ℤ} : x ∈ row S y ↔ (x, y) ∈ S := Finset.mem_preimage

/-- A nonempty row has its actual minimum and maximum as endpoints; `Icc 1 0`
represents the empty row. -/
theorem HorizontalConvex.row_eq_Icc (hS : HorizontalConvex S) (y : ℤ) :
    ∃ lo hi : ℤ, row S y = Finset.Icc lo hi := by
  let T := row S y
  change ∃ lo hi : ℤ, T = Finset.Icc lo hi
  by_cases hT : T.Nonempty
  · refine ⟨T.min' hT, T.max' hT, Finset.ext fun x => ?_⟩
    rw [Finset.mem_Icc]
    exact ⟨fun hx => ⟨T.min'_le x hx, T.le_max' x hx⟩, fun hx =>
      mem_row.mpr (hS (mem_row.mp (T.min'_mem hT)) (mem_row.mp (T.max'_mem hT)) hx.1 hx.2)⟩
  · exact ⟨1, 0, (Finset.not_nonempty_iff_eq_empty.mp hT).trans (Finset.Icc_eq_empty (by decide)).symm⟩

/-- Exact membership in an integer `Icc`, on every row, occupied or not. -/
theorem HorizontalConvex.row_Icc (hS : HorizontalConvex S) (y : ℤ) :
    ∃ lo hi : ℤ, ∀ x : ℤ, (x, y) ∈ S ↔ x ∈ Finset.Icc lo hi := by
  obtain ⟨lo, hi, he⟩ := hS.row_eq_Icc y
  exact ⟨lo, hi, fun x => by rw [← he, mem_row]⟩

/-- Euclidean floor/ceiling endpoints in the step parameter for a positive stride. -/
theorem step_mem_Icc_of_pos (lo hi r n : ℤ) {q : ℤ} (hq : 0 < q) :
    r + q * n ∈ Finset.Icc lo hi ↔
      n ∈ Finset.Icc (-((r - lo) / q)) ((hi - r) / q) := by
  rw [Finset.mem_Icc, Finset.mem_Icc, neg_le, Int.le_ediv_iff_mul_le hq,
    Int.le_ediv_iff_mul_le hq, neg_mul, mul_comm n q]
  omega

/-- Exact parameter interval after `x = r + q*n`. Either sign of `q` and any `r`
are allowed. The nonzero hypothesis is necessary: a constant map can have an infinite fiber. -/
theorem HorizontalConvex.steps_Icc (hS : HorizontalConvex S) (y r q : ℤ) (hq : q ≠ 0) :
    ∃ lo hi : ℤ, ∀ n : ℤ, (r + q * n, y) ∈ S ↔ n ∈ Finset.Icc lo hi := by
  obtain ⟨lo, hi, h⟩ := hS.row_Icc y
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · refine ⟨-((hi - r) / -q), (r - lo) / -q, fun n => ?_⟩
    have hn := step_mem_Icc_of_pos lo hi r (-n) (neg_pos.mpr hneg)
    rw [neg_mul_neg] at hn
    rw [h, hn, Finset.mem_Icc, Finset.mem_Icc]
    omega
  · exact ⟨_, _, fun n => (h _).trans (step_mem_Icc_of_pos lo hi r n hpos)⟩

section Affine

/-- A gate can have a different slope, intercept and target interval on each row. The
ring may in particular be `ℝ` (rotations) or `ℤ` (denominator-cleared inequalities).
Open/closed sides cause no rounding problem: preimages under increasing *or decreasing*
functions preserve order-connectedness. -/
theorem rowConvex_affineRows {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : ℤ → K) (J : ℤ → Set K) (hJ : ∀ y, (J y).OrdConnected) :
    RowConvex (fun z => A z.2 * (z.1 : K) + B z.2 ∈ J z.2) := by
  intro a b x y ha hb hax hxb
  let f (n : ℤ) := A y * (n : K) + B y
  have hc : (f ⁻¹' J y).OrdConnected := by
    rcases le_total 0 (A y) with hs | hs
    · exact (hJ y).preimage_mono fun _ _ h =>
        add_le_add_left (mul_le_mul_of_nonneg_left (Int.cast_mono h) hs) _
    · exact (hJ y).preimage_anti fun _ _ h =>
        add_le_add_left (mul_le_mul_of_nonpos_left (Int.cast_mono h) hs) _
  exact hc.out ha hb ⟨hax, hxb⟩

/-- The literal integer band, including arbitrary signs and zero coefficients. -/
theorem rowConvex_intBand (a b H : ℤ) :
    RowConvex (fun z => 0 < a * z.1 + b * z.2 ∧ a * z.1 + b * z.2 ≤ H) := by
  simpa only [Int.cast_id, Set.mem_Ioc] using
    rowConvex_affineRows (fun _ => a) (fun y => b * y) (fun _ => Set.Ioc 0 H)
      (fun _ => Set.ordConnected_Ioc)

/-- A real affine output `a*x + b*y + k`. -/
structure Form where
  a : ℝ
  b : ℝ
  k : ℝ

def Form.eval (L : Form) (x y : ℝ) : ℝ := L.a * x + L.b * y + L.k

/-- Pull the form back under `(x,y) ↦ (U.eval x y, V.eval x y)`. -/
def Form.comp (L U V : Form) : Form :=
  ⟨L.a * U.a + L.b * V.a, L.a * U.b + L.b * V.b, L.a * U.k + L.b * V.k + L.k⟩

@[simp] theorem Form.eval_comp (L U V : Form) (x y : ℝ) :
    (L.comp U V).eval x y = L.eval (U.eval x y) (V.eval x y) := by
  dsimp [Form.eval, Form.comp]
  ring

theorem Form.rowConvex (L : Form) {J : Set ℝ} (hJ : J.OrdConnected) :
    RowConvex (fun z => L.eval z.1 z.2 ∈ J) := by
  simpa only [Form.eval, add_assoc] using rowConvex_affineRows (fun _ => L.a)
    (fun y => L.b * (y : ℝ) + L.k) (fun _ => J) (fun _ => hJ)

end Affine

section Box

/-- The closed model square `[-2N,2N]²` on the integer lattice, definitionally
`Grid1.iSquare (2 * N)`. The cast is taken after the natural multiplication. -/
def box (N : ℕ) : Finset (ℤ × ℤ) :=
  let side := Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ)
  side ×ˢ side

@[simp] theorem mem_box {N : ℕ} {z : ℤ × ℤ} : z ∈ box N ↔
    (-(2 * (N : ℤ)) ≤ z.1 ∧ z.1 ≤ 2 * (N : ℤ)) ∧
    (-(2 * (N : ℤ)) ≤ z.2 ∧ z.2 ≤ 2 * (N : ℤ)) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, Nat.cast_mul, Nat.cast_ofNat]

/-- Only the first-coordinate factor of a product needs to be an interval. -/
theorem product_horizontalConvex (X Y : Finset ℤ) (hX : (X : Set ℤ).OrdConnected) :
    HorizontalConvex (X ×ˢ Y) := by
  intro a b x y ha hb hax hxb
  obtain ⟨ha, hy⟩ := Finset.mem_product.mp ha
  exact Finset.mem_product.mpr ⟨hX.out ha (Finset.mem_product.mp hb).1 ⟨hax, hxb⟩, hy⟩

theorem box_horizontalConvex (N : ℕ) : HorizontalConvex (box N) :=
  product_horizontalConvex _ _ (by rw [Finset.coe_Icc]; infer_instance)

/-- Bounds on the *original* integer coordinates, in the form needed for slicing. -/
def BoxBound (N : ℕ) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ z ∈ S, |z.1| ≤ 2 * (N : ℤ) ∧ |z.2| ≤ 2 * (N : ℤ)

theorem box_bound (N : ℕ) : BoxBound N (box N) := by
  intro z hz
  obtain ⟨hx, hy⟩ := mem_box.mp hz
  exact ⟨abs_le.mpr hx, abs_le.mpr hy⟩

/-- Apply a gate to the finite square (not to a purported infinite support). -/
def boxed (N : ℕ) (P : ℤ × ℤ → Prop) : Finset (ℤ × ℤ) := by
  classical exact (box N).filter P

@[simp] theorem mem_boxed {N : ℕ} {z : ℤ × ℤ} : z ∈ boxed N P ↔ z ∈ box N ∧ P z := by
  classical exact Finset.mem_filter

theorem boxed_bound (N : ℕ) (P : ℤ × ℤ → Prop) : BoxBound N (boxed N P) :=
  fun z hz => box_bound N z (mem_boxed.mp hz).1

theorem boxed_geometry (N : ℕ) (hP : RowConvex P) :
    HorizontalConvex (boxed N P) ∧ BoxBound N (boxed N P) := by
  classical exact ⟨HorizontalConvex.filter (box_horizontalConvex N) hP, boxed_bound N P⟩

/-- Closing lemma for an externally defined carrier; only its pointwise membership
specification and the between-points property of its gate are required. -/
theorem geometry_of_mem_box {N : ℕ} (hP : RowConvex P)
    (hS : ∀ z, z ∈ S ↔ z ∈ box N ∧ P z) : HorizontalConvex S ∧ BoxBound N S := by
  have he : S = boxed N P := Finset.ext fun z => (hS z).trans mem_boxed.symm
  rw [he]
  exact boxed_geometry N hP

end Box

section Polygon

variable {ι : Type*}

/-- Intersection of real affine gates with the integer box. For half-spaces use
`Ioi`, `Ici`, `Iio`, `Iic` as targets; for strips either endpoint may be open. -/
def polygon (N : ℕ) (I : Finset ι) (L : ι → Form) (J : ι → Set ℝ) : Finset (ℤ × ℤ) :=
  boxed N (fun z => ∀ i ∈ I, (L i).eval z.1 z.2 ∈ J i)

@[simp] theorem mem_polygon {N : ℕ} {I : Finset ι} {L : ι → Form} {J : ι → Set ℝ} {z : ℤ × ℤ} :
    z ∈ polygon N I L J ↔ z ∈ box N ∧ ∀ i ∈ I, (L i).eval z.1 z.2 ∈ J i := mem_boxed

theorem polygon_geometry (N : ℕ) (I : Finset ι) (L : ι → Form) (J : ι → Set ℝ)
    (hJ : ∀ i ∈ I, (J i).OrdConnected) :
    HorizontalConvex (polygon N I L J) ∧ BoxBound N (polygon N I L J) :=
  boxed_geometry N (rowConvex_all I (fun i hi => (L i).rowConvex (hJ i hi)))

/-- Direct adapter for external affine gates after *any* real affine change of both
inputs. It suffices to unfold the external membership predicate. No invertibility,
orthogonality, integrality or nondegeneracy of this change is assumed. -/
theorem geometry_of_mem_affine_comp {N : ℕ} (I : Finset ι) (L : ι → Form) (J : ι → Set ℝ)
    (hJ : ∀ i ∈ I, (J i).OrdConnected) (U V : Form)
    (hS : ∀ z : ℤ × ℤ, z ∈ S ↔ z ∈ box N ∧
      ∀ i ∈ I, (L i).eval (U.eval z.1 z.2) (V.eval z.1 z.2) ∈ J i) :
    HorizontalConvex S ∧ BoxBound N S := by
  apply geometry_of_mem_box (rowConvex_all I (fun i hi => ((L i).comp U V).rowConvex (hJ i hi)))
  simpa only [Form.eval_comp] using hS

end Polygon

section Rotations

/-- Rotation convention, with no restriction on the signed real coefficients. -/
def rot (c s x y : ℝ) : ℝ × ℝ := (c * x + s * y, -s * x + c * y)

@[simp] theorem rot_identity (x y : ℝ) : rot 1 0 x y = (x, y) := by simp [rot]

/-- Require **both** rotated coordinates to belong to `(0,N]`. -/
def rotGate (N : ℕ) (c s : ℝ) (z : ℤ × ℤ) : Prop :=
  (rot c s z.1 z.2).1 ∈ Set.Ioc 0 (N : ℝ) ∧ (rot c s z.1 z.2).2 ∈ Set.Ioc 0 (N : ℝ)

@[simp] theorem rotGate_identity (N : ℕ) (z : ℤ × ℤ) :
    rotGate N 1 0 z ↔ (0 < z.1 ∧ z.1 ≤ (N : ℤ)) ∧ (0 < z.2 ∧ z.2 ≤ (N : ℤ)) := by
  simp only [rotGate, rot_identity, Set.mem_Ioc]
  norm_cast

theorem rowConvex_rot_fst (c s : ℝ) {J : Set ℝ} (hJ : J.OrdConnected) :
    RowConvex (fun z => (rot c s z.1 z.2).1 ∈ J) :=
  rowConvex_affineRows (fun _ => c) (fun y => s * (y : ℝ)) (fun _ => J) (fun _ => hJ)

theorem rowConvex_rot_snd (c s : ℝ) {J : Set ℝ} (hJ : J.OrdConnected) :
    RowConvex (fun z => (rot c s z.1 z.2).2 ∈ J) :=
  rowConvex_affineRows (fun _ => -s) (fun y => c * (y : ℝ)) (fun _ => J) (fun _ => hJ)

theorem rowConvex_rotGate (N : ℕ) (c s : ℝ) : RowConvex (rotGate N c s) :=
  (rowConvex_rot_fst c s Set.ordConnected_Ioc).and (rowConvex_rot_snd c s Set.ordConnected_Ioc)

/-- Independent lists of rotations for the first- and second-coordinate tests. -/
def coordDomain (N : ℕ) (F T : Finset (ℝ × ℝ)) : Finset (ℤ × ℤ) :=
  boxed N (fun z => (∀ u ∈ F, (rot u.1 u.2 z.1 z.2).1 ∈ Set.Ioc 0 (N : ℝ)) ∧
    ∀ u ∈ T, (rot u.1 u.2 z.1 z.2).2 ∈ Set.Ioc 0 (N : ℝ))

theorem coordDomain_geometry (N : ℕ) (F T : Finset (ℝ × ℝ)) :
    HorizontalConvex (coordDomain N F T) ∧ BoxBound N (coordDomain N F T) :=
  boxed_geometry N ((rowConvex_all F (fun u _ => rowConvex_rot_fst u.1 u.2 Set.ordConnected_Ioc)).and
    (rowConvex_all T (fun u _ => rowConvex_rot_snd u.1 u.2 Set.ordConnected_Ioc)))

/-- Common model carrier: apply both coordinate tests for every rotation in `R`. -/
abbrev rotDomain (N : ℕ) (R : Finset (ℝ × ℝ)) := coordDomain N R R

@[simp] theorem mem_rotDomain {N : ℕ} {R : Finset (ℝ × ℝ)} {z : ℤ × ℤ} :
    z ∈ rotDomain N R ↔ z ∈ box N ∧ ∀ u ∈ R, rotGate N u.1 u.2 z := by
  rw [rotDomain, coordDomain, mem_boxed]
  constructor
  · rintro ⟨hz, h₁, h₂⟩
    exact ⟨hz, fun u hu => ⟨h₁ u hu, h₂ u hu⟩⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, (fun u hu => (h u hu).1), fun u hu => (h u hu).2⟩

theorem rotDomain_geometry (N : ℕ) (R : Finset (ℝ × ℝ)) :
    HorizontalConvex (rotDomain N R) ∧ BoxBound N (rotDomain N R) := coordDomain_geometry N R R

/-- Exact row interval of the entire simultaneous gate, regardless of the number of rotations. -/
theorem rotDomain_rows (N : ℕ) (R : Finset (ℝ × ℝ)) (y : ℤ) :
    ∃ lo hi : ℤ, ∀ x : ℤ, (x, y) ∈ rotDomain N R ↔ x ∈ Finset.Icc lo hi :=
  HorizontalConvex.row_Icc (rotDomain_geometry N R).1 y

/-- The same gate on a not necessarily primitive or positively oriented row progression. -/
theorem rotDomain_steps (N : ℕ) (R : Finset (ℝ × ℝ)) (y r q : ℤ) (hq : q ≠ 0) :
    ∃ lo hi : ℤ, ∀ n : ℤ, (r + q * n, y) ∈ rotDomain N R ↔ n ∈ Finset.Icc lo hi :=
  HorizontalConvex.steps_Icc (rotDomain_geometry N R).1 y r q hq

/-- Imposing the whole union of two lists of gates is intersection on lattice points. -/
theorem rotDomain_union (N : ℕ) (R T : Finset (ℝ × ℝ)) :
    rotDomain N (R ∪ T) = rotDomain N R ∩ rotDomain N T := by
  ext z
  simp only [Finset.mem_inter, mem_rotDomain, Finset.forall_mem_union]
  tauto

abbrev singleDomain (N : ℕ) (c s : ℝ) := rotDomain N {(c, s)}

abbrev pairDomain (N : ℕ) (c s d t : ℝ) := rotDomain N {(c, s), (d, t)}

@[simp] theorem mem_singleDomain {N : ℕ} {c s : ℝ} {z : ℤ × ℤ} :
    z ∈ singleDomain N c s ↔ z ∈ box N ∧ rotGate N c s z := by
  simp only [singleDomain, mem_rotDomain, Finset.mem_singleton, forall_eq]

@[simp] theorem mem_pairDomain {N : ℕ} {c s d t : ℝ} {z : ℤ × ℤ} :
    z ∈ pairDomain N c s d t ↔ z ∈ box N ∧ rotGate N c s z ∧ rotGate N d t z := by
  simp only [pairDomain, mem_rotDomain, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

/-- Single rotation, including the identity or any signed choice of `c,s`. -/
theorem single_rows (N : ℕ) (c s : ℝ) (y : ℤ) :
    ∃ lo hi : ℤ, ∀ x : ℤ, (x, y) ∈ singleDomain N c s ↔ x ∈ Finset.Icc lo hi :=
  rotDomain_rows N _ y

/-- The simultaneous gate of two rotations, not a separate interval for each factor. -/
theorem pair_rows (N : ℕ) (c s d t : ℝ) (y : ℤ) :
    ∃ lo hi : ℤ, ∀ x : ℤ, (x, y) ∈ pairDomain N c s d t ↔ x ∈ Finset.Icc lo hi :=
  rotDomain_rows N _ y

/-- In contrast, a literal union of alternative domains yields a union of row intervals. -/
theorem biUnion_rows {ι : Type*} (I : Finset ι) (T : ι → Finset (ℤ × ℤ))
    (hT : ∀ i, HorizontalConvex (T i)) (y : ℤ) :
    ∃ lo hi : ι → ℤ, ∀ x : ℤ, (x, y) ∈ I.biUnion T ↔
      x ∈ I.biUnion (fun i => Finset.Icc (lo i) (hi i)) := by
  choose lo hi h using fun i => HorizontalConvex.row_Icc (hT i) y
  exact ⟨lo, hi, fun x => by simp only [Finset.mem_biUnion, h]⟩

end Rotations

end

end E773.Model31Gate
