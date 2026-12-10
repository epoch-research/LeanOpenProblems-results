import Submission.OrderAPI

/-!
# From ordered Fano quadrangles to tests in a partial Latin table

Incidence is `X.Adj point line`.  The two sorts may use the same underlying
vertex, but within each sort all seven labels of a quadrangle are distinct.
- Image of a quadrangle: its frame `(l,E,F,G)` and the ordered test `(AB,CD,AC)`.
- Reconstruction uses unique meets and joins. It never asks which witness
  of a passing test was used.
-/

namespace Cap713.OrderFrame

open Finset Function
open scoped Classical
noncomputable section

variable {n w : ℕ}

/-- Two distinct points are incident to at most one common line. -/
def Linear (G : SimpleGraph (Fin n)) : Prop :=
  ∀ {a b l m : Fin n}, G.Adj a l → G.Adj a m → G.Adj b l → G.Adj b m → a ≠ b → l = m

/-- Ordered, sortwise injective Fano labels. The point order is `A,B,C,D,E,F,G`;
    the line order is `AB,CD,AC,BD,AD,BC,l`. -/
structure FanoOK (G : SimpleGraph (Fin n)) (p L : Fin 7 → Fin n) : Prop where
  point_inj : Injective p
  line_inj : Injective L
  r0 : G.Adj (p 0) (L 0) ∧ G.Adj (p 1) (L 0) ∧ G.Adj (p 4) (L 0)
  r1 : G.Adj (p 2) (L 1) ∧ G.Adj (p 3) (L 1) ∧ G.Adj (p 4) (L 1)
  c0 : G.Adj (p 0) (L 2) ∧ G.Adj (p 2) (L 2) ∧ G.Adj (p 5) (L 2)
  c1 : G.Adj (p 1) (L 3) ∧ G.Adj (p 3) (L 3) ∧ G.Adj (p 5) (L 3)
  s0 : G.Adj (p 0) (L 4) ∧ G.Adj (p 3) (L 4) ∧ G.Adj (p 6) (L 4)
  s1 : G.Adj (p 1) (L 5) ∧ G.Adj (p 2) (L 5) ∧ G.Adj (p 6) (L 5)
  diag : G.Adj (p 4) (L 6) ∧ G.Adj (p 5) (L 6) ∧ G.Adj (p 6) (L 6)

/-- No choices of incidence witnesses or permutations are counted: one member
    is one ordered pair of accepted labellings. Kept irreducible so checking
    membership for a concrete graph does not try to unfold the huge `univ`;
    use `mem_fanoQuadrangles` to prove membership. -/
@[irreducible] def fanoQuadrangles (G : SimpleGraph (Fin n)) : Finset ((Fin 7 → Fin n) × (Fin 7 → Fin n)) :=
  univ.filter fun q => FanoOK G q.1 q.2

@[simp] theorem mem_fanoQuadrangles {G : SimpleGraph (Fin n)} {q : (Fin 7 → Fin n) × (Fin 7 → Fin n)} :
    q ∈ fanoQuadrangles G ↔ FanoOK G q.1 q.2 := by simp [fanoQuadrangles]

variable {G : SimpleGraph (Fin n)}

/-- The dual form of linearity: two different lines have at most one meet. -/
theorem Linear.meet (hlin : Linear G) {a b r c : Fin n}
    (har : G.Adj a r) (hac : G.Adj a c) (hbr : G.Adj b r) (hbc : G.Adj b c)
    (hrc : r ≠ c) : a = b :=
  hlin har.symm hbr.symm hac.symm hbc.symm hrc

/-- A frame consists of a line with three ordered, distinct points on it. -/
@[ext] structure Frame (G : SimpleGraph (Fin n)) where
  l : Fin n
  u : Fin n
  v : Fin n
  z : Fin n
  ul : G.Adj u l
  vl : G.Adj v l
  zl : G.Adj z l
  uv : u ≠ v
  uz : u ≠ z
  vz : v ≠ z

noncomputable instance (G : SimpleGraph (Fin n)) : Fintype (Frame G) :=
  Fintype.ofInjective (fun f : Frame G => (f.l, f.u, f.v, f.z)) (by
    intro f g h
    simp only [Prod.mk.injEq] at h
    exact Frame.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Embed the pencil at `u` in the common padded alphabet.  The slot for `l`
    is harmless: no point off `l` can use it in a triple. -/
def pencilCode (G : SimpleGraph (Fin n)) (d : ∀ v, G.degree v ≤ w) (u : Fin n) :
    G.neighborSet u ↪ Fin w :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [SimpleGraph.card_neighborSet_eq_degree]; exact d u))

/-- Code of a line at a specified center of a pencil. -/
def label (d : ∀ v, G.degree v ≤ w) {u r : Fin n} (hur : G.Adj u r) : Fin w :=
  pencilCode G d u ⟨r, hur⟩

/-- Equal pencil labels give equal actual lines when the centers agree. -/
theorem eq_of_label_eq (d : ∀ v, G.degree v ≤ w) {u u' r r' : Fin n}
    {hur : G.Adj u r} {hur' : G.Adj u' r'} (hu : u = u')
    (h : label d hur = label d hur') : r = r' := by
  subst u'
  exact congrArg Subtype.val ((pencilCode G d u).injective h)

/-- A line at `u` of padded index `i` passes through `p`. -/
def Through (d : ∀ v, G.degree v ≤ w) (u p : Fin n) (i : Fin w) : Prop :=
  ∃ (r : Fin n) (hur : G.Adj u r), label d hur = i ∧ G.Adj p r

private theorem unique_pencil_label (hlin : Linear G) {d : ∀ v, G.degree v ≤ w}
    {u l p : Fin n} {i j : Fin w} (hul : G.Adj u l) (hp : ¬ G.Adj p l)
    (hi : Through d u p i) (hj : Through d u p j) : i = j := by
  obtain ⟨r, hur, rfl, hpr⟩ := hi
  obtain ⟨c, huc, rfl, hpc⟩ := hj
  have hpu : p ≠ u := fun e => hp (e ▸ hul)
  have e := hlin hpr hpc hur huc hpu
  subst c
  rfl

/-- A pair of specified pencil lines at different centers has at most one
    corner off the frame line. The lines cannot coincide: their two centers
    already share the frame line. -/
private theorem point_of_two_labels (hlin : Linear G) {d : ∀ v, G.degree v ≤ w}
    {u v l p q : Fin n} {i j : Fin w} (hul : G.Adj u l) (hvl : G.Adj v l)
    (huv : u ≠ v) (hp : ¬ G.Adj p l)
    (hui : Through d u p i) (hvj : Through d v p j)
    (hqi : Through d u q i) (hqj : Through d v q j) : p = q := by
  obtain ⟨r, hur, hri, hpr⟩ := hui
  obtain ⟨c, hvc, hcj, hpc⟩ := hvj
  obtain ⟨r', hur', hri', hqr⟩ := hqi
  obtain ⟨c', hvc', hcj', hqc⟩ := hqj
  have er := eq_of_label_eq d rfl (hri.trans hri'.symm)
  have ec := eq_of_label_eq d rfl (hcj.trans hcj'.symm)
  subst r' c'
  apply hlin.meet hpr hpc hqr hqc
  rintro rfl
  exact hp (hlin hur hul hvc hvl huv ▸ hpr)

namespace Frame

variable (f : Frame G)

/-- The geometric ternary relation. An unused padding slot (or the frame line
    in any pencil) is never filled. No Latin completion is performed. -/
def Entry (d : ∀ v, G.degree v ≤ w) (i x s : Fin w) : Prop :=
  ∃ p, ¬ G.Adj p f.l ∧ Through d f.u p i ∧ Through d f.v p x ∧ Through d f.z p s

private theorem entry_symbol (hlin : Linear G) {d : ∀ v, G.degree v ≤ w} {i x s t : Fin w}
    (hs : f.Entry d i x s) (ht : f.Entry d i x t) : s = t := by
  obtain ⟨p, hp, hr, hc, hs⟩ := hs
  obtain ⟨q, _, hr', hc', ht⟩ := ht
  have e := point_of_two_labels hlin f.ul f.vl f.uv hp hr hc hr' hc'
  subst q
  exact unique_pencil_label hlin f.zl hp hs ht

private theorem entry_column (hlin : Linear G) {d : ∀ v, G.degree v ≤ w} {i x y s : Fin w}
    (hx : f.Entry d i x s) (hy : f.Entry d i y s) : x = y := by
  obtain ⟨p, hp, hr, hc, hs⟩ := hx
  obtain ⟨q, _, hr', hc', hs'⟩ := hy
  have e := point_of_two_labels hlin f.ul f.zl f.uz hp hr hs hr' hs'
  subst q
  exact unique_pencil_label hlin f.vl hp hc hc'

private theorem entry_row (hlin : Linear G) {d : ∀ v, G.degree v ≤ w} {i j x s : Fin w}
    (hi : f.Entry d i x s) (hj : f.Entry d j x s) : i = j := by
  obtain ⟨p, hp, hr, hc, hs⟩ := hi
  obtain ⟨q, _, hr', hc', hs'⟩ := hj
  have e := point_of_two_labels hlin f.vl f.zl f.vz hp hc hs hc' hs'
  subst q
  exact unique_pencil_label hlin f.ul hp hr hr'

private def cell (d : ∀ v, G.degree v ≤ w) (i x : Fin w) : Option (Fin w) :=
  if h : ∃ s, f.Entry d i x s then some h.choose else none

private theorem cell_iff (hlin : Linear G) {d : ∀ v, G.degree v ≤ w} {i x s : Fin w} :
    f.cell d i x = some s ↔ f.Entry d i x s := by
  by_cases h : ∃ t, f.Entry d i x t
  · rw [cell, dif_pos h, Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hs => f.entry_symbol hlin h.choose_spec hs⟩
  · simp [cell, h, show ¬ f.Entry d i x s from fun hs => h ⟨s, hs⟩]

/-- The padded partial Latin table of one frame. -/
def table (hlin : Linear G) (d : ∀ v, G.degree v ≤ w) : Table w where
  cell := f.cell d
  row_inj hx hy := f.entry_column hlin ((f.cell_iff hlin).mp hx) ((f.cell_iff hlin).mp hy)
  col_inj hi hj := f.entry_row hlin ((f.cell_iff hlin).mp hi) ((f.cell_iff hlin).mp hj)

theorem table_cell_iff (hlin : Linear G) {d : ∀ v, G.degree v ≤ w} {i x s : Fin w} :
    (f.table hlin d).cell i x = some s ↔ f.Entry d i x s := f.cell_iff hlin

theorem cell_of_corner (hlin : Linear G) (d : ∀ v, G.degree v ≤ w) {p r c s : Fin n}
    (hp : ¬ G.Adj p f.l) (hur : G.Adj f.u r) (hvc : G.Adj f.v c) (hzs : G.Adj f.z s)
    (hpr : G.Adj p r) (hpc : G.Adj p c) (hps : G.Adj p s) :
    (f.table hlin d).cell (label d hur) (label d hvc) = some (label d hzs) :=
  (f.table_cell_iff hlin).mpr
    ⟨p, hp, ⟨r, hur, rfl, hpr⟩, ⟨c, hvc, rfl, hpc⟩, ⟨s, hzs, rfl, hps⟩⟩

end Frame

namespace FanoOK

variable {p L : Fin 7 → Fin n} (h : FanoOK G p L)

/-- Read the frame directly from the ordered labels. -/
def frame : Frame G where
  l := L 6
  u := p 4
  v := p 5
  z := p 6
  ul := h.diag.1
  vl := h.diag.2.1
  zl := h.diag.2.2
  uv := h.point_inj.ne (by decide)
  uz := h.point_inj.ne (by decide)
  vz := h.point_inj.ne (by decide)

/-- The only coordinates of the test that are recorded are the two rows and
    the first column, in that order. -/
def testKey (d : ∀ v, G.degree v ≤ w) : Fin w × Fin w × Fin w :=
  (label d h.r0.2.2, label d h.r1.2.2, label d h.c0.2.2)

include h in
/-- A corner sharing a non-diagonal line with `E` cannot be on the diagonal:
    otherwise that side and the diagonal would be two joins of the pair. -/
private theorem off (hlin : Linear G) {a r : Fin 7} (ha : a ≠ 4) (hr : r ≠ 6)
    (har : G.Adj (p a) (L r)) (hur : G.Adj (p 4) (L r)) : ¬ G.Adj (p a) (L 6) :=
  fun hal => h.line_inj.ne hr (hlin har hal hur h.diag.1 (h.point_inj.ne ha))

/-- The four corners really are entries of the table of the extracted frame,
    with `AD` at `A,D` and `BC` at `B,C`. -/
theorem test_passes (hlin : Linear G) (d : ∀ v, G.degree v ≤ w) :
    (h.frame.table hlin d).Pass (h.testKey d).1 (h.testKey d).2.1 (h.testKey d).2.2 := by
  refine ⟨label d h.c1.2.2, label d h.s0.2.2, label d h.s1.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun e => h.line_inj.ne (by decide : (3 : Fin 7) ≠ 2) (eq_of_label_eq d rfl e)
  · exact fun e => h.line_inj.ne (by decide : (0 : Fin 7) ≠ 1) (eq_of_label_eq d rfl e)
  · exact h.frame.cell_of_corner hlin d (h.off hlin (by decide) (by decide) h.r0.1 h.r0.2.2)
      h.r0.2.2 h.c0.2.2 h.s0.2.2 h.r0.1 h.c0.1 h.s0.1
  · exact h.frame.cell_of_corner hlin d (h.off hlin (by decide) (by decide) h.r1.2.1 h.r1.2.2)
      h.r1.2.2 h.c1.2.2 h.s0.2.2 h.r1.2.1 h.c1.2.1 h.s0.2.1
  · exact h.frame.cell_of_corner hlin d (h.off hlin (by decide) (by decide) h.r0.2.1 h.r0.2.2)
      h.r0.2.2 h.c1.2.2 h.s1.2.2 h.r0.2.1 h.c1.1 h.s1.1
  · exact h.frame.cell_of_corner hlin d (h.off hlin (by decide) (by decide) h.r1.1 h.r1.2.2)
      h.r1.2.2 h.c0.2.2 h.s1.2.2 h.r1.1 h.c0.2.1 h.s1.2.1

/-- If the corresponding two lines agree and are distinct, their corner agrees. -/
private theorem same_meet (hlin : Linear G) {a b r c r' c' : Fin n}
    (hr : r = r') (hc : c = c') (hne : r ≠ c)
    (har : G.Adj a r) (hac : G.Adj a c) (hbr : G.Adj b r') (hbc : G.Adj b c') : a = b := by
  subst r' c'
  exact hlin.meet har hac hbr hbc hne

/-- If the corresponding two points agree and are distinct, their join agrees. -/
private theorem same_join (hlin : Linear G) {a b a' b' r c : Fin n}
    (ha : a = a') (hb : b = b') (hne : a ≠ b)
    (har : G.Adj a r) (hbr : G.Adj b r) (hac : G.Adj a' c) (hbc : G.Adj b' c) : r = c := by
  subst a' b'
  exact hlin har hac hbr hbc hne

/-- `frame` and `testKey` jointly determine the complete ordered labelling.
    Meet the first column with both rows to find `A,C`; join those to the
    symbol center to find `AD,BC`. The opposite row meets give `D,B`, which
    determine `BD`. In particular no choice of a fourth input or an
    intercalate witness has to be included in the key. -/
theorem determined {p' L' : Fin 7 → Fin n} (h' : FanoOK G p' L')
    (hlin : Linear G) (d : ∀ v, G.degree v ≤ w)
    (hf : h.frame = h'.frame) (hk : h.testKey d = h'.testKey d) : p = p' ∧ L = L' := by
  have hl : L 6 = L' 6 := congrArg Frame.l hf
  have hu : p 4 = p' 4 := congrArg Frame.u hf
  have hv : p 5 = p' 5 := congrArg Frame.v hf
  have hz : p 6 = p' 6 := congrArg Frame.z hf
  obtain ⟨hi, hj, hx⟩ := (by simpa only [testKey, Prod.mk.injEq] using hk :
    label d h.r0.2.2 = label d h'.r0.2.2 ∧ label d h.r1.2.2 = label d h'.r1.2.2 ∧
    label d h.c0.2.2 = label d h'.c0.2.2)
  have r0e := eq_of_label_eq d hu hi
  have r1e := eq_of_label_eq d hu hj
  have c0e := eq_of_label_eq d hv hx
  have hA := same_meet hlin r0e c0e (h.line_inj.ne (by decide)) h.r0.1 h.c0.1 h'.r0.1 h'.c0.1
  have hC := same_meet hlin r1e c0e (h.line_inj.ne (by decide)) h.r1.1 h.c0.2.1 h'.r1.1 h'.c0.2.1
  have s0e := same_join hlin hA hz (h.point_inj.ne (by decide)) h.s0.1 h.s0.2.2 h'.s0.1 h'.s0.2.2
  have s1e := same_join hlin hC hz (h.point_inj.ne (by decide)) h.s1.2.1 h.s1.2.2 h'.s1.2.1 h'.s1.2.2
  have hB := same_meet hlin r0e s1e (h.line_inj.ne (by decide)) h.r0.2.1 h.s1.1 h'.r0.2.1 h'.s1.1
  have hD := same_meet hlin r1e s0e (h.line_inj.ne (by decide)) h.r1.2.1 h.s0.2.1 h'.r1.2.1 h'.s0.2.1
  have c1e := same_join hlin hB hD (h.point_inj.ne (by decide)) h.c1.1 h.c1.2.1 h'.c1.1 h'.c1.2.1
  constructor <;> funext i <;> fin_cases i <;> assumption

end FanoOK

/-- An actual successful triple, not the type of its witnesses. -/
abbrev Passing (T : Table w) :=
  {a : Fin w × Fin w × Fin w // T.Pass a.1 a.2.1 a.2.2}

@[simp] theorem card_passing (T : Table w) : Fintype.card (Passing T) = T.tests :=
  Fintype.card_subtype _

/-- The injectivity map into the dependent sum of successful tests over frames. -/
def encode (hlin : Linear G) (d : ∀ v, G.degree v ≤ w) (q : fanoQuadrangles G) :
    Σ f : Frame G, Passing (f.table hlin d) :=
  let h := mem_fanoQuadrangles.mp q.property
  ⟨h.frame, h.testKey d, h.test_passes hlin d⟩

theorem encode_injective (hlin : Linear G) (d : ∀ v, G.degree v ≤ w) :
    Injective (encode hlin d) := by
  intro a b e
  let ha := mem_fanoQuadrangles.mp a.property
  let hb := mem_fanoQuadrangles.mp b.property
  have hf : ha.frame = hb.frame := congrArg Sigma.fst e
  have hk : ha.testKey d = hb.testKey d := congrArg
    (fun u : Σ f : Frame G, Passing (f.table hlin d) => u.2.val) e
  obtain ⟨hp, hL⟩ := ha.determined hb hlin d hf hk
  exact Subtype.ext (Prod.ext hp hL)

/-- Before averaging: no multiplicity factor is lost in passing to tests. -/
theorem card_le_sum_tests (G : SimpleGraph (Fin n)) (hlin : Linear G) (d : ∀ v, G.degree v ≤ w) :
    (fanoQuadrangles G).card ≤ ∑ f : Frame G, (f.table hlin d).tests := by
  simpa only [Fintype.card_coe, Fintype.card_sigma, card_passing] using
    Fintype.card_le_of_injective _ (encode_injective hlin d)

/-- The line and three ordered neighbors, each coded in its pencil at `l`. -/
def Frame.address (f : Frame G) (d : ∀ v, G.degree v ≤ w) : Fin n × Fin w × Fin w × Fin w :=
  (f.l, label d f.ul.symm, label d f.vl.symm, label d f.zl.symm)

theorem Frame.address_injective (d : ∀ v, G.degree v ≤ w) : Injective (fun f : Frame G => f.address d) := by
  intro f g h
  simp only [address, Prod.mk.injEq] at h
  exact Frame.ext h.1 (eq_of_label_eq d h.1 h.2.1) (eq_of_label_eq d h.1 h.2.2.1)
    (eq_of_label_eq d h.1 h.2.2.2)

theorem card_frames_le (G : SimpleGraph (Fin n)) (d : ∀ v, G.degree v ≤ w) :
    Fintype.card (Frame G) ≤ n * w ^ 3 := by
  simpa [pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective _ (Frame.address_injective d)

private def emptyTable (w : ℕ) : Table w where
  cell _ _ := none
  row_inj := by simp
  col_inj := by simp

/-- Deterministic finite averaging for ordered Fano quadrangles, also valid
    when there are no frames or the padded alphabet is empty. -/
theorem exists_table {Q : ℕ} (G : SimpleGraph (Fin n)) (hlin : Linear G)
    (hdeg : ∀ v, G.degree v ≤ w) (hQ : Q ≤ (fanoQuadrangles G).card) :
    ∃ T : Table w, Q ≤ n * w ^ 3 * T.tests := by
  let tests (f : Frame G) := (f.table hlin hdeg).tests
  have mass : Q ≤ ∑ f, tests f := hQ.trans (card_le_sum_tests G hlin hdeg)
  by_cases h : (univ : Finset (Frame G)).Nonempty
  · obtain ⟨f, _, hf⟩ := univ.exists_max_image tests h
    refine ⟨f.table hlin hdeg, mass.trans ?_⟩
    calc ∑ g, tests g ≤ Fintype.card (Frame G) * tests f := by
           simpa only [card_univ, Nat.nsmul_eq_mul] using univ.sum_le_card_nsmul tests (tests f) hf
         _ ≤ _ := Nat.mul_le_mul_right _ (card_frames_le G hdeg)
  · have hzero : Q ≤ 0 := by simpa only [not_nonempty_iff_eq_empty.mp h, sum_empty] using mass
    exact ⟨emptyTable w, hzero.trans (Nat.zero_le _)⟩

/-- If a concrete decision procedure is used to compute the degrees, its
    enumeration of the neighborhoods need not be definitionally the classical
    one used inside the table construction. -/
theorem exists_table_of_degree_le {Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hlin : Linear G) (hdeg : ∀ v, G.degree v ≤ w) (hQ : Q ≤ (fanoQuadrangles G).card) :
    ∃ T : Table w, Q ≤ n * w ^ 3 * T.tests := by
  apply exists_table G hlin _ hQ
  convert! hdeg

/-- Variant with mathlib's single maximum-degree bound. -/
theorem exists_table_of_maxDegree {Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hlin : Linear G) (hdeg : G.maxDegree ≤ w) (hQ : Q ≤ (fanoQuadrangles G).card) :
    ∃ T : Table w, Q ≤ n * w ^ 3 * T.tests :=
  exists_table_of_degree_le G hlin (fun v => (G.degree_le_maxDegree v).trans hdeg) hQ

end
end Cap713.OrderFrame
