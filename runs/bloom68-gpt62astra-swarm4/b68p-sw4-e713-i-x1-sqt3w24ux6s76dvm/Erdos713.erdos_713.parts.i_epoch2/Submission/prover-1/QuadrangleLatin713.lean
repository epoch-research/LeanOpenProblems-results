import Submission.Fano713
import Submission.LatinStability713

/-!
# From collinear-diagonal quadrangles to ordered intercalates

We use the point and line copies of the *same* simple graph. Distinctness is
required within, but not across, the two roles. In a linear graph, the good
ordered frames with a fixed diagonal line and three fixed directions inject
into the ordered intercalates of a single partial Latin array.
-/

noncomputable section
namespace QuadrangleLatin713

open Finset Function LatinStability713
open Fano713.Label
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Two distinct vertices have at most one common neighbor (for joins or meets). -/
def Linear : Prop := ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x →
  G.Adj a y → G.Adj b y → x = y

/-- Labels A,B,C,D in frame order. -/
def cornerLabel (i : Fin 4) : Fin 15 := ⟨i.val, by omega⟩

/-- Labels A,B,C,D,X,Y,Z in point order. -/
def pointLabel (i : Fin 7) : Fin 15 := ⟨i.val, by omega⟩

/-- Labels AB,AC,AD,BC,BD,CD,XY in line order. YZ shares the label of XY. -/
def lineLabel (i : Fin 7) : Fin 15 := ⟨7 + i.val, by omega⟩

/-- Incidence and rolewise distinctness for a collinear-diagonal realization of `J`. -/
structure FrameWitness (f : Fin 4 → V) (L : Fin 15 → V) : Prop where
  frame : ∀ i, L (cornerLabel i) = f i
  edges : ∀ {i j}, Fano713.J.Adj i j → G.Adj (L i) (L j)
  diagonal : L XY = L YZ
  points : Injective (fun i : Fin 7 => L (pointLabel i))
  lines : Injective (fun i : Fin 7 => L (lineLabel i))

/-- An ordered good frame. Witnesses extending it are not part of the count. -/
def GoodFrame (f : Fin 4 → V) : Prop := ∃ L, FrameWitness G f L

/-- Number of good ordered frames, without multiplicity. -/
def goodCount [Fintype V] : ℕ := (univ.filter (GoodFrame G)).card

/-- For each pencil, distinct lines have distinct numbers in the padded index set. -/
abbrev PencilNumbering (m : ℕ) := ∀ x : V, G.neighborSet x ↪ Fin m

/-- A degree bound suffices to number all the pencils, independently. -/
def pencilNumbering [Fintype V] [DecidableRel G.Adj] {m : ℕ}
    (hdeg : ∀ v, G.degree v ≤ m) : PencilNumbering G m := fun x =>
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa only [G.card_neighborSet_eq_degree, Fintype.card_fin] using hdeg x))

/-- A diagonal line with an ordered triple of distinct points on it. -/
@[ext] structure Direction where
  k : V
  x : V
  y : V
  z : V
  hx : G.Adj k x
  hy : G.Adj k y
  hz : G.Adj k z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {G} {m : ℕ}

namespace Direction

instance [Fintype V] : Fintype (Direction G) :=
  Fintype.ofInjective (fun q : Direction G => (q.k, q.x, q.y, q.z)) (by
    intro q q' h
    simp only [Prod.mk.injEq] at h
    exact Direction.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Record the line and the three neighbor numbers. -/
def key (e : PencilNumbering G m) (q : Direction G) : V × Fin m × Fin m × Fin m :=
  (q.k, e q.k ⟨q.x, q.hx⟩, e q.k ⟨q.y, q.hy⟩, e q.k ⟨q.z, q.hz⟩)

theorem key_injective (e : PencilNumbering G m) : Injective (key e) := by
  rintro ⟨k,x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ ⟨k',x',y',z',hx',hy',hz',hxy',hxz',hyz'⟩ h
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl, ex, ey, ez⟩ := h
  exact Direction.ext rfl (congrArg Subtype.val ((e k).injective ex))
    (congrArg Subtype.val ((e k).injective ey)) (congrArg Subtype.val ((e k).injective ez))

theorem card_le [Fintype V] (e : PencilNumbering G m) :
    Fintype.card (Direction G) ≤ Fintype.card V * m^3 := by
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, one_mul, mul_assoc]
    using Fintype.card_le_of_injective (key e) (key_injective e)

end Direction

/-- The line numbered `i` in the pencil through `x` exists and passes through `p`. -/
def Through (e : PencilNumbering G m) (x : V) (i : Fin m) (p : V) : Prop :=
  ∃ l : G.neighborSet x, e x l = i ∧ G.Adj p l.val

/-- The join with an off-direction point determines its pencil number. -/
private lemma through_index_unique {e : PencilNumbering G m} (hlin : Linear G)
    {x p : V} {i j : Fin m} (hxp : x ≠ p)
    (a : Through e x i p) (b : Through e x j p) : i = j := by
  obtain ⟨l, rfl, hl⟩ := a
  obtain ⟨l', rfl, hl'⟩ := b
  exact congrArg (e x) (Subtype.ext (hlin hxp l.prop hl l'.prop hl'))

/-- Lines from two different pencils on `k` meeting at `p` off `k` are distinct.
Their numbers therefore determine `p` by uniqueness of the meet. -/
private lemma through_point_unique {e : PencilNumbering G m} (hlin : Linear G)
    {k x y p p' : V} {i j : Fin m} (hx : G.Adj k x) (hy : G.Adj k y) (hxy : x ≠ y)
    (hp : ¬G.Adj k p) (a : Through e x i p) (b : Through e y j p)
    (a' : Through e x i p') (b' : Through e y j p') : p = p' := by
  obtain ⟨r, hr, pr⟩ := a
  obtain ⟨c, hc, pc⟩ := b
  obtain ⟨r', hr', pr'⟩ := a'
  obtain ⟨c', hc', pc'⟩ := b'
  obtain rfl := (e x).injective (hr.trans hr'.symm)
  obtain rfl := (e y).injective (hc.trans hc'.symm)
  have hrc : r.val ≠ c.val := by
    intro he
    have hyR : G.Adj y r.val := he ▸ c.prop
    have hrk : r.val = k := hlin hxy r.prop hyR hx.symm hy.symm
    exact hp (hrk ▸ pr.symm)
  exact hlin hrc pr.symm pc.symm pr'.symm pc'.symm

/-- A site giving a filled cell: the three numbered lines pass through the
same point off the diagonal line. Consequently none of these lines is `q.k`;
the numbers for `q.k` and the padding can only give missing entries. -/
structure EntryAt (e : PencilNumbering G m) (q : Direction G) (r c u : Fin m) (p : V) : Prop where
  outside : ¬G.Adj q.k p
  row : Through e q.x r p
  col : Through e q.y c p
  symb : Through e q.z u p

namespace EntryAt

variable {e : PencilNumbering G m} {q : Direction G} {r c u r' c' u' : Fin m} {p p' : V}

theorem point_eq (a : EntryAt e q r c u p) (hlin : Linear G) (b : EntryAt e q r c u' p') :
    p = p' := through_point_unique hlin q.hx q.hy q.xy a.outside a.row a.col b.row b.col

theorem symbol_eq (a : EntryAt e q r c u p) (hlin : Linear G) (b : EntryAt e q r c u' p') :
    u = u' := by
  obtain rfl := a.point_eq hlin b
  exact through_index_unique hlin (fun h : q.z = p => a.outside (h ▸ q.hz)) a.symb b.symb

theorem column_eq (a : EntryAt e q r c u p) (hlin : Linear G) (b : EntryAt e q r c' u p') :
    c = c' := by
  obtain rfl := through_point_unique hlin q.hx q.hz q.xz a.outside a.row a.symb b.row b.symb
  exact through_index_unique hlin (fun h : q.y = p => a.outside (h ▸ q.hy)) a.col b.col

theorem row_eq (a : EntryAt e q r c u p) (hlin : Linear G) (b : EntryAt e q r' c u p') :
    r = r' := by
  obtain rfl := through_point_unique hlin q.hy q.hz q.yz a.outside a.col a.symb b.col b.symb
  exact through_index_unique hlin (fun h : q.x = p => a.outside (h ▸ q.hx)) a.row b.row

end EntryAt

private def rawCell (e : PencilNumbering G m) (q : Direction G) (r c : Fin m) : Option (Fin m) :=
  if h : ∃ u p, EntryAt e q r c u p then some h.choose else none

private theorem rawCell_spec (hlin : Linear G) (e : PencilNumbering G m) (q : Direction G)
    {r c u : Fin m} : rawCell e q r c = some u ↔ ∃ p, EntryAt e q r c u p := by
  unfold rawCell
  split_ifs with h
  · constructor
    · intro he
      exact Option.some.inj he ▸ h.choose_spec
    · rintro ⟨p, hp⟩
      obtain ⟨p', hp'⟩ := h.choose_spec
      exact congrArg some (hp'.symbol_eq hlin hp)
  · constructor
    · intro he; cases he
    · rintro ⟨p, hp⟩; exact (h ⟨u,p,hp⟩).elim

/-- The partial Latin array of three direction pencils, padded to the uniform order `m`. -/
def directionArray (hlin : Linear G) (e : PencilNumbering G m) (q : Direction G) :
    PartialLatin (Fin m) where
  cell := rawCell e q
  row_inj := by
    intro r c d u h h'
    obtain ⟨_, a⟩ := (rawCell_spec hlin e q).mp h
    obtain ⟨_, b⟩ := (rawCell_spec hlin e q).mp h'
    exact a.column_eq hlin b
  col_inj := by
    intro r s c u h h'
    obtain ⟨_, a⟩ := (rawCell_spec hlin e q).mp h
    obtain ⟨_, b⟩ := (rawCell_spec hlin e q).mp h'
    exact a.row_eq hlin b

/-- Precisely the concurrent triples off `q.k` are used; there is no arbitrary
thinning of the array to make it Latin. -/
theorem directionArray_cell (hlin : Linear G) (e : PencilNumbering G m) (q : Direction G)
    {r c u : Fin m} : (directionArray hlin e q).cell r c = some u ↔ ∃ p, EntryAt e q r c u p :=
  rawCell_spec hlin e q

/-- An ordered intercalate together with its four prescribed sites. The key
`t` stores only `(AB, CD, AC)` as pencil numbers. -/
def RectangleAt (e : PencilNumbering G m) (q : Direction G) (t : Fin m × Fin m × Fin m)
    (f : Fin 4 → V) : Prop :=
  t.1 ≠ t.2.1 ∧ ∃ d u v, t.2.2 ≠ d ∧ u ≠ v ∧
    EntryAt e q t.1 t.2.2 u (f 0) ∧ EntryAt e q t.2.1 d u (f 3) ∧
    EntryAt e q t.1 d v (f 1) ∧ EntryAt e q t.2.1 t.2.2 v (f 2)

namespace RectangleAt

variable {e : PencilNumbering G m} {q : Direction G} {t : Fin m × Fin m × Fin m}
  {f g : Fin 4 → V}

theorem inter (hf : RectangleAt e q t f) (hlin : Linear G) :
    (directionArray hlin e q).Inter t.1 t.2.1 t.2.2 := by
  obtain ⟨hrs,d,u,v,hcd,huv,a,b,c,h⟩ := hf
  exact ⟨hrs,d,u,v,hcd,huv, (directionArray_cell hlin e q).mpr ⟨_,a⟩,
    (directionArray_cell hlin e q).mpr ⟨_,b⟩, (directionArray_cell hlin e q).mpr ⟨_,c⟩,
    (directionArray_cell hlin e q).mpr ⟨_,h⟩⟩

/-- The first row and column fix `u`. In the second row this fixes the other
column `d`. Now each of the four ordered corners is the meet of its grid lines. -/
theorem frame_eq (hf : RectangleAt e q t f) (hlin : Linear G) (hg : RectangleAt e q t g) :
    f = g := by
  obtain ⟨_,d,u,v,_,_,a₁,d₁,b₁,c₁⟩ := hf
  obtain ⟨_,d',u',v',_,_,a₂,d₂,b₂,c₂⟩ := hg
  obtain rfl := a₁.symbol_eq hlin a₂
  obtain rfl := d₁.column_eq hlin d₂
  funext i
  fin_cases i
  · exact a₁.point_eq hlin a₂
  · exact b₁.point_eq hlin b₂
  · exact c₁.point_eq hlin c₂
  · exact d₁.point_eq hlin d₂

end RectangleAt

namespace FrameWitness

variable {f : Fin 4 → V} {L : Fin 15 → V}

/-- The common line of a witness and its three marked points. -/
def direction (w : FrameWitness G f L) : Direction G where
  k := L XY
  x := L X
  y := L Y
  z := L Z
  hx := w.edges (by decide : Fano713.J.Adj XY X)
  hy := w.edges (by decide : Fano713.J.Adj XY Y)
  hz := w.diagonal ▸ w.edges (by decide : Fano713.J.Adj YZ Z)
  xy := w.points.ne (by decide : (4 : Fin 7) ≠ 5)
  xz := w.points.ne (by decide : (4 : Fin 7) ≠ 6)
  yz := w.points.ne (by decide : (5 : Fin 7) ≠ 6)

private theorem corner_ne_X (w : FrameWitness G f L) (i : Fin 4) : L (cornerLabel i) ≠ L X := by
  let j : Fin 7 := ⟨i.val, by omega⟩
  have hne : j ≠ 4 := by
    intro he
    have h := congrArg Fin.val he
    change i.val = 4 at h
    omega
  exact w.points.ne hne

private def number (w : FrameWitness G f L) (e : PencilNumbering G m) (p l : Fin 15)
    (h : Fano713.J.Adj p l) : Fin m := e (L p) ⟨L l, w.edges h⟩

private theorem number_ne (w : FrameWitness G f L) (e : PencilNumbering G m) {p l l' : Fin 15}
    (hne : L l ≠ L l') (h : Fano713.J.Adj p l := by decide) (h' : Fano713.J.Adj p l' := by decide) :
    w.number e p l h ≠ w.number e p l' h' :=
  fun he => hne (congrArg Subtype.val ((e (L p)).injective he))

private theorem corner_entry (w : FrameWitness G f L) (hlin : Linear G) (e : PencilNumbering G m)
    (i : Fin 4) {r c u : Fin 15} {hr : Fano713.J.Adj X r} {hc : Fano713.J.Adj Y c}
    {hu : Fano713.J.Adj Z u} (hrk : L r ≠ L XY)
    (hpr : Fano713.J.Adj (cornerLabel i) r) (hpc : Fano713.J.Adj (cornerLabel i) c)
    (hpu : Fano713.J.Adj (cornerLabel i) u) :
    EntryAt e w.direction (w.number e X r hr) (w.number e Y c hc) (w.number e Z u hu) (f i) := by
  rw [← w.frame i]
  refine ⟨?_, ⟨⟨_, w.edges hr⟩, rfl, w.edges hpr⟩, ⟨⟨_, w.edges hc⟩, rfl, w.edges hpc⟩,
    ⟨⟨_, w.edges hu⟩, rfl, w.edges hpu⟩⟩
  intro hk
  -- On K the distinct corner and X would have two joins, the row line and K.
  exact hrk (hlin (w.corner_ne_X i) (w.edges hpr) (w.edges hr) hk.symm w.direction.hx.symm)

/-- The opposite-side pencils are rows `(AB,CD)`, columns `(AC,BD)`, symbols `(AD,BC)`. -/
theorem exists_rectangle (w : FrameWitness G f L) (hlin : Linear G) (e : PencilNumbering G m) :
    ∃ t, RectangleAt e w.direction t f := by
  let r := w.number e X AB (by decide)
  let s := w.number e X CD (by decide)
  let c := w.number e Y AC (by decide)
  let d := w.number e Y BD (by decide)
  let u := w.number e Z AD (by decide)
  let v := w.number e Z BC (by decide)
  have habk : L AB ≠ L XY := w.lines.ne (by decide : (0 : Fin 7) ≠ 6)
  have hcdk : L CD ≠ L XY := w.lines.ne (by decide : (5 : Fin 7) ≠ 6)
  refine ⟨(r,s,c), ?_, d, u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w.number_ne e (w.lines.ne (by decide : (0 : Fin 7) ≠ 5))
  · exact w.number_ne e (w.lines.ne (by decide : (1 : Fin 7) ≠ 4))
  · exact w.number_ne e (w.lines.ne (by decide : (2 : Fin 7) ≠ 3))
  · apply w.corner_entry hlin e 0 habk <;> decide
  · apply w.corner_entry hlin e 3 hcdk <;> decide
  · apply w.corner_entry hlin e 1 habk <;> decide
  · apply w.corner_entry hlin e 2 hcdk <;> decide

end FrameWitness

/-- The finite counting injection: each good frame maps to a direction tuple
and an ordered intercalate of *that tuple's* array. No multiplicity factor for
the missing column, the four corners or the witnesses is needed. -/
theorem goodCount_le_sum_intercalateCount [Fintype V] (hlin : Linear G) (e : PencilNumbering G m) :
    goodCount G ≤ ∑ q : Direction G, (directionArray hlin e q).intercalateCount := by
  let S := univ.filter (GoodFrame G)
  let I (q : Direction G) := univ.filter (fun t : Fin m × Fin m × Fin m =>
    (directionArray hlin e q).Inter t.1 t.2.1 t.2.2)
  have rep (a : S) : ∃ q t, RectangleAt e q t a.val := by
    obtain ⟨L,w⟩ := (mem_filter.mp a.prop).2
    obtain ⟨t,ht⟩ := w.exists_rectangle hlin e
    exact ⟨w.direction,t,ht⟩
  choose dir triple hr using rep
  let enc (a : S) : Σ q : Direction G, ↥(I q) :=
    ⟨dir a, ⟨triple a, mem_filter.mpr ⟨mem_univ _, (hr a).inter hlin⟩⟩⟩
  have hinj : Injective enc := by
    intro a b he
    have hpair : (dir a, triple a) = (dir b, triple b) :=
      congrArg (fun s : Σ q : Direction G, ↥(I q) => (s.1, s.2.val)) he
    have hb := hr b
    rw [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2] at hb
    exact Subtype.ext ((hr a).frame_eq hlin hb)
  simpa only [Fintype.card_sigma, Fintype.card_coe, S, I, goodCount, PartialLatin.intercalateCount]
    using Fintype.card_le_of_injective enc hinj

/-- The number of direction tuples contributes at most the factor `|V| m³`. -/
theorem goodCount_le_of_directionBound [Fintype V] (hlin : Linear G) (e : PencilNumbering G m)
    {M : ℕ} (hM : ∀ q, (directionArray hlin e q).intercalateCount ≤ M) :
    goodCount G ≤ Fintype.card V * m^3 * M := calc
  goodCount G ≤ ∑ q : Direction G, (directionArray hlin e q).intercalateCount :=
    goodCount_le_sum_intercalateCount hlin e
  _ ≤ ∑ _q : Direction G, M := sum_le_sum (fun q _ => hM q)
  _ = Fintype.card (Direction G) * M := by simp
  _ ≤ Fintype.card V * m^3 * M := Nat.mul_le_mul_right M (Direction.card_le e)

variable (G)

/-- Finite quadrangle-to-Latin reduction. The maximum can be taken over the
actual direction arrays and one empty array (for the case of no directions).
No positivity assumption on the degree bound or on the vertex count is needed. -/
theorem exists_partialLatin [Fintype V] [DecidableRel G.Adj] {D : ℕ}
    (hlin : Linear G) (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ A : PartialLatin (Fin D), goodCount G ≤ Fintype.card V * D^3 * A.intercalateCount := by
  let e := pencilNumbering G hdeg
  let table : Option (Direction G) → PartialLatin (Fin D)
    | some q => directionArray hlin e q
    | none => ⟨fun _ _ => none, by simp, by simp⟩
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => (table i).intercalateCount) ⟨none, mem_univ _⟩
  exact ⟨table i, goodCount_le_of_directionBound hlin e (fun q => hi (some q) (mem_univ _))⟩

/-- Version using the graph's `maxDegree`. -/
theorem exists_partialLatin_of_maxDegree [Fintype V] [DecidableRel G.Adj] {D : ℕ}
    (hlin : Linear G) (hdeg : G.maxDegree ≤ D) :
    ∃ A : PartialLatin (Fin D), goodCount G ≤ Fintype.card V * D^3 * A.intercalateCount :=
  exists_partialLatin G hlin (fun v => (G.degree_le_maxDegree v).trans hdeg)

end QuadrangleLatin713

#print axioms QuadrangleLatin713.goodCount_le_sum_intercalateCount
#print axioms QuadrangleLatin713.exists_partialLatin
#print axioms QuadrangleLatin713.exists_partialLatin_of_maxDegree
