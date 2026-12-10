import Submission.Route713.ShadowAPI
import Submission.Route713.BoolChart

/-!
# From strong flat quadrangles to a partial Latin chart

For each frame, number its three pencils independently in `Fin D`. Fill only the
concurrences certified by local uniqueness, in all three orientations. The frame and
an ordered proper triple in its chart suffice to recover the four ordered corners.
-/

namespace Route713.Robust.ShadowChart
open SimpleGraph Finset NonFano BoolChart713

variable {V : Type*} {G : SimpleGraph V} {D : ℕ}

/-- An ordered choice of three distinct points on the line at infinity. -/
@[ext] structure Frame (G : SimpleGraph V) where
  line : V
  a : V
  b : V
  c : V
  ha : G.Adj a line
  hb : G.Adj b line
  hc : G.Adj c line
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

abbrev Numbering (G : SimpleGraph V) (D : ℕ) := ∀ v : V, G.neighborSet v ↪ Fin D

/-- Lines through `a` other than the frame line `o`. -/
abbrev Pencil (G : SimpleGraph V) (o a : V) := {r : V // G.Adj a r ∧ r ≠ o}

def index (num : Numbering G D) {o a : V} : Pencil G o a ↪ Fin D where
  toFun r := num a ⟨r.1, r.2.1⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun x : G.neighborSet a => x.val) ((num a).injective h))

/-- Any two rays determine the realizing point, and the realizing point together
with any of the three directions determines the corresponding ray. -/
structure Realizes (G : SimpleGraph V) (p a b c r s t : V) : Prop where
  onR : G.Adj p r
  onS : G.Adj p s
  onT : G.Adj p t
  rs : Uniq G r s
  rt : Uniq G r t
  st : Uniq G s t
  pa : Uniq G p a
  pb : Uniq G p b
  pc : Uniq G p c

/-- All indices must name actual pencil objects, and all six uniqueness tests
must hold at the same concurrence. Unused indices thus give holes. -/
def Entry (num : Numbering G D) (o a b c : V) (i j k : Fin D) : Prop :=
  ∃ (r : Pencil G o a) (s : Pencil G o b) (t : Pencil G o c),
    index num r = i ∧ index num s = j ∧ index num t = k ∧
    ∃ p : V, Realizes G p a b c r.val s.val t.val

private theorem Entry.swap_last {num : Numbering G D} {o a b c : V} {i j k : Fin D}
    (h : Entry num o a b c i j k) : Entry num o a c b i k j := by
  obtain ⟨r,s,t,hi,hj,hk,p,H⟩ := h
  exact ⟨r,t,s,hi,hk,hj,p,H.onR,H.onT,H.onS,H.rt,H.rs,H.st.symm,H.pa,H.pc,H.pb⟩

private theorem Entry.rotate {num : Numbering G D} {o a b c : V} {i j k : Fin D}
    (h : Entry num o a b c i j k) : Entry num o b c a j k i := by
  obtain ⟨r,s,t,hi,hj,hk,p,H⟩ := h
  exact ⟨s,t,r,hj,hk,hi,p,H.onS,H.onT,H.onR,H.st,H.rs.symm,H.rt.symm,H.pb,H.pc,H.pa⟩

private theorem Entry.functional {num : Numbering G D} {o a b c : V} {i j k k' : Fin D}
    (h : Entry num o a b c i j k) (h' : Entry num o a b c i j k') : k = k' := by
  obtain ⟨r,s,t,hi,hj,hk,p,H⟩ := h
  obtain ⟨r',s',t',hi',hj',hk',p',H'⟩ := h'
  obtain rfl : r = r' := (index num).injective (hi.trans hi'.symm)
  obtain rfl : s = s' := (index num).injective (hj.trans hj'.symm)
  obtain rfl : p = p' := H.rs H.onR.symm H.onS.symm H'.onR.symm H'.onS.symm
  have he : t = t' := Subtype.ext (H.pc H.onT t.2.1 H'.onT t'.2.1)
  exact hk.symm.trans ((congrArg (index num) he).trans hk')

private noncomputable def Frame.cell (f : Frame G) (num : Numbering G D) (i j : Fin D) :
    Option (Fin D) := by
  classical
  exact if h : ∃ k, Entry num f.line f.a f.b f.c i j k then some h.choose else none

private theorem Frame.cell_spec (f : Frame G) (num : Numbering G D) {i j k : Fin D} :
    f.cell num i j = some k ↔ Entry num f.line f.a f.b f.c i j k := by
  classical
  unfold Frame.cell
  split <;> rename_i h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hk => Entry.functional h.choose_spec hk⟩
  · constructor
    · intro e; cases e
    · exact fun hk => (h ⟨k,hk⟩).elim

/-- The padded partial Latin chart of a frame. The other two functionality laws
follow by permuting the same certificates, without assumptions on the host. -/
noncomputable def Frame.chart (f : Frame G) (num : Numbering G D) : PartialLatin (Fin D) where
  cell := f.cell num
  row := fun h h' => Entry.functional
    ((f.cell_spec num).mp h).swap_last ((f.cell_spec num).mp h').swap_last
  col := fun h h' => Entry.functional
    ((f.cell_spec num).mp h).rotate ((f.cell_spec num).mp h').rotate

theorem Frame.chart_cell (f : Frame G) (num : Numbering G D) {i j k : Fin D} :
    (f.chart num).cell i j = some k ↔ Entry num f.line f.a f.b f.c i j k :=
  f.cell_spec num

private theorem Frame.cell_of_concur (f : Frame G) (num : Numbering G D)
    (r : Pencil G f.line f.a) (s : Pencil G f.line f.b) (t : Pencil G f.line f.c)
    {p : V} (h : Realizes G p f.a f.b f.c r.val s.val t.val) :
    (f.chart num).cell (index num r) (index num s) = some (index num t) :=
  (f.chart_cell num).mpr ⟨r,s,t,rfl,rfl,rfl,p,h⟩

/-! ## Recovering the four ordered corners from a successful triple -/

/-- Inverse numbering on real objects. We only read indices in the image. -/
private noncomputable def read (num : Numbering G D) (v : V) (i : Fin D) : V := by
  classical
  exact if h : ∃ w : G.neighborSet v, num v w = i then h.choose.val else v

private theorem read_number (num : Numbering G D) (v : V) (w : G.neighborSet v) :
    read num v (num v w) = w.val := by
  classical
  have h : ∃ w' : G.neighborSet v, num v w' = num v w := ⟨w,rfl⟩
  rw [read, dif_pos h]
  exact congrArg Subtype.val ((num v).injective h.choose_spec)

private theorem read_index (num : Numbering G D) {o a : V} (r : Pencil G o a) :
    read num a (index num r) = r.val := read_number num a ⟨r.val,r.2.1⟩

/-- On a certified pair of rays, the common-neighbor selector recovers the corner. -/
private theorem cross_of_uniq {r s p : V} (hrs : Uniq G r s)
    (hr : G.Adj p r) (hs : G.Adj p s) : cross G r s = p := by
  classical
  have h : ∃ q, G.Adj r q ∧ G.Adj s q := ⟨p,hr.symm,hs.symm⟩
  rw [cross, dif_pos h]
  exact hrs h.choose_spec.1 h.choose_spec.2 hr.symm hs.symm

/-- The order `(second row, first row, initial column)` matches `properCount`. -/
private abbrev Success {X : Type*} (L : PartialLatin X) :=
  {z : X × X × X // L.Proper z.2.1 z.1 z.2.2}

private noncomputable def decode (num : Numbering G D) (f : Frame G)
    (z : Success (f.chart num)) : Corner V :=
  let r := read num f.a z.val.2.1
  let r' := read num f.a z.val.1
  let s := read num f.b z.val.2.2
  let s' := read num f.b z.prop.2.choose
  ![cross G r s, cross G r s', cross G r' s, cross G r' s']

/-- The completing column is forced by `Opp.unique`, so the decoder uses no choice
particular to the input quadrangle. -/
private theorem decode_opp (num : Numbering G D) (f : Frame G)
    (r r' : Pencil G f.line f.a) (s s' : Pencil G f.line f.b) (hrr : r ≠ r')
    (opp : (f.chart num).Opp (index num r) (index num r') (index num s) (index num s')) :
    ∃ z : Success (f.chart num), decode num f z =
      ![cross G r.val s.val, cross G r.val s'.val, cross G r'.val s.val, cross G r'.val s'.val] := by
  have good : (f.chart num).Proper (index num r) (index num r') (index num s) :=
    ⟨(index num).injective.ne hrr, index num s', opp⟩
  let z : Success (f.chart num) := ⟨(index num r', index num r, index num s), good⟩
  refine ⟨z, ?_⟩
  have hy : z.prop.2.choose = index num s' := PartialLatin.Opp.unique _ z.prop.2.choose_spec opp
  dsimp only [decode]
  rw [hy]
  simp only [z, read_index]

/-- Every strong flat ordered corner is in the frame-and-proper-triple decoder image. -/
private theorem covered (num : Numbering G D) {u : Corner V} (hu : StrongFlat G u) :
    ∃ (f : Frame G) (z : Success (f.chart num)), decode num f z = u := by
  obtain ⟨P,S,rfl,H,hflat,hP,hS⟩ := hu
  have inc (p : Point) (l : Line) (h : Inc p l := by decide) : G.Adj (P p) (S l) := H.inc p l h
  have sides (i j : Line) (h : i ≠ j := by decide) (hs : ¬ (IsDiag i ∧ IsDiag j) := by simp [IsDiag]) :
      S i ≠ S j := H.injS i j h hs
  have unitSide (i j : Line) (h : i ≠ j := by decide)
      (hi : ¬ IsDiag i := by simp [IsDiag]) (hj : ¬ IsDiag j := by simp [IsDiag]) :
      Uniq G (S i) (S j) := hS i j h hi hj
  let f : Frame G := {
    line := S .j12, a := P .d1, b := P .d2, c := P .d3
    ha := inc .d1 .j12, hb := inc .d2 .j12, hc := hflat.symm ▸ inc .d3 .j13
    ab := H.injP.ne (by decide), ac := H.injP.ne (by decide), bc := H.injP.ne (by decide) }
  let r  : Pencil G f.line f.a := ⟨S .l12, inc .d1 .l12, sides .l12 .j12⟩
  let r' : Pencil G f.line f.a := ⟨S .l34, inc .d1 .l34, sides .l34 .j12⟩
  let s  : Pencil G f.line f.b := ⟨S .l13, inc .d2 .l13, sides .l13 .j12⟩
  let s' : Pencil G f.line f.b := ⟨S .l24, inc .d2 .l24, sides .l24 .j12⟩
  let t  : Pencil G f.line f.c := ⟨S .l14, inc .d3 .l14, sides .l14 .j12⟩
  let t' : Pencil G f.line f.c := ⟨S .l23, inc .d3 .l23, sides .l23 .j12⟩
  have real (p : Point) (i j k : Line)
      (hit : Inc p i ∧ Inc p j ∧ Inc p k := by decide)
      (diff : i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide)
      (side : ¬ IsDiag i ∧ ¬ IsDiag j ∧ ¬ IsDiag k := by simp [IsDiag])
      (corner : p ≠ .d1 ∧ p ≠ .d2 ∧ p ≠ .d3 := by decide) :
      Realizes G (P p) f.a f.b f.c (S i) (S j) (S k) :=
    ⟨inc p i hit.1, inc p j hit.2.1, inc p k hit.2.2,
     hS i j diff.1 side.1 side.2.1, hS i k diff.2.1 side.1 side.2.2,
     hS j k diff.2.2 side.2.1 side.2.2, hP p .d1 corner.1, hP p .d2 corner.2.1,
     hP p .d3 corner.2.2⟩
  have opp : (f.chart num).Opp (index num r) (index num r') (index num s) (index num s') :=
    ⟨index num t, index num t',
     f.cell_of_concur num r  s  t  (real .p1 .l12 .l13 .l14),
     f.cell_of_concur num r' s' t  (real .p4 .l34 .l24 .l14),
     f.cell_of_concur num r' s  t' (real .p3 .l34 .l13 .l23),
     f.cell_of_concur num r  s' t' (real .p2 .l12 .l24 .l23)⟩
  have hline : S .l12 ≠ S .l34 := sides .l12 .l34
  have hrr : r ≠ r' := fun e => hline (congrArg Subtype.val e)
  obtain ⟨z, hz⟩ := decode_opp num f r r' s s' hrr opp
  refine ⟨f, z, hz.trans ?_⟩
  dsimp only [r, r', s, s', pts]
  rw [cross_of_uniq (unitSide .l12 .l13) (inc .p1 .l12) (inc .p1 .l13),
      cross_of_uniq (unitSide .l12 .l24) (inc .p2 .l12) (inc .p2 .l24),
      cross_of_uniq (unitSide .l34 .l13) (inc .p3 .l34) (inc .p3 .l13),
      cross_of_uniq (unitSide .l34 .l24) (inc .p4 .l34) (inc .p4 .l24)]

/-! ## Counting frames and averaging -/

variable [Fintype V]

noncomputable instance : Fintype (Frame G) :=
  Fintype.ofInjective (fun f : Frame G => (f.line, f.a, f.b, f.c)) (by
    intro f g h
    simp only [Prod.mk.injEq] at h
    exact Frame.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

noncomputable def numberingOfDegree [DecidableRel G.Adj] (hd : ∀ v, G.degree v ≤ D) :
    Numbering G D := fun v => Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
  simpa only [G.card_neighborSet_eq_degree, Fintype.card_fin] using hd v

/-- Record the line and the three local indices of the ordered directions. -/
private def frameKey (num : Numbering G D) : Frame G ↪ V × Fin D × Fin D × Fin D where
  toFun f := (f.line, num f.line ⟨f.a,f.ha.symm⟩, num f.line ⟨f.b,f.hb.symm⟩,
    num f.line ⟨f.c,f.hc.symm⟩)
  inj' := by
    intro f g h
    apply Frame.ext
    · exact congrArg Prod.fst h
    · simpa only [read_number] using congrArg (fun z => read num z.1 z.2.1) h
    · simpa only [read_number] using congrArg (fun z => read num z.1 z.2.2.1) h
    · simpa only [read_number] using congrArg (fun z => read num z.1 z.2.2.2) h

theorem card_frame_le (num : Numbering G D) : Fintype.card (Frame G) ≤ Fintype.card V * D ^ 3 :=
  (Fintype.card_le_of_embedding (frameKey num)).trans_eq (by simp [pow_succ, Nat.mul_assoc])

/-- Cover by decoder images so each ordered corner is counted just once, even when
there are several strong flat witnesses. -/
theorem strongCount_le_sum (num : Numbering G D) :
    strongCount G ≤ ∑ f : Frame G, (f.chart num).properCount := by
  classical
  let Code := Σ f : Frame G, Success (f.chart num)
  let dec (t : Code) := decode num t.1 t.2
  let flats := univ.filter (StrongFlat G)
  have onto : Set.SurjOn dec (univ : Finset Code) flats := by
    intro u hu
    obtain ⟨f,z,hz⟩ := covered num (mem_filter.mp hu).2
    exact ⟨⟨f,z⟩, mem_univ _, hz⟩
  calc
    strongCount G = #flats := rfl
    _ ≤ #(univ : Finset Code) := card_le_card_of_surjOn dec onto
    _ = ∑ f : Frame G, Fintype.card (Success (f.chart num)) := by
      rw [card_univ, Fintype.card_sigma]
    _ = _ := sum_congr rfl fun _ _ => Fintype.card_subtype _

private def emptyChart (X : Type*) : PartialLatin X where
  cell _ _ := none
  row h := by cases h
  col h := by cases h

/-- If a frame exists, a frame maximizing the proper count yields the bound. -/
theorem exists_frame [Nonempty (Frame G)] (num : Numbering G D) :
    ∃ f : Frame G, strongCount G ≤ Fintype.card V * D ^ 3 * (f.chart num).properCount := by
  obtain ⟨f, hf⟩ := Finite.exists_max (fun f : Frame G => (f.chart num).properCount)
  refine ⟨f, (strongCount_le_sum num).trans ?_⟩
  calc
    (∑ g : Frame G, (g.chart num).properCount) ≤ ∑ _ : Frame G, (f.chart num).properCount :=
      sum_le_sum fun g _ => hf g
    _ = Fintype.card (Frame G) * (f.chart num).properCount := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_frame_le num)

end Route713.Robust.ShadowChart

namespace Route713.Robust
open SimpleGraph ShadowChart BoolChart713

variable {V : Type*}

/-- Some partial Latin chart of order `D` accounts for at least the frame-average
number of strong flat ordered quadrangles. No global linearity is needed. -/
theorem exists_chart_strongCount_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (D : ℕ)
    (hd : ∀ v, G.degree v ≤ D) :
    ∃ L : PartialLatin (Fin D), strongCount G ≤ Fintype.card V * D ^ 3 * L.properCount := by
  let num := numberingOfDegree hd
  rcases isEmpty_or_nonempty (Frame G) with he | hf
  · have hz : strongCount G ≤ 0 := by simpa using strongCount_le_sum num
    exact ⟨emptyChart _, hz.trans (Nat.zero_le _)⟩
  · obtain ⟨f,h⟩ := exists_frame num
    exact ⟨f.chart num,h⟩

end Route713.Robust
