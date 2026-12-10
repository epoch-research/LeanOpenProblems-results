import Submission.R970.RadialFreeze4

/-!
# A finite profile for the free cells of a marked box

The `s` short-prime cells occur in list order, followed by the row cell. The
height `Y` is common to all of them. `Lanes` describes the producer's *whole*
lanes, not an image of one sampled grid word. `Good` is paid at the actual
**left endpoint** of the lane, not at `log p` or at `Y`.

* `Profile.ofList` uses bounds on every prime in each selected lane and a small
  mesh; `Profile.ofHulls` uses bounds on the whole closed hull, with no such
  mesh premise. `Profile.ofFullAxes` takes Good and whole-lane inclusion in
  producer axes, as in a marked tag. No lower bound on `s` is needed.
* `F.toPrimeBox` and `F.inCells` use exactly these lanes and their left edges.
* `F.axis_le`, `F.row_bounds`, `F.axis_card_lower`, `F.row_card_lower` and
  `F.testBias` are finite, uniform in every vertex and row. They do not assume
  any cardinality at the scale of `Y`, or any cancellation estimate.
-/

namespace Erdos970.CellProfile4

open RadialFreeze4 Real

/-- A full prime/key membership iff, and log-mesh information on **all** its
members. No order or spacing of the integer keys is used. -/
structure Lanes (mesh : ℝ) where
  idx : ℕ → ℕ
  lane : ℕ → Finset ℕ
  left : ℕ → ℝ
  mem_lane : ∀ {p c}, p ∈ lane c ↔ p.Prime ∧ idx p = c
  span : ∀ {p c}, p ∈ lane c → left c ≤ log p ∧ log p ≤ left c + mesh

variable {mesh Y : ℝ} {s : ℕ}

namespace Lanes

/-- Edge data can equivalently be supplied at the producer's key of each prime. -/
def ofEdges (idx : ℕ → ℕ) (lane : ℕ → Finset ℕ) (left : ℕ → ℝ)
    (mem_lane : ∀ {p c}, p ∈ lane c ↔ p.Prime ∧ idx p = c)
    (bounds : ∀ p : ℕ, p.Prime → left (idx p) ≤ log p ∧ log p ≤ left (idx p) + mesh) :
    Lanes mesh where
  idx := idx
  lane := lane
  left := left
  mem_lane := mem_lane
  span hm := by obtain ⟨hp, rfl⟩ := mem_lane.mp hm; exact bounds _ hp

variable (M : Lanes mesh)

/-- The f267 productivity predicate. The cardinality is cast to `ℝ`. -/
def Good (c : ℕ) : Prop := exp (87 / 100 * M.left c) ≤ (M.lane c).card

theorem Good.nonempty {c : ℕ} (h : M.Good c) : (M.lane c).Nonempty := by
  apply Finset.card_pos.mp
  exact_mod_cast (exp_pos _).trans_le h

theorem disjoint {a b : ℕ} (h : a ≠ b) : Disjoint (M.lane a) (M.lane b) :=
  Finset.disjoint_left.mpr fun _ hp hq ↦ h ((M.mem_lane.mp hp).2.symm.trans (M.mem_lane.mp hq).2)

theorem exp_span {p c : ℕ} (hp : p ∈ M.lane c) :
    (p : ℝ) ∈ Set.Icc (exp (M.left c)) (exp (M.left c + mesh)) := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.mpr (M.mem_lane.mp hp).1.pos
  exact ⟨(le_log_iff_exp_le pos).mp (M.span hp).1, (log_le_iff_le_exp pos).mp (M.span hp).2⟩

end Lanes

/-- A paid cell with the indicated log band at `Y`. We keep the `1/100` loss
on the left explicitly, so the same endpoint consumer accepts both sources. -/
structure Band (M : Lanes mesh) (c : ℕ) (Y lo hi : ℝ) : Prop where
  good : M.Good c
  logs : ∀ p ∈ M.lane c, log p ∈ Set.Icc (lo * Y) (hi * Y)
  left_lower : (lo - 1/100) * Y ≤ M.left c

namespace Band

variable {M : Lanes mesh} {c : ℕ} {lo hi : ℝ}

/-- A good lane is nonempty. At *one* of its members the lower log bound
therefore gives `lo*Y ≤ left+mesh`; only the small mesh is spent here. -/
theorem ofLogs (good : M.Good c)
    (logs : ∀ p ∈ M.lane c, log p ∈ Set.Icc (lo * Y) (hi * Y)) (small : mesh ≤ 1/100 * Y) :
    Band M c Y lo hi := by
  obtain ⟨p, hp⟩ := good.nonempty M
  refine ⟨good, logs, ?_⟩
  have edge := (logs p hp).1.trans (M.span hp).2
  linarith only [edge, small]

/-- When the producer bounds both edges, no upper bound on `mesh` is needed. -/
theorem ofHull (good : M.Good c) (hY : 0 ≤ Y)
    (hull : lo * Y ≤ M.left c ∧ M.left c + mesh ≤ hi * Y) : Band M c Y lo hi where
  good := good
  logs _ hp := ⟨hull.1.trans (M.span hp).1, (M.span hp).2.trans hull.2⟩
  left_lower := by linarith only [hull.1, hY]

end Band

/-- The literal `s+1` free slots (no guard cells). Distinctness concerns the
keys; neither prime-cell disjointness nor `p < r` is a constructor premise. -/
structure Profile (s : ℕ) (M : Lanes mesh) (Y : ℝ) where
  key : Fin (s + 1) → ℕ
  distinct : Function.Injective key
  height_pos : 0 < Y
  short : ∀ i : Fin s, Band M (key i.castSucc) Y (39/100) (45/100)
  row : Band M (key (Fin.last s)) Y (47/100) (51/100)

/-- Index in the original key list, using the producer's width equality. -/
def keyAt (cells : List ℕ) (width : cells.length = s + 1) (j : Fin (s + 1)) : ℕ :=
  cells[j.val]'(width.symm ▸ j.isLt)

theorem keyAt_injective (cells : List ℕ) (width : cells.length = s + 1) (h : cells.Nodup) :
    Function.Injective (keyAt cells width) := fun _ _ eq ↦ Fin.ext (h.getElem_inj_iff.mp eq)

/-- `Ready`/narrow-band mesh allowance for a fixed integer `s` implies the
weaker allowance used in `Band.ofLogs`. -/
theorem small_of_width (s : ℕ) (hY : 0 ≤ Y)
    (h : mesh ≤ (1 / (1000 * ((s : ℝ) + 1))) * Y) : mesh ≤ 1/100 * Y := by
  apply h.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) ?_) hY)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

namespace Profile

variable (M : Lanes mesh) (cells : List ℕ) (width : cells.length = s + 1)
    (distinct : cells.Nodup) (hY : 0 < Y)

/-- Direct constructor when the producer gives log bounds at the primes, not
at the left edges. `distinct` can be `c.freeSorted.imp Nat.ne_of_lt`. -/
def ofList (small : mesh ≤ 1/100 * Y) (good : ∀ j, M.Good (keyAt cells width j))
    (axis : ∀ (i : Fin s) (p : ℕ), p ∈ M.lane (keyAt cells width i.castSucc) →
      log p ∈ Set.Icc (39/100 * Y) (45/100 * Y))
    (row : ∀ r ∈ M.lane (keyAt cells width (Fin.last s)), log r ∈ Set.Icc (47/100 * Y) (51/100 * Y)) :
    Profile s M Y where
  key := keyAt cells width
  distinct := keyAt_injective cells width distinct
  height_pos := hY
  short i := Band.ofLogs (good _) (axis i) small
  row := Band.ofLogs (good _) row small

/-- Constructor for a certified word scan that bounds the **closed hulls**. -/
def ofHulls (good : ∀ j, M.Good (keyAt cells width j))
    (axis : ∀ i : Fin s, let c := keyAt cells width i.castSucc
      39/100 * Y ≤ M.left c ∧ M.left c + mesh ≤ 45/100 * Y)
    (row : let c := keyAt cells width (Fin.last s)
      47/100 * Y ≤ M.left c ∧ M.left c + mesh ≤ 51/100 * Y) : Profile s M Y where
  key := keyAt cells width
  distinct := keyAt_injective cells width distinct
  height_pos := hY
  short i := Band.ofHull (good _) hY.le (axis i)
  row := Band.ofHull (good _) hY.le row

/-- A marked tag certifies an entire cell inside an axis, at a **single**
height for all its slots. This constructor uses that inclusion on every prime. -/
def ofFullAxes (small : mesh ≤ 1/100 * Y) (axis : ℕ → Finset ℕ)
    (full : ∀ j : Fin (s+1), let c := keyAt cells width j; M.Good c ∧ M.lane c ⊆ axis j.val)
    (short : ∀ (i : Fin s) (p : ℕ), p ∈ axis i.val → log p ∈ Set.Icc (39/100 * Y) (45/100 * Y))
    (row : ∀ r ∈ axis s, log r ∈ Set.Icc (47/100 * Y) (51/100 * Y)) : Profile s M Y :=
  ofList M cells width distinct hY small (fun j ↦ (full j).1)
    (fun i p hp ↦ short i p ((full i.castSucc).2 hp))
    (fun r hr ↦ row r ((full (Fin.last s)).2 hr))

variable {M} (F : Profile s M Y)

/-- The log-left edges used by radial freezing. -/
def u (i : Fin s) : ℝ := M.left (F.key i.castSucc)
def ur : ℝ := M.left (F.key (Fin.last s))

/-- The short cells and the row are definitionally the producer's full lanes. -/
def toPrimeBox : PrimeBox (Fin s) where
  S i := M.lane (F.key i.castSucc)
  R := M.lane (F.key (Fin.last s))
  axis_ne i := (F.short i).good.nonempty M
  row_ne := F.row.good.nonempty M
  axis_prime _ _ hp := (M.mem_lane.mp hp).1
  row_prime _ hr := (M.mem_lane.mp hr).1
  disjoint := fun i j hij ↦ M.disjoint (fun e ↦ hij (Fin.castSucc_inj.mp (F.distinct e)))
  below := by
    intro i p hp r hr
    have pp := Nat.cast_pos (α := ℝ).mpr (M.mem_lane.mp hp).1.pos
    have pr := Nat.cast_pos (α := ℝ).mpr (M.mem_lane.mp hr).1.pos
    have lt : log p < log r := lt_of_le_of_lt ((F.short i).logs p hp).2
      ((by linarith only [F.height_pos] : 45/100 * Y < 47/100 * Y).trans_le (F.row.logs r hr).1)
    exact_mod_cast (log_lt_log_iff pp pr).mp lt

@[simp] theorem toPrimeBox_S (i : Fin s) : F.toPrimeBox.S i = M.lane (F.key i.castSucc) := rfl
@[simp] theorem toPrimeBox_R : F.toPrimeBox.R = M.lane (F.key (Fin.last s)) := rfl

theorem inCells : F.toPrimeBox.InCells F.ur F.u mesh :=
  ⟨fun r ↦ M.exp_span r.property, fun _ p ↦ M.exp_span p.property⟩

theorem axis_le (i : Fin s) (p : F.toPrimeBox.S i) : (p.val : ℝ) ≤ exp (45/100 * Y) :=
  (log_le_iff_le_exp (Nat.cast_pos.mpr (F.toPrimeBox.axis_prime i _ p.property).pos)).mp
    ((F.short i).logs _ p.property).2

/-- The actual stronger row band, before weakening the lower bound for consumers. -/
theorem row_bounds_tight (r : F.toPrimeBox.R) :
    (r.val : ℝ) ∈ Set.Icc (exp (47/100 * Y)) (exp (51/100 * Y)) := by
  have pos : (0 : ℝ) < r.val := Nat.cast_pos.mpr (F.toPrimeBox.row_prime _ r.property).pos
  exact ⟨(le_log_iff_exp_le pos).mp (F.row.logs _ r.property).1,
    (log_le_iff_le_exp pos).mp (F.row.logs _ r.property).2⟩

theorem row_bounds (r : F.toPrimeBox.R) :
    (r.val : ℝ) ∈ Set.Icc (exp (40/100 * Y)) (exp (51/100 * Y)) :=
  ⟨(exp_le_exp.mpr (by linarith only [F.height_pos])).trans (F.row_bounds_tight r).1, (F.row_bounds_tight r).2⟩

theorem axis_left_lower (i : Fin s) : 38/100 * Y ≤ F.u i := by
  unfold u
  linarith only [(F.short i).left_lower]

theorem row_left_lower : 46/100 * Y ≤ F.ur := by
  unfold ur
  linarith only [F.row.left_lower]

/-- `.38Y` is a log-left bound, NOT an exponent one may assume for the card. -/
theorem axis_card_lower_strong (i : Fin s) : exp (33/100 * Y) ≤ (F.toPrimeBox.S i).card := by
  apply LE.le.trans (b := exp (87/100 * F.u i)) _ (F.short i).good
  exact exp_le_exp.mpr (by linarith only [F.axis_left_lower i, F.height_pos])

theorem axis_card_lower (i : Fin s) : exp (30/100 * Y) ≤ (F.toPrimeBox.S i).card :=
  (exp_le_exp.mpr (by linarith only [F.height_pos])).trans (F.axis_card_lower_strong i)

theorem row_card_lower : exp (40/100 * Y) ≤ F.toPrimeBox.R.card := by
  apply LE.le.trans (b := exp (87/100 * F.ur)) _ F.row.good
  exact exp_le_exp.mpr (by linarith only [F.row_left_lower, F.height_pos])

/-- The two cardinalities are those of the *actual* lanes. Holds even for `i=j`;
use `fun r i j _ ↦ F.testBias r i j` for the distinct-pair test budget. -/
theorem testBias (r : F.toPrimeBox.R) (i j : Fin s) :
    sqrt ((r.val : ℝ) / ((F.toPrimeBox.S i).card * ((F.toPrimeBox.S j).card : ℝ))) ≤ exp (-(4/100) * Y) := by
  let a := 30/100 * Y
  let t := -(4/100) * Y
  have ni : exp a ≤ (F.toPrimeBox.S i).card := F.axis_card_lower i
  have nj : exp a ≤ (F.toPrimeBox.S j).card := F.axis_card_lower j
  have dn := mul_pos ((exp_pos _).trans_le ni) ((exp_pos _).trans_le nj)
  apply sqrt_le_iff.mpr ⟨(exp_pos _).le, (div_le_iff₀ dn).mpr ?_⟩
  calc
    (r.val : ℝ) ≤ exp (51/100 * Y) := (F.row_bounds r).2
    _ ≤ exp ((t + t) + (a + a)) := exp_le_exp.mpr (by dsimp [t, a]; linarith only [F.height_pos])
    _ = exp t ^ 2 * (exp a * exp a) := by simp only [exp_add, sq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul ni nj (exp_pos _).le (by positivity)) (sq_nonneg _)

end Profile
end Erdos970.CellProfile4
