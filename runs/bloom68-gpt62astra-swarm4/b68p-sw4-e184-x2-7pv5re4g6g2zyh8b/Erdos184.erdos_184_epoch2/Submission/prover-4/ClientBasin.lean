import Submission.RouterHit

/-!
# A finite client basin with ranked relays

`layer G W P a i` is the set reached from `P` by round `i`. A round uses the
number of neighbors in the *entire* preceding layer. We keep the next fringe
separate from the late vertices; only the latter have small degree into the basin.

All sets and degrees are restricted to explicit finsets. No local finiteness or
finiteness of the vertex type is required.
-/

namespace Erdos184.Router.Client

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors of `x` in `T`. -/
def degIn (T : Finset V) (x : V) : ℕ := (T.filter (G.Adj x)).card

theorem degIn_le_card (T : Finset V) (x : V) : degIn G T x ≤ T.card :=
  Finset.card_filter_le ..

theorem degIn_mono {U T : Finset V} (h : U ⊆ T) (x : V) : degIn G U x ≤ degIn G T x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

-- Double-count ordered incidences, so this also works when the sets overlap.
private theorem sum_degIn_comm (U T : Finset V) :
    ∑ x ∈ U, degIn G T x = ∑ y ∈ T, degIn G U y := by
  calc
    _ = ∑ y ∈ T, (Finset.bipartiteBelow G.Adj U y).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := Finset.sum_congr rfl fun y _ =>
      congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

/-- Ranked neighbors in `T`, for an arbitrary ambient rank function. -/
def earlier (T : Finset V) (rank : V → ℕ) (x : V) : Finset V :=
  T.filter fun y => G.Adj x y ∧ rank y < rank x

@[simp] theorem mem_earlier {T : Finset V} {rank : V → ℕ} {x y : V} :
    y ∈ earlier G T rank x ↔ y ∈ T ∧ G.Adj x y ∧ rank y < rank x := Finset.mem_filter

theorem earlier_mono {U T : Finset V} (h : U ⊆ T) (rank : V → ℕ) (x : V) :
    earlier G U rank x ⊆ earlier G T rank x := Finset.filter_subset_filter _ h

variable [DecidableEq V]

/-- Vertices of the ambient block, not yet in `U`, that meet threshold `t`. -/
def fringe (W U : Finset V) (t : ℕ) : Finset V :=
  (W \ U).filter fun x => t ≤ degIn G U x

@[simp] theorem mem_fringe {W U : Finset V} {t : ℕ} {x : V} :
    x ∈ fringe G W U t ↔ x ∈ W ∧ x ∉ U ∧ t ≤ degIn G U x := by
  simp [fringe, and_assoc]

theorem fringe_subset (W U : Finset V) (t : ℕ) : fringe G W U t ⊆ W :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

theorem disjoint_fringe (W U : Finset V) (t : ℕ) : Disjoint U (fringe G W U t) :=
  Finset.disjoint_left.mpr fun _ hx hf => ((mem_fringe G).mp hf).2.1 hx

/-- `layer ... 0 = P`; round `i+1` adjoins the fringe at threshold `a (i+1)`. -/
def layer (W P : Finset V) (a : ℕ → ℕ) : ℕ → Finset V
  | 0 => P
  | i + 1 => let U := layer W P a i; U ∪ fringe G W U (a (i + 1))

variable (W P : Finset V) (a : ℕ → ℕ)

/-- The new vertices that *would* be promoted after stopping at `i`. -/
abbrev nextFringe (i : ℕ) : Finset V := fringe G W (layer G W P a i) (a (i + 1))

/-- The late vertices are outside both the basin and the newly eligible fringe. -/
def late (i : ℕ) : Finset V := W \ layer G W P a (i + 1)

local notation "X" => layer G W P a
local notation "B" => nextFringe G W P a
local notation "R" => late G W P a

@[simp] theorem layer_zero : X 0 = P := rfl

theorem layer_succ (i : ℕ) : X (i + 1) = X i ∪ B i := rfl

theorem layer_mono : Monotone X :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

theorem seed_subset (i : ℕ) : P ⊆ X i := layer_mono G W P a (Nat.zero_le i)

theorem layer_subset (hPW : P ⊆ W) (i : ℕ) : X i ⊆ W := by
  induction i with
  | zero => exact hPW
  | succ i ih => exact Finset.union_subset ih (fringe_subset G ..)

theorem late_eq (i : ℕ) : R i = W \ (X i ∪ B i) := rfl

@[simp] theorem mem_late {i : ℕ} {x : V} :
    x ∈ R i ↔ x ∈ W ∧ x ∉ X i ∧ degIn G (X i) x < a (i + 1) := by
  by_cases hw : x ∈ W <;> by_cases hu : x ∈ X i <;> simp [late_eq, hw, hu]

theorem late_degree_lt {i : ℕ} {x : V} (hx : x ∈ R i) :
    degIn G (X i) x < a (i + 1) := ((mem_late G W P a).mp hx).2.2

theorem layer_partition (hPW : P ⊆ W) (i : ℕ) : (X i ∪ B i) ∪ R i = W :=
  Finset.union_sdiff_of_subset (layer_subset G W P a hPW (i + 1))

theorem disjoint_layer_late (i : ℕ) : Disjoint (X i) (R i) :=
  Finset.disjoint_left.mpr fun _ hx hr => ((mem_late G W P a).mp hr).2.1 hx

/-- If *all* the candidate fringes were too large, the layers would grow past `W`.
No positivity assumptions on `H` or `J` are needed. -/
theorem exists_stopping_layer {H J : ℕ} (hPW : P ⊆ W)
    (hroom : W.card < H ^ J * (X 1).card) :
    ∃ i, 1 ≤ i ∧ i ≤ J ∧ (B i).card ≤ H * (X i).card := by
  by_contra! hbad
  have grow (j : ℕ) (hj : j ≤ J) : H ^ j * (X 1).card ≤ (X (j + 1)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := hbad (j + 1) (by omega) hj
      calc
        H ^ (j + 1) * (X 1).card = H * (H ^ j * (X 1).card) := by rw [pow_succ', Nat.mul_assoc]
        _ ≤ H * (X (j + 1)).card := Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ (B (j + 1)).card := hstep.le
        _ ≤ (X (j + 1 + 1)).card := Finset.card_le_card Finset.subset_union_right
  exact (Nat.not_le_of_lt hroom) ((grow J le_rfl).trans
    (Finset.card_le_card (layer_subset G W P a hPW _)))

/-- Bootstrap the size of the first layer. Count incidences from the nonempty seed
into `W`: outside `X₁` a vertex has at most `a 1` seed neighbors, and inside `X₁`
it has at most `P.card`. -/
theorem card_first_layer_ge (Q : Finset V) {d : ℕ} (hP : P.Nonempty) (hPQ : P ⊆ Q)
    (hQW : Q ⊆ W) (hdeg : ∀ p ∈ P, 2 * d ≤ degIn G Q p)
    (hbudget : W.card * a 1 ≤ d * P.card) : d ≤ (X 1).card := by
  have hPW := hPQ.trans hQW
  have hXW := layer_subset G W P a hPW 1
  have hlo : P.card * (2 * d) ≤ ∑ p ∈ P, degIn G W p :=
    P.card_nsmul_le_sum _ _ fun p hp => (hdeg p hp).trans (degIn_mono G hQW p)
  rw [sum_degIn_comm, ← Finset.sum_sdiff hXW] at hlo
  have hout : ∑ v ∈ W \ X 1, degIn G P v ≤ W.card * a 1 := calc
    _ ≤ (W \ X 1).card * a 1 := (W \ X 1).sum_le_card_nsmul _ _ fun v hv =>
      (late_degree_lt G W P a (i := 0) hv).le
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  have hin : ∑ v ∈ X 1, degIn G P v ≤ (X 1).card * P.card :=
    (X 1).sum_le_card_nsmul _ _ fun v _ => degIn_le_card G P v
  have hb := hlo.trans (Nat.add_le_add (hout.trans hbudget) hin)
  rw [show P.card * (2 * d) = d * P.card + d * P.card by ring] at hb
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hb) (Finset.card_pos.mpr hP)

/-- First layer containing `x`, or `i+1` if `x` lies outside layer `i`.
The sentinel makes the finite minimum total, also on exterior vertices. -/
def level (i : ℕ) (x : V) : ℕ :=
  (insert (i + 1) ((Finset.range (i + 1)).filter fun j => x ∈ X j)).min' (Finset.insert_nonempty ..)

local notation "L" => level G W P a

/-- Characterization of the least layer, including the behavior on exterior vertices. -/
theorem level_le_iff {i j : ℕ} (hj : j ≤ i) (x : V) : L i x ≤ j ↔ x ∈ X j := by
  constructor
  · intro h
    have hm : L i x ∈ insert (i + 1) ((Finset.range (i + 1)).filter fun n => x ∈ X n) :=
      Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hf
    · omega
    · exact layer_mono G W P a h (Finset.mem_filter.mp hf).2
  · intro hx
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩))

theorem level_le {i : ℕ} {x : V} (hx : x ∈ X i) : L i x ≤ i :=
  (level_le_iff G W P a le_rfl x).mpr hx

theorem mem_layer_level {i : ℕ} {x : V} (hx : x ∈ X i) : x ∈ X (L i x) :=
  (level_le_iff G W P a (level_le G W P a hx) x).mp le_rfl

@[simp] theorem level_eq_zero_iff (i : ℕ) (x : V) : L i x = 0 ↔ x ∈ P := by
  simpa using level_le_iff G W P a (Nat.zero_le i) x

theorem earlier_inter_of_subset {U T : Finset V} (h : U ⊆ T) (rank : V → ℕ) (x : V) :
    earlier G T rank x ∩ U = earlier G U rank x := by
  rw [earlier, Finset.filter_inter, Finset.inter_eq_right.mpr h, earlier]

/-- At its first appearance a nonseed has at least its own threshold's worth of
neighbors of strictly smaller level; this is stronger than a uniform supply bound. -/
theorem threshold_le_card_earlier {i : ℕ} {x : V} (hx : x ∈ X i) (hP : x ∉ P) :
    a (L i x) ≤ (earlier G (X i) (L i) x).card := by
  have hpos : L i x ≠ 0 := fun h => hP ((level_eq_zero_iff G W P a i x).mp h)
  obtain ⟨m, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hle := level_le G W P a hx
  have hmi : m ≤ i := by omega
  have hnew := mem_layer_level G W P a hx
  rw [he] at hnew
  have hold : x ∉ X m := fun h => by
    have := (level_le_iff G W P a hmi x).mpr h
    omega
  have hf : x ∈ B m := (Finset.mem_union.mp hnew).resolve_left hold
  calc
    a (L i x) = a (m + 1) := congrArg a he
    _ ≤ degIn G (X m) x := ((mem_fringe G).mp hf).2.2
    _ ≤ (earlier G (X i) (L i) x).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hym, hxy⟩ := Finset.mem_filter.mp hy
      have hyl := (level_le_iff G W P a hmi y).mpr hym
      exact (mem_earlier G).mpr ⟨layer_mono G W P a hmi hym, hxy, by omega⟩

/-- A lower threshold up to the chosen stopping index gives a uniform supply. -/
theorem le_card_earlier {i s : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ i → s ≤ a j)
    {x : V} (hx : x ∈ X i) (hP : x ∉ P) : s ≤ (earlier G (X i) (L i) x).card :=
  (ha _ (Nat.one_le_iff_ne_zero.mpr fun h => hP ((level_eq_zero_iff G W P a i x).mp h))
    (level_le G W P a hx)).trans (threshold_le_card_earlier G W P a hx hP)

/-- A small set with a descending supply for *all* nonseed clients, including
vertices that are themselves in the reserve or are later marked exceptional. -/
structure Reserve (i k b r : ℕ) (Z : Finset V) : Prop where
  subset_layer : Z ⊆ X i
  card_le : Z.card ≤ 2 * k * b * r
  hits : ∀ x ∈ X i, x ∉ P → k ≤ (earlier G Z (L i) x).card

/-- Sample a single set simultaneously hitting every nonseed's smaller-rank
neighbors. All numerical choices may be made *after* choosing `i`. -/
theorem exists_reserve_pow (i : ℕ) {s k b r : ℕ} (hs : 0 < s) (hk : 2 * k ≤ s)
    (ha : ∀ j, 1 ≤ j → j ≤ i → s ≤ a j) (hb : (X i).card ≤ s * b)
    (hr : (X i).card < 2 ^ r) : ∃ Z, Reserve G W P a i k b r Z := by
  obtain ⟨Z, hZ, hcard, hhit⟩ := exists_multitransversal_pow (X i) (X i \ P)
    (earlier G (X i) (L i)) hs hk hb ((Finset.card_le_card Finset.sdiff_subset).trans_lt hr)
    (fun x _ => Finset.filter_subset _ _)
    (fun x hx => le_card_earlier G W P a ha (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
  refine ⟨Z, hZ, hcard, fun x hx hP => ?_⟩
  rw [← earlier_inter_of_subset G hZ]
  exact hhit x (Finset.mem_sdiff.mpr ⟨hx, hP⟩)

/-- Same reserve with the natural ceiling and binary logarithm choices. -/
theorem exists_reserve (i : ℕ) {s k : ℕ} (hs : 0 < s) (hk : 2 * k ≤ s)
    (ha : ∀ j, 1 ≤ j → j ≤ i → s ≤ a j) :
    ∃ Z, Reserve G W P a i k ((X i).card ⌈/⌉ s) (Nat.log2 (X i).card + 1) Z :=
  exists_reserve_pow G W P a i hs hk ha ((ceilDiv_le_iff_le_mul hs).mp le_rfl) Nat.lt_log2_self

/-- Basin vertices with too many neighbors in the *late* remainder. -/
def hot (i S : ℕ) : Finset V := (X i).filter fun x => S < degIn G (R i) x

@[simp] theorem mem_hot {i S : ℕ} {x : V} :
    x ∈ hot G W P a i S ↔ x ∈ X i ∧ S < degIn G (R i) x := Finset.mem_filter

theorem hot_subset (i S : ℕ) : hot G W P a i S ⊆ X i := Finset.filter_subset _ _

/-- Bound on the whole incidence volume, before removing any marked endpoints. -/
theorem cross_volume_le (i : ℕ) :
    ∑ y ∈ R i, degIn G (X i) y ≤ (R i).card * a (i + 1) :=
  (R i).sum_le_card_nsmul _ _ fun _ hy => (late_degree_lt G W P a hy).le

/-- The strict cutoff in `hot` actually pays `S+1` for each hot vertex. -/
theorem hot_mul_succ_le (i S : ℕ) :
    (hot G W P a i S).card * (S + 1) ≤ (R i).card * a (i + 1) := calc
  _ ≤ ∑ x ∈ hot G W P a i S, degIn G (R i) x :=
    (hot G W P a i S).card_nsmul_le_sum _ _ fun _ hx => ((mem_hot G W P a).mp hx).2
  _ ≤ ∑ x ∈ X i, degIn G (R i) x := Finset.sum_le_sum_of_subset (hot_subset G W P a i S)
  _ = ∑ y ∈ R i, degIn G (X i) y := sum_degIn_comm G _ _
  _ ≤ _ := cross_volume_le G W P a i

theorem hot_bound (i S : ℕ) : (hot G W P a i S).card * S ≤ a (i + 1) * W.card := calc
  _ ≤ (hot G W P a i S).card * (S + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  _ ≤ (R i).card * a (i + 1) := hot_mul_succ_le G W P a i S
  _ ≤ W.card * a (i + 1) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  _ = _ := Nat.mul_comm ..

/-- Default marked endpoints inside the basin. Marking is not deletion from the
routing graph: seeds, sampled gateways and hot clients may still be used as relays. -/
def marked (i : ℕ) (Z : Finset V) (S : ℕ) : Finset V := P ∪ Z ∪ hot G W P a i S

section Marking
variable {G W P a} {i k b r : ℕ} {Z : Finset V}

theorem Reserve.marked_subset (h : Reserve G W P a i k b r Z) (S : ℕ) :
    marked G W P a i Z S ⊆ X i :=
  Finset.union_subset (Finset.union_subset (seed_subset G W P a i) h.subset_layer)
    (hot_subset G W P a i S)

theorem Reserve.marked_card_le (h : Reserve G W P a i k b r Z) (S : ℕ) :
    (marked G W P a i Z S).card ≤ P.card + 2 * k * b * r + (R i).card * a (i + 1) / (S + 1) := by
  have hm := (Finset.card_union_le (P ∪ Z) (hot G W P a i S)).trans
    (Nat.add_le_add_right (Finset.card_union_le P Z) _)
  exact hm.trans (Nat.add_le_add (Nat.add_le_add_left h.card_le _)
    ((Nat.le_div_iff_mul_le (Nat.zero_lt_succ S)).mpr (hot_mul_succ_le G W P a i S)))

/-- In particular the quota holds in `P ∪ Z`, or in a larger retained relay set. -/
theorem Reserve.hits_superset (h : Reserve G W P a i k b r Z) {T : Finset V} (hZT : Z ⊆ T)
    {x : V} (hx : x ∈ X i) (hP : x ∉ P) : k ≤ (earlier G T (L i) x).card :=
  (h.hits x hx hP).trans (Finset.card_le_card (earlier_mono G hZT _ _))

/-- A genuinely forbidden set (as opposed to marked endpoints that still relay)
can cost at most one supply vertex per member. `F` may depend on the client `x`. -/
theorem Reserve.hits_avoiding (h : Reserve G W P a i k b r Z) {T : Finset V} (hZT : Z ⊆ T)
    {x : V} (hx : x ∈ X i) (hP : x ∉ P) (F : Finset V) :
    k - F.card ≤ (earlier G (T \ F) (L i) x).card := by
  have he : earlier G T (L i) x \ F = earlier G (T \ F) (L i) x := by
    ext y
    simp only [Finset.mem_sdiff, mem_earlier]
    tauto
  rw [← he, Nat.sub_le_iff_le_add]
  exact (h.hits_superset hZT hx hP).trans Finset.card_le_card_sdiff_add_card

/-- Mark any superset `E` of the hot clients as unusable *endpoints*, and pass to
any subset `U` of the late rows. The remaining incidence matrix has bounded rows
and columns. All nonseed clients, **including those in `E`**, retain the full
quota in `Z`; in particular landing on a marked relay never invalidates descent. -/
theorem Reserve.post_error (h : Reserve G W P a i k b r Z) {S : ℕ} {E U : Finset V}
    (hhot : hot G W P a i S ⊆ E) (hU : U ⊆ R i) :
    (∀ y ∈ U, degIn G (X i \ E) y < a (i + 1)) ∧
    (∀ x ∈ X i \ E, degIn G U x ≤ S) ∧
    (∀ x ∈ X i, x ∉ P → k ≤ (earlier G Z (L i) x).card) := by
  refine ⟨fun y hy => (degIn_mono G Finset.sdiff_subset y).trans_lt
    (late_degree_lt G W P a (hU hy)), ?_, h.hits⟩
  intro x hx
  obtain ⟨hxX, hxE⟩ := Finset.mem_sdiff.mp hx
  apply (degIn_mono G hU x).trans
  exact Nat.le_of_not_gt fun hgt => hxE (hhot ((mem_hot G W P a).mpr ⟨hxX, hgt⟩))

end Marking

/-- Ready-to-use specification at a good stopping index. The reserve parameters
and exterior cutoff are *not* fixed before stopping. -/
structure BasinAt (d H J i : ℕ) : Prop where
  one_le : 1 ≤ i
  le_max : i ≤ J
  subset_block : X i ⊆ W
  large : d ≤ (X i).card
  fringe_small : (B i).card ≤ H * (X i).card
  partition : (X i ∪ B i) ∪ R i = W
  late_lt : ∀ y ∈ R i, degIn G (X i) y < a (i + 1)
  hot_small : ∀ S, (hot G W P a i S).card * S ≤ a (i + 1) * W.card
  rank_spec : ∀ j ≤ i, ∀ x, L i x ≤ j ↔ x ∈ X j
  supply : ∀ x ∈ X i, x ∉ P → a (L i x) ≤ (earlier G (X i) (L i) x).card
  reserve : ∀ {s k b r : ℕ}, 0 < s → 2 * k ≤ s → (∀ j, 1 ≤ j → j ≤ i → s ≤ a j) →
    (X i).card ≤ s * b → (X i).card < 2 ^ r → ∃ Z, Reserve G W P a i k b r Z

/-- Package the stopping, rank, hot and relay conclusions from a first-layer bound. -/
theorem exists_basin_of_first {d H J : ℕ} (hPW : P ⊆ W) (hfirst : d ≤ (X 1).card)
    (hroom : W.card < H ^ J * (X 1).card) : ∃ i, BasinAt G W P a d H J i := by
  obtain ⟨i, hpos, hle, hB⟩ := exists_stopping_layer G W P a hPW hroom
  exact ⟨i, {
    one_le := hpos, le_max := hle, subset_block := layer_subset G W P a hPW i,
    large := hfirst.trans (Finset.card_le_card (layer_mono G W P a hpos)), fringe_small := hB,
    partition := layer_partition G W P a hPW i, late_lt := fun _ => late_degree_lt G W P a,
    hot_small := hot_bound G W P a i, rank_spec := fun _ => level_le_iff G W P a,
    supply := fun _ => threshold_le_card_earlier G W P a, reserve := exists_reserve_pow G W P a i }⟩

/-- The full basin API from a nonempty seed in a dense set `Q`. -/
theorem exists_basin (Q : Finset V) {d H J : ℕ} (hP : P.Nonempty) (hPQ : P ⊆ Q)
    (hQW : Q ⊆ W) (hdeg : ∀ p ∈ P, 2 * d ≤ degIn G Q p)
    (hbudget : W.card * a 1 ≤ d * P.card) (hroom : W.card < H ^ J * d) :
    ∃ i, BasinAt G W P a d H J i := by
  have hfirst := card_first_layer_ge G W P a Q hP hPQ hQW hdeg hbudget
  exact exists_basin_of_first G W P a (hPQ.trans hQW) hfirst
    (hroom.trans_le (Nat.mul_le_mul_left _ hfirst))

end Erdos184.Router.Client
