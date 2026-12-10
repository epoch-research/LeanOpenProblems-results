import Submission.HereditaryCut3

/-! # Integer finite rank-link diagram for marked planar lines

For each site we order all its incident selected lines by slope. In the two
rank coordinates the preceding/succeeding lines give (partially defined)
inverse links with uniformly bounded *total* displacement, including exact
endpoint and long-link budgets. These are finite input estimates, not a
stationary limit theorem. -/
namespace Erdos101.HereditaryCut
namespace Links
open Finset
noncomputable section

/-- Write all lines through the pivot using their actual real slope. -/
def ray (p : P) (t : ℝ) : L := (t, p.2-t*p.1)
@[simp] theorem ray_on (p : P) (t : ℝ) : On p (ray p t) := by
  dsimp [On,val,ray]; ring
@[simp] theorem ray_slope (p : P) (t : ℝ) : (ray p t).1 = t := rfl
theorem eq_ray {p : P} {e : L} (he : On p e) : ray p e.1 = e := by
  apply Prod.ext (show (ray p e.1).1 = e.1 from rfl); dsimp [On,val] at he; dsimp [ray]; linarith only [he]

def times (M : Finset L) (p : P) : Finset ℝ := (linesAt M p).image Prod.fst

/-- A clamped enumeration: for `i ≥ length`, repeat the last slope. This
makes the length estimate telescope globally with no final-index conventions. -/
def timeAt (M : Finset L) (p : P) (i : ℕ) : ℝ :=
  if h : 0 < (times M p).card then (times M p).orderEmbOfFin rfl
    ⟨min i ((times M p).card - 1), lt_of_le_of_lt (min_le_right ..) (by omega)⟩ else 0

def atLine (M : Finset L) (p : P) (i : ℕ) : L := ray p (timeAt M p i)

private lemma time_eq {M : Finset L} {p : P} {i : ℕ} (h : i < (times M p).card) :
    timeAt M p i = (times M p).orderEmbOfFin rfl ⟨i,h⟩ := by
  simp [timeAt, show 0 < (times M p).card by omega, min_eq_left (show i ≤ (times M p).card - 1 by omega)]

theorem time_mono (M : Finset L) (p : P) : Monotone (timeAt M p) := by
  intro a b h
  by_cases hc : 0 < (times M p).card
  · simp only [timeAt,dif_pos hc]
    apply (times M p).orderEmbOfFin rfl |>.monotone
    exact min_le_min_right _ h
  · simp [timeAt,hc]

theorem time_lt {M : Finset L} {p : P} {i j : ℕ} (hi : i < j) (hj : j < (times M p).card) :
    timeAt M p i < timeAt M p j := by
  rw [time_eq (hi.trans hj), time_eq hj]
  exact (times M p).orderEmbOfFin rfl |>.strictMono hi

theorem enumerates {M : Finset L} {p : P} {e : L} (he : e ∈ M) (hp : On p e) :
    ∃! i : Fin (times M p).card, atLine M p i = e := by
  classical
  have hh : e.1 ∈ times M p := mem_image.mpr ⟨e, mem_filter.mpr ⟨he,hp⟩,rfl⟩
  let i := ((times M p).orderIsoOfFin rfl).symm ⟨e.1,hh⟩
  have ht : timeAt M p i = e.1 := by
    rw [time_eq i.isLt]
    exact congrArg Subtype.val (((times M p).orderIsoOfFin rfl).apply_symm_apply _)
  refine ⟨i, ?_,?_⟩
  · change ray p (timeAt M p i) = e; rw [ht,eq_ray hp]
  intro j hj
  have h' : timeAt M p j = timeAt M p i := by rw [ht]; exact congrArg Prod.fst hj
  rw [time_eq j.isLt, time_eq i.isLt] at h'
  exact ((times M p).orderEmbOfFin rfl).injective h'

theorem time_mem {M : Finset L} {p : P} {i : ℕ} (hi : i < (times M p).card) : atLine M p i ∈ M := by
  classical
  rw [atLine,time_eq hi]
  obtain ⟨e,he,hs⟩ := mem_image.mp ((times M p).orderEmbOfFin_mem rfl ⟨i,hi⟩)
  obtain ⟨he,hp⟩ := mem_filter.mp he
  rw [← hs,eq_ray hp]; exact he

private theorem tick_mono (S : Finset P) (p : P) : Monotone (fun t => clock S p (ray p t)) := by
  classical
  intro a b hab; apply card_le_card; intro q hq
  change q ∈ marked S p (ray p a) at hq
  obtain ⟨hq,hv⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq,?_⟩
  split_ifs at hv ⊢ with hc
  · have hg := hv; dsimp [val,ray] at hg ⊢
    nlinarith only [hg,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc.le)]
  · have hg := hv; dsimp [val,ray] at hg ⊢
    nlinarith only [hg,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_of_not_gt hc))]

/-- For a rank sector strictly on the right (respectively left), ranks of
successive marked lines meeting that sector strictly increase (resp. decrease).
This holds even if other sectors give ties or complete reversals. -/
theorem strict_right (A : Finset P) {p : P} (hp : ∀ x ∈ A, p.1 < x.1) {a b : ℝ}
    (h : a < b) (hit : hits A (ray p b)) : rank A (ray p a) < rank A (ray p b) := by
  classical
  have hg (x : P) (hx : x ∈ A) : val (ray p a) x.1 < val (ray p b) x.1 := by
    dsimp [val,ray]; nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr (hp x hx))]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨fun x hx => (mem_filter.mp hx).elim (fun hx hl => mem_filter.mpr ⟨hx, hl.trans (hg x hx).le⟩),?_⟩
  intro he
  obtain ⟨x,hx,hon⟩ := hit
  have hm : x ∈ below A (ray p b) := mem_filter.mpr ⟨hx,hon.le⟩
  have hl := (mem_filter.mp (he ▸ hm : x ∈ below A (ray p a))).2
  exact (hg x hx).not_ge (hon ▸ hl)

theorem strict_left (A : Finset P) {p : P} (hp : ∀ x ∈ A, x.1 < p.1) {a b : ℝ}
    (h : a < b) (hit : hits A (ray p a)) : rank A (ray p b) < rank A (ray p a) := by
  classical
  have hg (x : P) (hx : x ∈ A) : val (ray p b) x.1 < val (ray p a) x.1 := by
    dsimp [val,ray]; nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr (hp x hx))]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨fun x hx => (mem_filter.mp hx).elim (fun hx hl => mem_filter.mpr ⟨hx, hl.trans (hg x hx).le⟩),?_⟩
  intro he
  obtain ⟨x,hx,hon⟩ := hit
  have hm : x ∈ below A (ray p a) := mem_filter.mpr ⟨hx,hon.le⟩
  have hl := (mem_filter.mp (he ▸ hm : x ∈ below A (ray p b))).2
  exact (hg x hx).not_ge (hon ▸ hl)

/-- The index of an incident mark in its row's slope order. -/
def pos {M : Finset L} {p : P} {e : L} (he : e ∈ M) (hp : On p e) : Fin (times M p).card :=
  (enumerates he hp).choose

theorem pos_spec {M : Finset L} {p : P} {e : L} (he : e ∈ M) (hp : On p e) :
    atLine M p (pos he hp) = e := (enumerates he hp).choose_spec.1

theorem pos_unique {M : Finset L} {p : P} {e : L} (he : e ∈ M) (hp : On p e)
    (j : Fin (times M p).card) (hj : atLine M p j = e) : j = pos he hp :=
  (enumerates he hp).choose_spec.2 j hj

/-- `none` is returned off the row or after its last event. -/
def next (M : Finset L) (p : P) (e : L) : Option L := by
  classical exact if h : e ∈ M ∧ On p e then
    if (pos h.1 h.2).val+1 < (times M p).card then some (atLine M p ((pos h.1 h.2).val+1)) else none else none

/-- `none` is returned off the row or before its first event. -/
def prev (M : Finset L) (p : P) (e : L) : Option L := by
  classical exact if h : e ∈ M ∧ On p e then
    if 0 < (pos h.1 h.2).val then some (atLine M p ((pos h.1 h.2).val-1)) else none else none

@[simp] theorem next_at {M : Finset L} {p : P} {i : ℕ} (hi : i < (times M p).card) :
    next M p (atLine M p i) = if i+1 < (times M p).card then some (atLine M p (i+1)) else none := by
  classical
  have hh : atLine M p i ∈ M ∧ On p (atLine M p i) := ⟨time_mem hi, ray_on ..⟩
  have hp := pos_unique hh.1 hh.2 ⟨i,hi⟩ rfl
  simp only [next,dif_pos hh,← hp]

@[simp] theorem prev_at {M : Finset L} {p : P} {i : ℕ} (hi : i < (times M p).card) :
    prev M p (atLine M p i) = if 0 < i then some (atLine M p (i-1)) else none := by
  classical
  have hh : atLine M p i ∈ M ∧ On p (atLine M p i) := ⟨time_mem hi, ray_on ..⟩
  have hp := pos_unique hh.1 hh.2 ⟨i,hi⟩ rfl
  simp only [prev,dif_pos hh,← hp]

theorem reciprocal {M : Finset L} {p : P} {e f : L} :
    next M p e = some f ↔ prev M p f = some e := by
  classical
  constructor
  · intro hn
    unfold next at hn
    split_ifs at hn with h h'
    rw [← Option.some_inj.mp hn, prev_at h']
    simp [pos_spec]
  · intro hn
    unfold prev at hn
    split_ifs at hn with h h'
    let j := pos h.1 h.2
    have hp : j.val-1 < (times M p).card := (Nat.sub_le ..).trans_lt j.isLt
    rw [← Option.some_inj.mp hn, next_at hp]
    have hj : j.val - 1 + 1 = j.val := by dsimp only [j]; omega
    change (if j.val-1+1 < (times M p).card then some (atLine M p (j.val-1+1)) else none) = _
    rw [hj,if_pos j.isLt,pos_spec]

/-- Finite identification of all events through a given pivot with its
slope-order catalog, allowing conversion of incidence expectations to sums. -/
theorem sum_row {M : Finset L} {p : P} (f : L → ℕ) :
    ∑ e ∈ linesAt M p, f e = ∑ i ∈ range (times M p).card, f (atLine M p i) := by
  classical
  apply sum_bij' (fun e he => (pos (mem_filter.mp he).1 (mem_filter.mp he).2).val)
    (fun i _ => atLine M p i)
  case hi => intro _ _; exact mem_range.mpr (Fin.isLt _)
  case hj => intro i hi; exact mem_filter.mpr ⟨time_mem (mem_range.mp hi), ray_on ..⟩
  case left_neg => intro e he; exact pos_spec ..
  case right_neg =>
    intro i hi
    exact congrArg Fin.val (pos_unique _ _ ⟨i,mem_range.mp hi⟩ rfl).symm
  case h => intro e he; rw [pos_spec]

/-- L¹ distance in the two rank labels. -/
def jump (A C : Finset P) (e f : L) : ℕ :=
  (rank A e).dist (rank A f) + (rank C e).dist (rank C f)

def nextCost (M : Finset L) (A C : Finset P) (p : P) (e : L) :=
  (next M p e).elim 0 (jump A C e)

private theorem dist_tick {S A : Finset P} (hA : A ⊆ S) (p : P) {a b : ℝ} (h : a ≤ b) :
    (rank A (ray p a)).dist (rank A (ray p b)) ≤ clock S p (ray p b) - clock S p (ray p a) := by
  obtain ⟨h1,h2⟩ := clock_budget hA (ray_on p a) (ray_on p b) h
  unfold Nat.dist; omega

/-- One vertex supplies at most `2n` total L¹ successor-jump cost,
irrespective of its degree (and counting only the chosen marked lines). -/
theorem row_budget (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L) (p : P) :
    ∑ e ∈ linesAt M p, nextCost M A C p e ≤ 2*S.card := by
  classical
  rw [sum_row]
  let T (i : ℕ) := clock S p (atLine M p i)
  have ht : Monotone T := (tick_mono S p).comp (time_mono M p)
  have hs (i : ℕ) (hi : i ∈ range (times M p).card) :
      nextCost M A C p (atLine M p i) ≤ 2 * (T (i+1) - T i) := by
    rw [nextCost, next_at (mem_range.mp hi)]
    split_ifs
    · change _ + _ ≤ 2*(T (i+1)-T i)
      have t := time_mono M p (show i ≤ i+1 by omega)
      have s1 := dist_tick hA p t
      have s2 := dist_tick hC p t
      change (rank A (ray p _)).dist _ + (rank C (ray p _)).dist _ ≤ _
      dsimp only [T,atLine]; omega
    · exact Nat.zero_le _
  apply (sum_le_sum hs).trans
  rw [← mul_sum, sum_range_tsub ht]
  exact Nat.mul_le_mul_left 2 ((Nat.sub_le ..).trans (show T _ ≤ S.card from card_filter_le ..))

/-- Summing the costs of ALL outgoing slot links counts each point-row once,
not once per event pair. The cost per occupied rank-array cell is thus tight. -/
theorem total_budget (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L) :
    ∑ p ∈ S, ∑ e ∈ linesAt M p, nextCost M A C p e ≤ 2*S.card^2 := by
  calc
    _ ≤ ∑ _p ∈ S, 2*S.card := sum_le_sum (fun p _ => row_budget S A C hA hC M p)
    _ = _ := by simp [pow_two]; ring

/-- Each row has at most one absent predecessor and one absent successor. -/
theorem ends (M : Finset L) (p : P) :
    ((linesAt M p).filter (fun e => next M p e = none)).card ≤ 1 ∧
    ((linesAt M p).filter (fun e => prev M p e = none)).card ≤ 1 := by
  classical
  constructor <;> apply card_le_one.mpr <;> intro x hx y hy <;>
    obtain ⟨hx,hnx⟩ := mem_filter.mp hx <;> obtain ⟨hy,hny⟩ := mem_filter.mp hy <;>
    obtain ⟨hx,hpx⟩ := mem_filter.mp hx <;> obtain ⟨hy,hpy⟩ := mem_filter.mp hy <;>
    let i := pos hx hpx <;> let j := pos hy hpy
  · rw [← pos_spec hx hpx, next_at i.isLt] at hnx
    rw [← pos_spec hy hpy, next_at j.isLt] at hny
    have hi : ¬ i.val + 1 < (times M p).card := by intro hi; simp [hi,i] at hnx
    have hj : ¬ j.val + 1 < (times M p).card := by intro hj; simp [hj,j] at hny
    have eq : i.val = j.val := by have := i.isLt; have := j.isLt; omega
    exact (pos_spec hx hpx).symm.trans (by change atLine M p i = y; rw [eq,pos_spec])
  · rw [← pos_spec hx hpx, prev_at i.isLt] at hnx
    rw [← pos_spec hy hpy, prev_at j.isLt] at hny
    have hi : ¬ 0 < i.val := by intro hi; simp [hi,i] at hnx
    have hj : ¬ 0 < j.val := by intro hj; simp [hj,j] at hny
    have eq : i.val = j.val := by omega
    exact (pos_spec hx hpx).symm.trans (by change atLine M p i = y; rw [eq,pos_spec])

/-- Markov's inequality in the exact form needed for truncating very long
successor links in the finite square arrays. -/
theorem long_bound (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L) (K : ℕ) :
    K * (∑ p ∈ S, ((linesAt M p).filter (fun e => K < nextCost M A C p e)).card) ≤ 2*S.card^2 := by
  classical
  apply le_trans _ (total_budget S A C hA hC M)
  rw [mul_sum]; apply sum_le_sum; intro p _
  calc
    _ = ∑ _e ∈ (linesAt M p).filter (fun e => K < nextCost M A C p e), K := by simp [Nat.mul_comm]
    _ = ∑ e ∈ linesAt M p, if K < nextCost M A C p e then K else 0 := sum_filter ..
    _ ≤ _ := by apply sum_le_sum; intro e _; split_ifs with h <;> omega

/-- Exact joint bound on the two endpoint failure counts over all rows. -/
theorem endpoint_budget (S : Finset P) (M : Finset L) :
    ∑ p ∈ S, (((linesAt M p).filter (fun e => next M p e = none)).card +
      ((linesAt M p).filter (fun e => prev M p e = none)).card) ≤ 2*S.card := by
  calc
    _ ≤ ∑ _p ∈ S, 2 := sum_le_sum (fun p _ => Nat.add_le_add (ends M p).1 (ends M p).2)
    _ = _ := by simp [Nat.mul_comm]

def prevCost (M : Finset L) (A C : Finset P) (p : P) (e : L) :=
  (prev M p e).elim 0 (jump A C e)

private lemma some_mem_next {M : Finset L} {p : P} {e f : L} (h : next M p e = some f) :
    f ∈ linesAt M p := by
  classical
  unfold next at h; split_ifs at h with h1 h2
  rw [← Option.some_inj.mp h]; exact mem_filter.mpr ⟨time_mem h2,ray_on ..⟩

private lemma some_mem_prev {M : Finset L} {p : P} {e f : L} (h : prev M p e = some f) :
    f ∈ linesAt M p := by
  classical
  unfold prev at h; split_ifs at h with h1 h2
  rw [← Option.some_inj.mp h]
  exact mem_filter.mpr ⟨time_mem ((Nat.sub_le ..).trans_lt (pos h1.1 h1.2).isLt),ray_on ..⟩

private theorem opt_sum (T : Finset L) (f : L → ℕ) (o : Option L)
    (h : ∀ x, o = some x → x ∈ T) :
    o.elim 0 f = ∑ x ∈ T, if o = some x then f x else 0 := by
  classical
  cases o with
  | none => simp
  | some x => simp [h x rfl, eq_comm (a:=x)]

/-- Mass transport already holds on every finite row, including first/last
vertices, for the symmetric rank-offset length. -/
theorem reverse_cost (M : Finset L) (A C : Finset P) (p : P) :
    ∑ e ∈ linesAt M p, prevCost M A C p e = ∑ e ∈ linesAt M p, nextCost M A C p e := by
  classical
  have h1 (e : L) : prevCost M A C p e = ∑ f ∈ linesAt M p, if prev M p e = some f then jump A C e f else 0 :=
    opt_sum _ _ _ (fun _ => some_mem_prev)
  have h2 (e : L) : nextCost M A C p e = ∑ f ∈ linesAt M p, if next M p e = some f then jump A C e f else 0 :=
    opt_sum _ _ _ (fun _ => some_mem_next)
  simp_rw [h1,h2]; rw [sum_comm]
  apply sum_congr rfl; intro e _; apply sum_congr rfl; intro f _
  by_cases h : next M p e = some f
  · simp [h,reciprocal.mp h,jump,Nat.dist_comm]
  · simp [h,show prev M p f ≠ some e from fun he => h (reciprocal.mpr he)]

/-- Cost mean for both incoming and outgoing references in one periodized
rank array. Divide by `(n+1)^2` to obtain a uniform first-moment bound. -/
theorem double_budget (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L) :
    ∑ p ∈ S, ∑ e ∈ linesAt M p, (nextCost M A C p e + prevCost M A C p e) ≤ 4*S.card^2 := by
  simp_rw [sum_add_distrib,reverse_cost]
  have h := total_budget S A C hA hC M; omega

/-- The finite rank diagram has an injective occupancy mask on the actual
two-dimensional period torus, with no wrapping collisions. -/
abbrev Board (n : ℕ) := ZMod (n+1) × ZMod (n+1)

def cell (n : ℕ) (A C : Finset P) (e : L) : Board n := (rank A e,rank C e)

theorem cell_inj (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L)
    (sep : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1) (meet : ∀ e ∈ M, hits A e ∧ hits C e) :
    Set.InjOn (cell S.card A C) ↑M := by
  intro e he f hf h
  have ha (e) : rank A e < S.card+1 := Nat.lt_succ_of_le ((card_filter_le A _).trans (card_le_card hA))
  have hc (e) : rank C e < S.card+1 := Nat.lt_succ_of_le ((card_filter_le C _).trans (card_le_card hC))
  have h1 := congrArg (fun z : Board S.card => z.1.val) h
  have h2 := congrArg (fun z : Board S.card => z.2.val) h
  simp only [cell,ZMod.val_natCast_of_lt (ha e),ZMod.val_natCast_of_lt (ha f)] at h1
  simp only [cell,ZMod.val_natCast_of_lt (hc e),ZMod.val_natCast_of_lt (hc f)] at h2
  exact ranks_inj sep (meet e he).1 (meet f hf).1 (meet e he).2 (meet f hf).2 h1 h2

def offset (A C : Finset P) (e f : L) : ℤ × ℤ :=
  ((rank A f:ℤ) - rank A e, (rank C f:ℤ) - rank C e)

/-- Signed, non-periodic displacement reanchors the reference onto the
correct target, modulo the period of the finite array. -/
theorem add_offset (n : ℕ) (A C : Finset P) (e f : L) :
    cell n A C e + (((offset A C e f).1 : ZMod (n+1)),((offset A C e f).2 : ZMod (n+1))) = cell n A C f := by
  ext <;> simp [cell,offset]

/-- Actual occupancy/readout on a torus. Empty cells supply no marks. -/
def read (n : ℕ) (A C : Finset P) (M : Finset L) (z : Board n) : Option L := by
  classical exact if h : ∃ e ∈ M, cell n A C e = z then some h.choose else none

theorem read_spec {n : ℕ} {A C : Finset P} {M : Finset L}
    (hinj : Set.InjOn (cell n A C) ↑M) {z : Board n} {e : L} :
    read n A C M z = some e ↔ e ∈ M ∧ cell n A C e = z := by
  classical
  constructor
  · intro h; unfold read at h; split_ifs at h with he
    rw [← Option.some_inj.mp h]; exact he.choose_spec
  · rintro ⟨he,hz⟩
    have hh : ∃ f ∈ M, cell n A C f = z := ⟨e,he,hz⟩
    rw [read,dif_pos hh]; congr 1
    exact hinj hh.choose_spec.1 he (hh.choose_spec.2.trans hz.symm)

/-- Exact conversion of any statistic of occupied cells to the finite
prelimit catalog of original events. -/
theorem read_sum {n : ℕ} {A C : Finset P} {M : Finset L}
    (hinj : Set.InjOn (cell n A C) ↑M) (g : L → ℕ) :
    ∑ z : Board n, (read n A C M z).elim 0 g = ∑ e ∈ M, g e := by
  classical
  let Z := M.image (cell n A C)
  have e0 : ∀ z ∈ (univ:Finset (Board n)), z ∉ Z → (read n A C M z).elim 0 g = 0 := by
    intro z _ hz
    cases he : read n A C M z with
    | none => rfl
    | some e => obtain ⟨hem,hez⟩ := (read_spec hinj).mp he; exact (hz (mem_image.mpr ⟨e,hem,hez⟩)).elim
  rw [← sum_subset (subset_univ Z) e0, sum_image hinj]
  apply sum_congr rfl; intro e he
  rw [(read_spec hinj).mpr ⟨he,rfl⟩]; rfl

/-- Double-count any nonnegative site cost when the indicated role always
selects a true point of the corresponding marked line. This holds *exactly*
at each finite window size. -/
theorem by_rows {S A C : Finset P} {M : Finset L} (hinj : Set.InjOn (cell S.card A C) ↑M)
    (site : L → P) (pick : ∀ e ∈ M, site e ∈ S ∧ On (site e) e) (w : P → L → ℕ) :
    ∑ z : Board S.card, (read S.card A C M z).elim 0 (fun e => w (site e) e) ≤
      ∑ p ∈ S, ∑ e ∈ linesAt M p, w p e := by
  classical
  rw [read_sum hinj]
  simp_rw [linesAt, sum_filter]; rw [sum_comm]
  apply sum_le_sum; intro e he
  have h := single_le_sum (f:=fun p => if On p e then w p e else 0) (s:=S)
    (fun p _ => Nat.zero_le _) (pick e he).1
  simpa [ (pick e he).2 ] using h

def ref (incoming : Bool) (n : ℕ) (A C : Finset P) (M : Finset L)
    (site : L → P) (z : Board n) : Option (ℤ × ℤ) := do
  let e ← read n A C M z
  let f ← if incoming then prev M (site e) e else next M (site e) e
  return offset A C e f

def shift {n : ℕ} (z : Board n) (d : ℤ × ℤ) : Board n :=
  z + ((d.1 : ZMod (n+1)),(d.2 : ZMod (n+1)))

/-- The signed link is exactly reciprocal after torus shifting whenever a
reference is present. `uniqueSite` holds for each color role of a four-line
with exactly one occupied vertex of that color. -/
theorem ref_inverse {A C : Finset P} {M : Finset L} {n : ℕ} (hinj : Set.InjOn (cell n A C) ↑M)
    (site : L → P) (uniqueSite : ∀ e ∈ M, ∀ f ∈ M, On (site e) f → site f = site e)
    {z : Board n} {d : ℤ × ℤ} (h : ref false n A C M site z = some d) :
    ref true n A C M site (shift z d) = some (-d) := by
  classical
  cases he : read n A C M z with
  | none => simp [ref,he] at h
  | some e =>
    have ⟨hem,hez⟩ := (read_spec hinj).mp he
    cases hn : next M (site e) e with
    | none => simp [ref,he,hn] at h
    | some f =>
      have hd : offset A C e f = d := by simpa [ref,he,hn] using h
      have hf := mem_filter.mp (some_mem_next hn)
      have hs : shift z d = cell n A C f := by rw [← hez,← hd, shift,add_offset]
      rw [hs]
      have hr : read n A C M (cell n A C f) = some f := (read_spec hinj).mpr ⟨hf.1,rfl⟩
      simp [ref,hr,uniqueSite e hem f hf.1 hf.2,reciprocal.mp hn, ← hd,offset]

/-- Link length in the nonperiodic signed rank displacement. An absent link
has cost zero here; `array_failures` controls its frequency on occupied cells. -/
def size (o : Option (ℤ × ℤ)) : ℕ := o.elim 0 (fun d => d.1.natAbs+d.2.natAbs)

private lemma zd (x y : ℕ) : ((y:ℤ) - (x:ℤ)).natAbs = x.dist y := by
  rcases le_total x y with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_le h,Nat.dist_eq_sub_of_le_right h]

theorem array_lengths (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L)
    (hinj : Set.InjOn (cell S.card A C) ↑M) (site : L → P) (pick : ∀ e ∈ M, site e ∈ S ∧ On (site e) e) :
    ∑ z : Board S.card, (size (ref false S.card A C M site z) + size (ref true S.card A C M site z)) ≤ 4*S.card^2 := by
  classical
  let w (p : P) (e : L) := nextCost M A C p e + prevCost M A C p e
  apply le_trans _ ((by_rows hinj site pick w).trans (double_budget S A C hA hC M))
  apply sum_le_sum; intro z _
  cases he : read S.card A C M z with
  | none => simp [ref,he,size]
  | some e =>
    cases hn : next M (site e) e <;> cases hp : prev M (site e) e <;>
      simp [ref,he,size,hn,hp,w,nextCost,prevCost,jump,offset,zd]

/-- No reference is required at empty cells; among occupied cells the total
number of missing incoming **and** outgoing links is only `2n` per role. -/
theorem array_failures (S A C : Finset P) (M : Finset L) (hinj : Set.InjOn (cell S.card A C) ↑M)
    (site : L → P) (pick : ∀ e ∈ M, site e ∈ S ∧ On (site e) e) :
    ∑ z : Board S.card, (if (read S.card A C M z).isSome then
      (if (ref false S.card A C M site z).isNone then 1 else 0) +
       (if (ref true S.card A C M site z).isNone then 1 else 0) else 0) ≤ 2*S.card := by
  classical
  let w (p : P) (e : L) := (if next M p e = none then 1 else 0)+(if prev M p e = none then 1 else 0)
  have hh := by_rows hinj site pick w
  apply le_trans _ (hh.trans ?_)
  · apply sum_le_sum; intro z _
    cases he : read S.card A C M z with
    | none => simp
    | some e =>
      cases hn : next M (site e) e <;> cases hp : prev M (site e) e <;> simp [he,ref,w,hn,hp]
  · simpa [w,sum_add_distrib] using endpoint_budget S M

end
end Links
end Erdos101.HereditaryCut
