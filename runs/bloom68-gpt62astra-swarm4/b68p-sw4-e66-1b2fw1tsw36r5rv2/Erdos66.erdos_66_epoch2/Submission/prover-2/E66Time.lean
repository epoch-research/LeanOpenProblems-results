import Submission.E66Slow

/-! # Numerical calendar for dyadic promotion and sorting rounds

`e` is a consecutive snapshot ID, **not** a physical site or its dyadic scale.
`round N e`, `slot N e` decode its round and local snapshot; `flat N n u` encodes.
The calendar is computable from numerical input functions. Repeated half-lengths and even
identical layouts can have separate event IDs. `Calendar.era` defaults to event zero
below the first cut; `Calendar.atSite` allows arbitrary data on that finite prefix.
No randomness, layout objects, or representation-function certificate is assumed here.
-/

set_option autoImplicit false
namespace E66Time
open Finset Filter
open scoped Topology

/-- Greatest index with `f i ≤ k`, searching only up to `k`. For strictly increasing
natural `f`, no larger candidate can qualify. Returns 0 on the empty prefix. -/
private def lastLE (f : ℕ → ℕ) (k : ℕ) := Nat.findGreatest (fun i => f i ≤ k) k

private theorem le_lastLE_iff {f : ℕ → ℕ} (hf : StrictMono f) {i k : ℕ} (h : f 0 ≤ k) :
    i ≤ lastLE f k ↔ f i ≤ k := by
  refine ⟨fun hi => (hf.monotone hi).trans ?_, fun hi => Nat.le_findGreatest ((hf.id_le i).trans hi) hi⟩
  exact Nat.findGreatest_spec (P := fun i => f i ≤ k) (Nat.zero_le _) h

private theorem lastLE_mono (f : ℕ → ℕ) : Monotone (lastLE f) :=
  fun _ _ h => Nat.findGreatest_mono (fun _ hi => hi.trans h) h

/-- Number of snapshots strictly before round `n`. -/
def first (N : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, N i

def flat (N : ℕ → ℕ) (n u : ℕ) := first N n + u

def round (N : ℕ → ℕ) := lastLE (first N)

def slot (N : ℕ → ℕ) (e : ℕ) := e - first N (round N e)

@[simp] theorem first_zero (N : ℕ → ℕ) : first N 0 = 0 := by simp [first]
@[simp] theorem first_succ (N : ℕ → ℕ) (n : ℕ) : first N (n+1) = first N n + N n :=
  sum_range_succ ..

theorem first_strictMono {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) : StrictMono (first N) :=
  strictMono_nat_of_lt_succ fun n => by rw [first_succ]; exact Nat.lt_add_of_pos_right (hN n)

theorem le_round_iff {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {n e : ℕ} :
    n ≤ round N e ↔ first N n ≤ e := le_lastLE_iff (first_strictMono hN) (by simp)

theorem round_mono (N : ℕ → ℕ) : Monotone (round N) := lastLE_mono _

theorem round_bounds {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) (e : ℕ) :
    first N (round N e) ≤ e ∧ e < first N (round N e+1) :=
  ⟨(le_round_iff hN).mp le_rfl, lt_of_not_ge (fun h => (Nat.not_succ_le_self _) ((le_round_iff hN).mpr h))⟩

theorem round_flat {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {n u : ℕ} (hu : u < N n) :
    round N (flat N n u) = n := by
  have hlo : n ≤ round N (flat N n u) := (le_round_iff hN).mpr (Nat.le_add_right (first N n) u)
  have hhi : ¬ (n+1 ≤ round N (flat N n u)) := by rw [le_round_iff hN, first_succ, flat]; omega
  omega

theorem slot_flat {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {n u : ℕ} (hu : u < N n) :
    slot N (flat N n u) = u := by rw [slot, round_flat hN hu, flat, Nat.add_sub_cancel_left]

theorem flat_round_slot {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) (e : ℕ) :
    flat N (round N e) (slot N e) = e := Nat.add_sub_of_le (round_bounds hN e).1

theorem slot_lt {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) (e : ℕ) : slot N e < N (round N e) := by
  obtain ⟨h,h'⟩ := round_bounds hN e
  rw [first_succ] at h'; unfold slot; omega

theorem round_tendsto (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) : Tendsto (round N) atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (first N n)).mono fun _ he => (le_round_iff hN).mpr he

/-- `A n u` is a half-length in bits; only its values for `u < N n` matter. -/
structure Calendar where
  N : ℕ → ℕ
  L : ℕ → ℕ
  A : ℕ → ℕ → ℕ
  N_pos : ∀ n, 0 < N n
  L_pos : ∀ n, 0 < L n

namespace Calendar
variable (C : Calendar)

/-- Padding is cumulative. In particular even a seam between identical layouts does
not reset the time spent on sorting/auxiliary snapshots. Division by 2 is floor. -/
def pad (n : ℕ) := 2^(n/2) + ∑ i ∈ range n, (C.N i+1)*C.L i

def half (e : ℕ) := C.A (round C.N e) (slot C.N e)

def delay (e : ℕ) := C.pad (round C.N e) + slot C.N e * C.L (round C.N e)

def κ (e : ℕ) := 2 * C.half e + C.delay e

def Q (e : ℕ) := 2^(2*C.half e)

def cut (e : ℕ) := 2^C.κ e

/-- Compare exponents, not doubly-exponential cuts, when searching. -/
def era (a : ℕ) := lastLE C.κ a.log2

def age (a : ℕ) := a / C.Q (C.era a)

def atSite {α : Type*} (initial : ℕ → α) (value : ℕ → α) (a : ℕ) : α :=
  if a < C.cut 0 then initial a else value (C.era a)

/-- Input geometry on the producer's **local** snapshots. In particular duplicating
a snapshot or inserting a sort with unchanged half is allowed. A step in `{0,w,2w}`
satisfies the interval conditions. The last-to-first condition is explicit. -/
structure Geometry (w : ℕ → ℕ) : Prop where
  band : ∀ n u, u < C.N n → 2^n ≤ C.A n u ∧ C.A n u ≤ 2*2^n
  within : ∀ n u, u+1 < C.N n → C.A n u ≤ C.A n (u+1) ∧ C.A n (u+1) ≤ C.A n u + 2*w n
  seam : ∀ n, C.A n (C.N n-1) ≤ C.A (n+1) 0 ∧ C.A (n+1) 0 ≤ C.A n (C.N n-1) + 2*w n

variable {C : Calendar} {w : ℕ → ℕ}

theorem next_cases (C : Calendar) (e : ℕ) :
    (round C.N (e+1) = round C.N e ∧ slot C.N (e+1) = slot C.N e+1 ∧ slot C.N e+1 < C.N (round C.N e)) ∨
    (round C.N (e+1) = round C.N e+1 ∧ slot C.N (e+1) = 0 ∧ slot C.N e = C.N (round C.N e)-1) := by
  have he := flat_round_slot C.N_pos e
  have hu := slot_lt C.N_pos e
  by_cases h : slot C.N e+1 < C.N (round C.N e)
  · have h' : flat C.N (round C.N e) (slot C.N e+1) = e+1 := by
      unfold flat at he ⊢; omega
    exact .inl ⟨h' ▸ round_flat C.N_pos h, h' ▸ slot_flat C.N_pos h, h⟩
  · have h' : flat C.N (round C.N e+1) 0 = e+1 := by
      unfold flat at he ⊢; rw [first_succ]; omega
    have hz := C.N_pos (round C.N e+1)
    exact .inr ⟨h' ▸ round_flat C.N_pos hz, h' ▸ slot_flat C.N_pos hz, by omega⟩

theorem half_flat (C : Calendar) {n u : ℕ} (hu : u < C.N n) :
    C.half (flat C.N n u) = C.A n u := by rw [half, round_flat C.N_pos hu, slot_flat C.N_pos hu]

theorem κ_flat (C : Calendar) {n u : ℕ} (hu : u < C.N n) :
    C.κ (flat C.N n u) = 2*C.A n u + C.pad n + u*C.L n := by
  rw [κ, half_flat C hu, delay, round_flat C.N_pos hu, slot_flat C.N_pos hu, Nat.add_assoc]

theorem Geometry.half_band (h : C.Geometry w) (e : ℕ) :
    2^round C.N e ≤ C.half e ∧ C.half e ≤ 2*2^round C.N e := h.band _ _ (slot_lt C.N_pos e)

theorem Geometry.half_step (h : C.Geometry w) (e : ℕ) :
    C.half e ≤ C.half (e+1) ∧ C.half (e+1) ≤ C.half e + 2*w (round C.N e) := by
  unfold half
  rcases C.next_cases e with ⟨hn,hu,hi⟩ | ⟨hn,hu,hi⟩
  · rw [hn,hu]; exact h.within _ _ hi
  · rw [hn,hu,hi]; exact h.seam _

theorem Geometry.half_mono (h : C.Geometry w) : Monotone C.half :=
  monotone_nat_of_le_succ fun e => (h.half_step e).1

theorem pad_base_le (C : Calendar) (n : ℕ) : 2^(n/2) ≤ C.pad n := Nat.le_add_right ..

theorem pad_step (C : Calendar) (n : ℕ) : C.pad n + (C.N n+1)*C.L n ≤ C.pad (n+1) := by
  have h : 2^(n/2) ≤ (2:ℕ)^((n+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [pad, sum_range_succ]; omega

theorem delay_step (C : Calendar) (e : ℕ) :
    C.delay e + C.L (round C.N e) ≤ C.delay (e+1) ∧ C.delay (e+1) ≤ C.pad (round C.N e+1) := by
  have hp := C.pad_step (round C.N e)
  have hu := slot_lt C.N_pos e
  have hm := Nat.mul_le_mul_right (C.L (round C.N e)) (show slot C.N e+1 ≤ C.N (round C.N e)+1 by omega)
  rw [Nat.succ_mul] at hm
  unfold delay
  rcases C.next_cases e with ⟨hn,hs,_⟩ | ⟨hn,hs,_⟩
  · rw [hn,hs,Nat.succ_mul]; omega
  · rw [hn,hs, Nat.zero_mul, Nat.add_zero]; omega

theorem Geometry.κ_step (h : C.Geometry w) (e : ℕ) :
    C.κ e + C.L (round C.N e) ≤ C.κ (e+1) ∧
    C.κ (e+1) ≤ 2*C.half e + C.pad (round C.N e+1) + 4*w (round C.N e) := by
  have := h.half_step e; have := C.delay_step e; unfold κ; omega

theorem Geometry.κ_strictMono (h : C.Geometry w) : StrictMono C.κ :=
  strictMono_nat_of_lt_succ fun e => lt_of_lt_of_le (Nat.lt_add_of_pos_right (C.L_pos _)) (h.κ_step e).1

@[simp] theorem Q_pos (C : Calendar) (e : ℕ) : 0 < C.Q e := pow_pos (by decide) _
@[simp] theorem cut_pos (C : Calendar) (e : ℕ) : 0 < C.cut e := pow_pos (by decide) _

theorem Geometry.cut_strictMono (h : C.Geometry w) : StrictMono C.cut :=
  fun _ _ hij => Nat.pow_lt_pow_right (by decide) (h.κ_strictMono hij)

theorem Geometry.Q_dvd_Q (h : C.Geometry w) {i j : ℕ} (hij : i ≤ j) : C.Q i ∣ C.Q j :=
  pow_dvd_pow 2 (Nat.mul_le_mul_left 2 (h.half_mono hij))

theorem cut_eq (C : Calendar) (e : ℕ) : C.cut e = C.Q e * 2^C.delay e := pow_add ..

theorem cut_div_Q (C : Calendar) (e : ℕ) : C.cut e / C.Q e = 2^C.delay e := by
  rw [cut_eq, Nat.mul_div_cancel_left _ (C.Q_pos _)]

theorem Q_dvd_cut (C : Calendar) (e : ℕ) : C.Q e ∣ C.cut e := ⟨_, C.cut_eq e⟩

/-- A change is on the old grid AND the incoming grid, even at a round seam. -/
theorem Geometry.aligned (h : C.Geometry w) (e : ℕ) : C.Q e ∣ C.cut (e+1) ∧ C.Q (e+1) ∣ C.cut (e+1) :=
  ⟨(h.Q_dvd_Q e.le_succ).trans (C.Q_dvd_cut _), C.Q_dvd_cut _⟩

/-- Equivalence with half-open *macro* bounds, no clipped or straddling macro. -/
theorem Geometry.macro_iff (h : C.Geometry w) {a e : ℕ} :
    (C.cut e ≤ a ∧ a < C.cut (e+1)) ↔
      (C.cut e / C.Q e ≤ a / C.Q e ∧ a / C.Q e < C.cut (e+1) / C.Q e) := by
  have h₀ := Nat.div_mul_cancel (C.Q_dvd_cut e)
  have h₁ := Nat.div_mul_cancel (h.aligned e).1
  rw [Nat.le_div_iff_mul_le (C.Q_pos _), Nat.div_lt_iff_lt_mul (C.Q_pos _), h₀, h₁]

theorem era_mono (C : Calendar) : Monotone C.era := by
  apply (lastLE_mono C.κ).comp
  intro a b hab; simpa only [Nat.log2_eq_log_two] using (Nat.log_monotone (b := 2) hab)

theorem Geometry.le_era_iff (h : C.Geometry w) {e a : ℕ} (ha : C.cut 0 ≤ a) :
    e ≤ C.era a ↔ C.cut e ≤ a := by
  have hz := ((C.cut_pos 0).trans_le ha).ne'
  exact (le_lastLE_iff h.κ_strictMono ((Nat.le_log2 hz).mpr ha)).trans (Nat.le_log2 hz)

/-- From the very first eligible site, not merely on an unspecified tail. -/
theorem Geometry.era_bounds (h : C.Geometry w) {a : ℕ} (ha : C.cut 0 ≤ a) :
    C.cut (C.era a) ≤ a ∧ a < C.cut (C.era a+1) :=
  ⟨(h.le_era_iff ha).mp le_rfl, lt_of_not_ge (fun hx => (Nat.not_succ_le_self _) ((h.le_era_iff ha).mpr hx))⟩

theorem Geometry.eventually_era_bounds (h : C.Geometry w) :
    ∀ᶠ a in atTop, C.cut (C.era a) ≤ a ∧ a < C.cut (C.era a+1) :=
  (eventually_ge_atTop _).mono fun _ ha => h.era_bounds ha

theorem Geometry.era_eq_iff (h : C.Geometry w) {a e : ℕ} (ha : C.cut 0 ≤ a) :
    C.era a = e ↔ C.cut e ≤ a ∧ a < C.cut (e+1) := by
  rw [← h.le_era_iff ha, lt_iff_not_ge, ← h.le_era_iff ha]; omega

theorem Geometry.era_cut (h : C.Geometry w) (e : ℕ) : C.era (C.cut e) = e :=
  (h.era_eq_iff (h.cut_strictMono.monotone (Nat.zero_le e))).mpr ⟨le_rfl, h.cut_strictMono e.lt_succ_self⟩

theorem eventually_atSite {α : Type*} (C : Calendar) (initial : ℕ → α) (value : ℕ → α) :
    C.atSite initial value =ᶠ[atTop] fun a => value (C.era a) :=
  (eventually_ge_atTop _).mono fun _ ha => if_neg (not_lt.mpr ha)

theorem Geometry.era_tendsto (h : C.Geometry w) : Tendsto C.era atTop atTop := by
  apply tendsto_atTop.mpr; intro e
  filter_upwards [eventually_ge_atTop (C.cut e)] with a ha
  exact (h.le_era_iff ((h.cut_strictMono.monotone (Nat.zero_le e)).trans ha)).mpr ha

theorem Geometry.round_era_tendsto (h : C.Geometry w) : Tendsto (fun a => round C.N (C.era a)) atTop atTop :=
  (round_tendsto C.N C.N_pos).comp h.era_tendsto

theorem Geometry.era_log_bounds (h : C.Geometry w) {a : ℕ} (ha : C.cut 0 ≤ a) :
    C.κ (C.era a) ≤ a.log2 ∧ a.log2 < C.κ (C.era a+1) := by
  have hz := ((C.cut_pos _).trans_le ha).ne'; have hb := h.era_bounds ha
  exact ⟨(Nat.le_log2 hz).mpr hb.1, (Nat.log2_lt hz).mpr hb.2⟩

theorem log2_age (C : Calendar) (a : ℕ) : (C.age a).log2 = a.log2 - 2*C.half (C.era a) := by
  simp only [age,Q,Nat.log2_eq_log_two, Nat.log_div_base_pow]

/-- Both inequalities on the actual integer macro index. In the upper bound the
sort slack is already charged **once** through `N` in `pad`; no `+u*L` is needed. -/
theorem Geometry.age_log_bounds (h : C.Geometry w) {a : ℕ} (ha : C.cut 0 ≤ a) :
    C.delay (C.era a) ≤ (C.age a).log2 ∧
    (C.age a).log2 < C.pad (round C.N (C.era a)+1) + 4*w (round C.N (C.era a)) := by
  have := h.era_log_bounds ha; have := (h.κ_step (C.era a)).2; simp only [κ] at *; rw [log2_age]; omega

theorem Geometry.age_range (h : C.Geometry w) {a : ℕ} (ha : C.cut 0 ≤ a) :
    2^(C.pad (round C.N (C.era a))) ≤ C.age a ∧
    C.age a < 2^(C.pad (round C.N (C.era a)+1) + 4*w (round C.N (C.era a))) := by
  obtain ⟨hlo,hhi⟩ := h.age_log_bounds ha
  have hpos : 0 < C.age a := by
    have := Nat.div_le_div_right (c := C.Q (C.era a)) (h.era_bounds ha).1
    rw [C.cut_div_Q] at this; exact (pow_pos (by decide) _).trans_le this
  exact ⟨(Nat.le_log2 hpos.ne').mp ((Nat.le_add_right ..).trans hlo), (Nat.log2_lt hpos.ne').mp hhi⟩

/-- Only the length of the gap AFTER the first potential crossing matters. This is
slightly stronger than imposing a strict bound by the minimum nearby spacing. -/
theorem Geometry.near_eras (h : C.Geometry w) {a b : ℕ} (ha : C.cut 0 ≤ a) (hab : a ≤ b)
    (hdiam : b.log2 ≤ a.log2 + C.L (round C.N (C.era a+1))) :
    C.era a ≤ C.era b ∧ C.era b ≤ C.era a+1 := by
  refine ⟨C.era_mono hab, ?_⟩
  have h₁ := (h.era_log_bounds ha).2
  have h₂ := (h.κ_step (C.era a+1)).1
  have h₃ := (h.era_log_bounds (ha.trans hab)).1
  by_contra! hn
  have hx := h.κ_strictMono.monotone (show C.era a+1+1 ≤ C.era b by omega)
  omega

/-- Exact correspondence of crossed IDs with change sites strictly after `a` up
to and including `b` (the half-open convention matters at powers of two). -/
theorem Geometry.crossed_iff (h : C.Geometry w) {a b e : ℕ} (ha : C.cut 0 ≤ a) (hab : a ≤ b) :
    e ∈ Ioc (C.era a) (C.era b) ↔ C.cut e ∈ Ioc a b := by
  simp only [mem_Ioc]; rw [lt_iff_not_ge, h.le_era_iff ha, h.le_era_iff (ha.trans hab), not_le]

theorem Geometry.near_crossings (h : C.Geometry w) {a b : ℕ} (ha : C.cut 0 ≤ a) (hab : a ≤ b)
    (hdiam : b.log2 ≤ a.log2 + C.L (round C.N (C.era a+1))) :
    (Ioc (C.era a) (C.era b)).card ≤ 1 := by rw [Nat.card_Ioc]; have := h.near_eras ha hab hdiam; omega

/-- A single *menu* of at most two eras works on the whole dyadic near band;
there is no target-by-target change of menu. -/
theorem Geometry.near_dyad (h : C.Geometry w) {k d : ℕ} (ha : C.cut 0 ≤ 2^(k-d))
    (hd : d ≤ C.L (round C.N (C.era (2^(k-d))+1))) {x : ℕ} (hlo : 2^(k-d) ≤ x) (hhi : x < 2^(k+1)) :
    C.era x = C.era (2^(k-d)) ∨ C.era x = C.era (2^(k-d))+1 := by
  have hz := ((C.cut_pos _).trans_le (ha.trans hlo)).ne'
  have hk := (Nat.log2_lt hz).mpr hhi
  have hd' : x.log2 ≤ (2^(k-d) : ℕ).log2 + C.L (round C.N (C.era (2^(k-d))+1)) := by rw [Nat.log2_two_pow]; omega
  have := h.near_eras ha hlo hd'; omega

/-- Use the larger period at a near pair. Transfers the lower bound to the *other*
end even when the next period does not divide the old start cut. -/
theorem Geometry.common_buffer (h : C.Geometry w) {a b t d : ℕ} (ha : C.cut 0 ≤ a) (hab : a ≤ b)
    (hdiam : b.log2 ≤ a.log2+d) (hp : t+d ≤ C.delay (C.era b)) :
    2^t * C.Q (C.era b) ≤ a := by
  rw [Q, ← pow_add]
  apply (Nat.le_log2 ((C.cut_pos _).trans_le ha).ne').mp
  have h' := (h.era_log_bounds (ha.trans hab)).1; rw [κ] at h'; omega

/-- All intervening gaps, including those spent at constant half. -/
theorem delay_sum (C : Calendar) {i j : ℕ} (hij : i ≤ j) :
    C.delay i + ∑ k ∈ Ico i j, C.L (round C.N k) ≤ C.delay j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih => rw [sum_Ico_succ_top hij, ← Nat.add_assoc]; exact (Nat.add_le_add_right ih _).trans (C.delay_step j).1

theorem Geometry.Q_ratio (h : C.Geometry w) {i j : ℕ} (hij : i ≤ j) :
    C.Q j / C.Q i = 2^(2*(C.half j-C.half i)) := by
  have := h.half_mono hij
  rw [Q,Q,Nat.pow_div (by omega) (by decide)]; congr 1; omega

/-- Site ratio from both the promoted width and the cumulative intervening waits.
Take `i = era a + 1`, `j = era b`. No independence or old monitor hypothesis. -/
theorem Geometry.separated (h : C.Geometry w) {i j a b : ℕ} (hij : i ≤ j)
    (ha : a < C.cut i) (hb : C.cut j ≤ b) :
    a * 2^(2*(C.half j - C.half i) + ∑ k ∈ Ico i j, C.L (round C.N k)) < b := by
  refine (Nat.mul_lt_mul_of_pos_right ha (pow_pos (by decide) _)).trans_le (le_trans ?_ hb)
  unfold cut; rw [← pow_add]; apply Nat.pow_le_pow_right (by decide)
  have := C.delay_sum hij; have := h.half_mono hij; unfold κ; omega

/-- Crossing two or more boundaries forces the small site to occupy less than a
`1/(1+2^L)` proportion of the target. Covers repeated sort-only events. -/
theorem Geometry.nonadjacent_proportion (h : C.Geometry w) {a b : ℕ} (ha : C.cut 0 ≤ a)
    (hab : a ≤ b) (hfar : C.era a+2 ≤ C.era b) :
    (a : ℝ)/(a+b) < 1 / (1 + (2:ℝ)^C.L (round C.N (C.era a+1))) := by
  let i := C.era a+1
  have h₀ := (h.era_bounds ha).2
  have h₁ := (h.le_era_iff (ha.trans hab)).mp hfar
  have hx : a*2^C.L (round C.N i) < b := by
    refine (Nat.mul_lt_mul_of_pos_right h₀ (pow_pos (by decide) _)).trans_le (le_trans ?_ h₁)
    change 2^C.κ i * _ ≤ 2^C.κ (i+1); rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (h.κ_step i).1
  have hp : (0:ℝ) < a+b := by have := (C.cut_pos _).trans_le ha; positivity
  apply (div_lt_div_iff₀ hp (by positivity)).mpr
  have hx' : (a:ℝ)*2^C.L (round C.N i) < b := by exact_mod_cast hx
  change (a:ℝ)*(1+2^C.L (round C.N i)) < _; linarith

/-- Beyond the adjacent rounds the entire old low word fits in the new x half. -/
theorem Geometry.very_old (h : C.Geometry w) {e f : ℕ} (hr : round C.N e+2 ≤ round C.N f) :
    2*C.half e ≤ C.half f ∧ C.Q e ≤ 2^C.half f := by
  have hu := (h.half_band e).2; have hl := (h.half_band f).1
  have h' := Nat.pow_le_pow_right (n := 2) (by decide) hr
  rw [pow_add] at h'; norm_num at h'
  have hs : 2*C.half e ≤ C.half f := by omega
  exact ⟨hs, Nat.pow_le_pow_right (by decide) hs⟩

/-- Reflecting one old macro past any target hits at most two consecutive blocks
of size `q`. Use `q=Q_new` always, or `q=2^A_new` in `very_old`. -/
theorem reflected_block {p q x y t : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hxy : x ≤ y) (hj : x/p = y/p) :
    (t-y)/q ≤ (t-x)/q ∧ (t-x)/q ≤ (t-y)/q + 1 := by
  have hhi := Nat.lt_div_mul_add (a := y) hp
  rw [← hj] at hhi
  have hlo := Nat.div_mul_le_self x p
  have hd : t-x ≤ (t-y)+q := by omega
  exact ⟨Nat.div_le_div_right (by omega), (Nat.div_le_div_right hd).trans (Nat.add_div_right _ (by omega)).le⟩

/-- Actual grid indices of one complete run. -/
def macros (C : Calendar) (e : ℕ) := Ico (C.cut e / C.Q e) (C.cut (e+1) / C.Q e)

theorem Geometry.round_macros_le (h : C.Geometry w) (n : ℕ) :
    ∑ u ∈ range (C.N n), (C.macros (flat C.N n u)).card ≤ C.N n * 2^(C.pad (n+1)+4*w n) := by
  have key (u : ℕ) (hu : u < C.N n) : (C.macros (flat C.N n u)).card ≤ 2^(C.pad (n+1)+4*w n) := by
    let e := flat C.N n u
    have hexp := (h.κ_step e).2; rw [show round C.N e = n from round_flat C.N_pos hu, Nat.add_assoc] at hexp
    have hend := Nat.pow_le_pow_right (n := 2) (by decide) hexp
    rw [pow_add] at hend
    have hx := Nat.div_le_div_right (c := C.Q e) hend
    change C.cut (e+1) / C.Q e ≤ C.Q e * _ / C.Q e at hx
    rw [Nat.mul_div_cancel_left _ (C.Q_pos e)] at hx
    exact (Nat.card_Ico .. ▸ Nat.sub_le ..).trans hx
  exact (sum_le_sum (fun i hi => key i (mem_range.mp hi))).trans_eq (by simp)

end Calendar

/-- Polynomial envelope in the round number, **not** the physical site. A finite
exceptional prefix is harmless (`PolyBound.of_eventually`). -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, f n ≤ c*(n+1)^k

namespace PolyBound
variable {f g : ℕ → ℕ}

theorem of_eventually {c k : ℕ} (h : ∀ᶠ n in atTop, f n ≤ c*(n+1)^k) : PolyBound f := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  let H := (range m).sup f
  refine ⟨c+H,k,fun n => ?_⟩
  have hp : 1 ≤ (n+1)^k := Nat.one_le_pow _ _ (by omega)
  by_cases hn : m ≤ n
  · exact (hm n hn).trans (Nat.mul_le_mul_right _ (by omega))
  · have hle : f n ≤ H := le_sup (f := f) (mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hle.trans <| le_trans (by omega : H ≤ c+H) (Nat.le_mul_of_pos_right _ hp)

theorem mono (hf : PolyBound f) (h : ∀ n, g n ≤ f n) : PolyBound g := by
  obtain ⟨c,k,hf⟩ := hf; exact ⟨c,k,fun n => (h n).trans (hf n)⟩

theorem const (c : ℕ) : PolyBound (fun _ => c) := ⟨c,0,by simp⟩

theorem succ (hf : PolyBound f) : PolyBound (fun n => f n+1) := by
  obtain ⟨c,k,hf⟩ := hf
  refine ⟨c+1,k,fun n => ?_⟩
  change f n+1 ≤ (c+1)*(n+1)^k; rw [Nat.succ_mul]; have := hf n; have := Nat.one_le_pow k (n+1) (by omega); omega

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n*g n) := by
  obtain ⟨c,k,hf⟩ := hf; obtain ⟨d,l,hg⟩ := hg
  exact ⟨c*d,k+l,fun n => (Nat.mul_le_mul (hf n) (hg n)).trans_eq (by rw [pow_add]; ring)⟩

theorem prefix_succ (hf : PolyBound f) : PolyBound (fun n => ∑ i ∈ range (n+1), f i) := by
  obtain ⟨c,k,hf⟩ := hf
  refine ⟨c,k+1,fun n => (sum_le_sum (g := fun _ => c*(n+1)^k) (fun i hi => ?_)).trans_eq ?_⟩
  · exact (hf i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) k))
  · simp [pow_succ]; ring

private theorem eventually_mul_pow_lt (c k : ℕ) : ∀ᶠ m : ℕ in atTop, c*m^k < 2^m := by
  have H : Tendsto (fun m : ℕ => (c:ℝ)*((m:ℝ)^k/2^m)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : 1 < (2:ℝ)))
  filter_upwards [H.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hm
  exact_mod_cast hm

/-- Any fixed polynomial is negligible even against `2^floor(n/m)` for arbitrary fixed `m>0`. -/
theorem eventually_lt_pow_div (hf : PolyBound f) {m : ℕ} (hm : 0 < m) : ∀ᶠ n in atTop, f n < 2^(n/m) := by
  obtain ⟨c,k,hf⟩ := hf
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually (eventually_mul_pow_lt (c*(2*m)^k) k),
    eventually_ge_atTop m] with n h hn
  have h₁ : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hn)
  have h₂ := Nat.lt_div_mul_add (a := n) hm
  have h₃ : n+1 ≤ 2*m*(n/m) := by nlinarith [Nat.mul_le_mul_left m h₁]
  refine (hf n).trans_lt (lt_of_le_of_lt ?_ h)
  calc c*(n+1)^k ≤ c*(2*m*(n/m))^k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h₃ k)
       _ = _ := by rw [mul_pow, Nat.mul_assoc]

end PolyBound

/-- Number of chunks and bit-width at a binary clock level (also works for a nested clock). -/
def pieces (level : ℕ → ℕ) (n : ℕ) : ℕ := 2^(level n)
def width (level : ℕ → ℕ) (n : ℕ) : ℕ := 2^(n-level n)

theorem pieces_mul_width {level : ℕ → ℕ} (hj : ∀ n, level n ≤ n) (n : ℕ) :
    pieces level n * width level n = 2^n := by rw [pieces,width,← pow_add,Nat.add_sub_of_le (hj n)]

@[simp] theorem pieces_pos (level : ℕ → ℕ) (n : ℕ) : 0 < pieces level n := pow_pos (by decide) _
@[simp] theorem width_pos (level : ℕ → ℕ) (n : ℕ) : 0 < width level n := pow_pos (by decide) _

private theorem ratio_zero {f g : ℕ → ℕ} (hg : ∀ᶠ n in atTop, 0 < g n)
    (h : ∀ m : ℕ, ∀ᶠ n in atTop, m*f n ≤ g n) : Tendsto (fun n => (f n:ℝ)/g n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hg,h (m+1)] with n hn hle
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ((div_le_div_iff₀ (by exact_mod_cast hn) (by positivity)).mpr ?_) hm
  rw [one_mul, mul_comm]; exact_mod_cast hle

namespace Calendar
variable {C : Calendar} {level : ℕ → ℕ}

theorem pad_tendsto (C : Calendar) : Tendsto C.pad atTop atTop :=
  tendsto_atTop_mono C.pad_base_le ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    (Nat.tendsto_div_const_atTop (by decide : (2:ℕ)≠0)))

/-- The sum of **all** staging delays, not just the delay in the current round, is
absorbed by the square-root-scale padding. -/
theorem pad_upper (hN : PolyBound C.N) (hL : PolyBound C.L) :
    ∀ᶠ n in atTop, C.pad (n+1) ≤ 2^((n+1)/2+1) := by
  have hs := (hN.succ.mul hL).prefix_succ.eventually_lt_pow_div (by decide : 0 < 2)
  filter_upwards [hs] with n hn
  have hh : 2^(n/2) ≤ (2:ℕ)^((n+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  change ∑ i ∈ range (n+1), (C.N i+1)*C.L i < 2^(n/2) at hn
  rw [pad,pow_succ]; omega

/-- Integer little-o estimate with arbitrary multiplier. The level needs only
`level n ≤ n` and polynomially many pieces; nested clocks can be used verbatim. -/
theorem pad_small (hj : ∀ n, level n ≤ n) (hd : PolyBound (pieces level))
    (hN : PolyBound C.N) (hL : PolyBound C.L) (m : ℕ) :
    ∀ᶠ n in atTop, m*C.pad (n+1) ≤ width level n := by
  have hx := ((PolyBound.const m).mul hd).eventually_lt_pow_div (by decide : 0 < 4)
  filter_upwards [pad_upper hN hL,hx,eventually_ge_atTop 8] with n hpad hm hn
  apply Nat.le_of_mul_le_mul_left (c := pieces level n) _ (pieces_pos ..)
  calc pieces level n*(m*C.pad (n+1)) = (m*pieces level n)*C.pad (n+1) := by ring
       _ ≤ 2^(n/4) * 2^((n+1)/2+1) := Nat.mul_le_mul hm.le hpad
       _ ≤ 2^n := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
       _ = _ := (pieces_mul_width hj n).symm

theorem pad_div_width (hj : ∀ n, level n ≤ n) (hd : PolyBound (pieces level))
    (hN : PolyBound C.N) (hL : PolyBound C.L) :
    Tendsto (fun n => (C.pad (n+1):ℝ)/width level n) atTop (𝓝 0) :=
  ratio_zero (.of_forall (width_pos level)) (pad_small hj hd hN hL)

theorem width_tendsto (hj : ∀ n, level n ≤ n) (hd : PolyBound (pieces level)) :
    Tendsto (width level) atTop atTop := by
  have h := hd.eventually_lt_pow_div (by decide : 0 < 2)
  apply tendsto_atTop_mono' atTop _ ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    (Nat.tendsto_div_const_atTop (by decide : (2:ℕ)≠0)))
  filter_upwards [h] with n hn
  apply Nat.le_of_mul_le_mul_left (c := pieces level n) _ (pieces_pos ..)
  calc pieces level n*2^(n/2) ≤ 2^(n/2)*2^(n/2) := Nat.mul_le_mul_right _ hn.le
       _ ≤ 2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
       _ = _ := (pieces_mul_width hj n).symm

theorem Geometry.age_min {w : ℕ → ℕ} (h : C.Geometry w) {a : ℕ} (ha : C.cut 0 ≤ a) :
    2^(2^(round C.N (C.era a)/2)) ≤ C.age a :=
  (Nat.pow_le_pow_right (by decide) (C.pad_base_le _)).trans (h.age_range ha).1

theorem Geometry.age_tendsto {w : ℕ → ℕ} (h : C.Geometry w) : Tendsto C.age atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop _).mono fun _ ha => (h.age_range ha).1)
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (C.pad_tendsto.comp h.round_era_tendsto))

/-- Uniform in all snapshots and physical sites, including sort plateaux and seams. -/
theorem Geometry.eventually_scale (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L) :
    ∀ᶠ a in atTop, let n := round C.N (C.era a)
      2*2^n ≤ a.log2 ∧ a.log2 ≤ 9*2^n ∧ (C.age a).log2 < 5*width level n := by
  filter_upwards [h.round_era_tendsto.eventually (pad_small hj hd hN hL 1), eventually_ge_atTop (C.cut 0)] with a hp ha
  let e := C.era a; let n := round C.N e
  have hp' : C.pad (n+1) ≤ width level n := by simpa only [one_mul] using hp
  have hage := (h.age_log_bounds ha).2; rw [log2_age] at hage
  have hsite := (h.era_log_bounds ha).1; rw [κ] at hsite
  obtain ⟨hlo,hhi⟩ := h.half_band e
  have hw : width level n ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  change 2*2^n ≤ a.log2 ∧ a.log2 ≤ 9*2^n ∧ (C.age a).log2 < 5*width level n
  rw [log2_age]; change 2^n ≤ C.half e at hlo; change C.half e ≤ 2*2^n at hhi
  change a.log2-2*C.half e < C.pad (n+1)+4*width level n at hage
  change 2*C.half e + C.delay e ≤ a.log2 at hsite; change _ ∧ _ ∧ a.log2-2*C.half e < _; omega

/-- Old macro indices are subpower in the physical site (the entropy proportion). -/
theorem Geometry.age_log_proportion (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n)
    (hg : Tendsto level atTop atTop) (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L) :
    Tendsto (fun a => ((C.age a).log2:ℝ)/a.log2) atTop (𝓝 0) := by
  have hs := h.eventually_scale hj hd hN hL
  have hg' : Tendsto (pieces level) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hg
  apply ratio_zero (hs.mono (fun a ha => by exact lt_of_lt_of_le (by positivity) ha.1))
  intro m
  filter_upwards [hs,(hg'.comp h.round_era_tendsto).eventually_ge_atTop (m*5)] with a ha hm
  let n := round C.N (C.era a)
  calc m*(C.age a).log2 ≤ m*(5*width level n) := Nat.mul_le_mul_left _ ha.2.2.le
       _ = (m*5)*width level n := (Nat.mul_assoc ..).symm
       _ ≤ pieces level n * width level n := Nat.mul_le_mul_right _ hm
       _ = 2^n := pieces_mul_width hj n
       _ ≤ a.log2 := by have := ha.1; change 2*2^n ≤ a.log2 at this; omega

/-- The smallest macro index dominates every prescribed power of the dyadic site
scale, not just polynomial costs in the round. -/
theorem Geometry.age_superpolylog (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L) (k : ℕ) :
    ∀ᶠ a in atTop, a.log2^k ≤ C.age a := by
  have hp : PolyBound (fun n => (n+4)*k) := ⟨4*k,1,fun n => by simp; nlinarith⟩
  filter_upwards [h.eventually_scale hj hd hN hL, h.round_era_tendsto.eventually (hp.eventually_lt_pow_div
    (by decide : 0 < 2)), eventually_ge_atTop (C.cut 0)] with a ha hdeg hstart
  let n := round C.N (C.era a)
  have hhi := ha.2.1; change a.log2 ≤ 9*2^n at hhi
  have hlog : a.log2 ≤ 2^(n+4) := by rw [pow_add]; norm_num; omega
  calc a.log2^k ≤ (2^(n+4))^k := Nat.pow_le_pow_left hlog _
       _ = 2^((n+4)*k) := (pow_mul ..).symm
       _ ≤ 2^(2^(n/2)) := Nat.pow_le_pow_right (by decide) hdeg.le
       _ ≤ _ := h.age_min hstart

/-- Total count of labelled old macro trials in one round, allowing any polynomial
number of labels/branches per macro. Paying six old widths leaves a full width of
exponential suppression. This is a deterministic size estimate, not a tail event. -/
theorem Geometry.round_exposure (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    {labels : ℕ → ℕ} (ht : PolyBound labels) :
    ∀ᶠ n in atTop, labels n * (∑ u ∈ range (C.N n), (C.macros (flat C.N n u)).card) * 2^(width level n)
      ≤ 2^(6*width level n) := by
  filter_upwards [(ht.mul hN).eventually_lt_pow_div (by decide : 0 < 2),pad_small hj hd hN hL 2] with n ht' hp
  have hcnt : labels n*C.N n ≤ 2^C.pad (n+1) := by
    refine ht'.le.trans (Nat.pow_le_pow_right (by decide) ?_)
    exact (Nat.le_of_lt (Nat.lt_pow_self (a := 2) (n := n/2) (by decide))).trans <| le_trans
      (Nat.pow_le_pow_right (by decide) (show n/2 ≤ (n+1)/2 by omega)) (C.pad_base_le _)
  have hx := Nat.mul_le_mul_right (2^(width level n)) (Nat.mul_le_mul_left (labels n) (h.round_macros_le n))
  refine hx.trans ?_; rw [← Nat.mul_assoc (labels n)]
  calc labels n*C.N n * 2^(C.pad (n+1)+4*width level n) * 2^(width level n) ≤
        2^C.pad (n+1) * 2^(C.pad (n+1)+4*width level n) * 2^(width level n) := by gcongr
       _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end Calendar
/-! ## A numerical producer: promotions followed by same-half snapshots

`group=1` uses one slot per promotion, `group=2` uses two (merge). An arbitrary
number of sort/refresh snapshots may follow completion, including none. Use a
custom `Calendar` instead if sort/refresh operations are interleaved. -/

def promotionCalendar (level group holds L : ℕ → ℕ) (hL : ∀ n, 0 < L n) : Calendar where
  N n := pieces level n / group n + 1 + holds n
  L := L
  A n u := 2^n + min u (pieces level n / group n) * (group n * width level n)
  N_pos _ := Nat.add_pos_left (Nat.succ_pos _) _
  L_pos := hL

theorem promotion_geometry {level group : ℕ → ℕ} (hj : ∀ n, level n ≤ n)
    (hg : ∀ n, group n ∣ pieces level n ∧ group n ≤ 2) (holds L : ℕ → ℕ) (hL : ∀ n, 0 < L n) :
    (promotionCalendar level group holds L hL).Geometry (width level) := by
  have hdone (n : ℕ) : pieces level n / group n * (group n * width level n) = 2^n := by
    rw [← Nat.mul_assoc,Nat.div_mul_cancel (hg n).1,pieces_mul_width hj]
  constructor
  · intro n u _; change 2^n ≤ 2^n + _ ∧ 2^n + _ ≤ 2*2^n
    have hx := Nat.mul_le_mul_right (group n*width level n) (min_le_right u (pieces level n/group n))
    rw [hdone] at hx; omega
  · intro n u _; dsimp only [promotionCalendar]
    let q := pieces level n/group n
    have h₁ := Nat.mul_le_mul_right (group n*width level n) (show min u q ≤ min (u+1) q by omega)
    have h₂ := Nat.mul_le_mul_right (group n*width level n) (show min (u+1) q ≤ min u q+1 by omega)
    rw [Nat.succ_mul] at h₂
    have h₃ := Nat.mul_le_mul_right (width level n) (hg n).2
    change 2^n+min u q*_ ≤ 2^n+min (u+1) q*_ ∧ 2^n+min (u+1) q*_ ≤ 2^n+min u q*_+_
    omega
  · intro n; dsimp only [promotionCalendar]; rw [min_eq_right (by omega), hdone, Nat.zero_min, Nat.zero_mul, Nat.add_zero, pow_succ]; omega

/-- Freeze level: double-width promotion, provided there are at least two slots.
On level growth use single-width promotion. A one-slot initial round has no pair
to merge and is handled numerically by a single promotion. -/
def batch (level : ℕ → ℕ) (n : ℕ) : ℕ := if level (n+1) = level n ∧ 0 < level n then 2 else 1

theorem batch_valid (level : ℕ → ℕ) (n : ℕ) : batch level n ∣ pieces level n ∧ batch level n ≤ 2 := by
  unfold batch; split_ifs with h
  · exact ⟨pow_one (2:ℕ) ▸ pow_dvd_pow 2 h.2,le_rfl⟩
  · exact ⟨one_dvd _,by decide⟩

/-- A full numerical schedule. Its `(2*d)^2` extra positions suffice for a sort
using that many snapshots, independently of the actual permutations. -/
def stages (level : ℕ → ℕ) := promotionCalendar level (batch level) (fun n => (2*pieces level n)^2)
  (fun n => (n+1)^4) (fun _ => by positivity)

theorem stages_geometry {level : ℕ → ℕ} (hj : ∀ n, level n ≤ n) : (stages level).Geometry (width level) :=
  promotion_geometry hj (batch_valid level) ..

theorem stages_poly {level : ℕ → ℕ} (hd : PolyBound (pieces level)) :
    PolyBound (stages level).N ∧ PolyBound (stages level).L := by
  refine ⟨((PolyBound.const 8).mul (hd.succ.mul hd.succ)).mono (fun n => ?_), ⟨1,4,by simp [stages,promotionCalendar]⟩⟩
  change pieces level n / batch level n + 1 + (2*pieces level n)^2 ≤ 8*((pieces level n+1)*(pieces level n+1))
  have := Nat.div_le_self (pieces level n) (batch level n); nlinarith

/-- Simultaneously grow precision, keep polynomial snapshot counts, and separate
events by much more than even the square of ANY prescribed finite per-level cost.
The estimate holds on all lower/lookahead levels, not just the current one. -/
theorem exists_stages (cost : ℕ → ℕ) (s advance : ℕ) :
    ∃ J : E66Slow.Clock s, PolyBound (pieces J.level) ∧
      (stages J.level).Geometry (width J.level) ∧
      (∀ᶠ n in atTop, ∀ i ≤ J (n+s)+advance, (n+1)^2 * cost i^2 ≤ (stages J.level).L n) ∧
      Tendsto (fun n => ((stages J.level).pad (n+1):ℝ)/width J.level n) atTop (𝓝 0) := by
  obtain ⟨J,hJ⟩ := E66Slow.exists_clock (fun i => max (2^i) (cost i)) s advance
  have hd : PolyBound (pieces J.level) := by
    apply PolyBound.of_eventually (c := 1) (k := 1)
    filter_upwards [hJ] with n hn
    have hm := J.mono (show n ≤ n+s by omega); change J n ≤ J (n+s) at hm
    exact (le_max_left ..).trans ((hn (J n) (by omega)).trans (by simp))
  obtain ⟨hN,hL⟩ := stages_poly hd
  refine ⟨J,hd,stages_geometry J.le_round,?_,Calendar.pad_div_width J.le_round hd hN hL⟩
  filter_upwards [hJ] with n hn i hi
  have hx : cost i ≤ n+1 := ((le_max_right ..).trans (hn i hi)).trans n.le_succ
  change (n+1)^2 * cost i^2 ≤ (n+1)^4
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2)).trans_eq (by ring)

/-! ## Direct interface for `Fin`-indexed layout producers -/

def snapshots (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) : (Σ n, Fin (N n)) ≃ ℕ where
  toFun p := flat N p.1 p.2
  invFun e := ⟨round N e,⟨slot N e,slot_lt hN e⟩⟩
  left_inv := by
    rintro ⟨n,⟨u,hu⟩⟩; dsimp only
    apply Sigma.ext (round_flat hN hu)
    exact (Fin.heq_ext_iff (congrArg N (round_flat hN hu))).mpr (slot_flat hN hu)
  right_inv := flat_round_slot hN

namespace Calendar

def ofFin (N L : ℕ → ℕ) (hN : ∀ n, 0 < N n) (hL : ∀ n, 0 < L n) (A : (n : ℕ) → Fin (N n) → ℕ) : Calendar :=
  ⟨N,L,fun n u => A n ⟨u%N n,Nat.mod_lt _ (hN n)⟩,hN,hL⟩

@[simp] theorem ofFin_half (N L : ℕ → ℕ) (hN : ∀ n, 0 < N n) (hL : ∀ n, 0 < L n)
    (A : (n : ℕ) → Fin (N n) → ℕ) (n : ℕ) (u : Fin (N n)) :
    (ofFin N L hN hL A).half (flat N n u) = A n u := by
  exact (half_flat (ofFin N L hN hL A) u.isLt).trans (congrArg (A n) (Fin.ext (Nat.mod_eq_of_lt u.isLt)))

theorem Geometry.era_initial {C : Calendar} {w : ℕ → ℕ} (h : C.Geometry w) {a : ℕ} (ha : a < C.cut 0) :
    C.era a = 0 := by
  rcases eq_or_ne a 0 with rfl|hz
  · rfl
  · apply Nat.findGreatest_eq_zero_iff.mpr; intro i _ _ hi
    exact ((Nat.log2_lt hz).mpr ha).not_ge ((h.κ_strictMono.monotone (Nat.zero_le i)).trans hi)

end Calendar

/-- A choice of near depth from the *target dyad alone*. There is no circular
dependence on an as-yet-unknown lower era or on the site inside the band. -/
def depth (k : ℕ) := (k.log2+1)^3
def nearStart (k : ℕ) := 2^(k-depth k)

private theorem log2_tendsto : Tendsto Nat.log2 atTop atTop := by
  apply tendsto_atTop.mpr; intro m
  filter_upwards [eventually_ge_atTop (2^m)] with n hn
  exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n := m); omega)).mpr hn

theorem depth_small : ∀ᶠ k in atTop, 2*depth k ≤ k := by
  have hp : PolyBound (fun n => 2*(n+1)^3) := ⟨2,3,fun _ => le_rfl⟩
  filter_upwards [log2_tendsto.eventually (hp.eventually_lt_pow_div (by decide : 0 < 1)), eventually_ge_atTop 1]
    with k hk hk₁
  exact hk.le.trans (by simpa using Nat.log2_self_le (show k≠0 by omega))

theorem nearStart_tendsto : Tendsto nearStart atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (f := fun k => k-depth k)
  apply tendsto_atTop_mono' atTop _ (Nat.tendsto_div_const_atTop (n := 2) (by decide))
  exact depth_small.mono fun k hk => by change k/2 ≤ k-depth k; omega

namespace Calendar
variable {C : Calendar} {level : ℕ → ℕ}

/-- With quartic (or at least quartic) spacing and polynomially bounded stage
inputs, every large dyad has one **fixed** two-era menu AND a uniform common-period
buffer, for the explicit cubic-log-depth near band. No spacing/buffer premise
remains to be checked at individual target sites. -/
theorem Geometry.eventually_near_dyads (h : C.Geometry (width level)) (hj : ∀ n, level n ≤ n)
    (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n) :
    ∀ᶠ k in atTop, ∀ x, nearStart k ≤ x → x < 2^(k+1) →
      (C.era x = C.era (nearStart k) ∨ C.era x = C.era (nearStart k)+1) ∧
      2^(depth k) * C.Q (C.era x) ≤ nearStart k := by
  let r := fun k => round C.N (C.era (nearStart k))
  let s := fun k => round C.N (C.era (nearStart k)+1)
  have hr : Tendsto r atTop atTop := h.round_era_tendsto.comp nearStart_tendsto
  have hrs (k : ℕ) : r k ≤ s k := round_mono C.N (Nat.le_succ _)
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono hrs hr
  have hpoly : PolyBound (fun n => 2*(n+6)^3) := ⟨2*6^3,3,fun n => by
    have := Nat.pow_le_pow_left (show n+6 ≤ 6*(n+1) by omega) 3; nlinarith [this]⟩
  filter_upwards [nearStart_tendsto.eventually (h.eventually_scale hj hd hN hL),
    nearStart_tendsto.eventually_ge_atTop (C.cut 0),depth_small,hr.eventually_ge_atTop 8,
    hr.eventually (hpoly.eventually_lt_pow_div (by decide : 0 < 2)),hs.eventually hspace,
    eventually_ge_atTop 1] with k hk hinit hd' hr₈ ht hL' hk₁
  have hscale := hk.2.1
  change (2^(k-depth k) : ℕ).log2 ≤ 9*2^(r k) at hscale
  rw [Nat.log2_two_pow] at hscale
  have hlog : k.log2 < r k+5 := by
    apply (Nat.log2_lt (by omega)).mpr; rw [pow_add]; norm_num
    have := Nat.one_le_two_pow (n := r k); omega
  have hdepth : depth k ≤ (r k+6)^3 := Nat.pow_le_pow_left (by omega : k.log2+1 ≤ r k+6) _
  have hwait : depth k ≤ C.L (s k) := by
    refine hdepth.trans (le_trans ?_ ((Nat.pow_le_pow_left (Nat.add_le_add_right (hrs k) 1) 4).trans hL'))
    calc (r k+6)^3 ≤ (2*(r k+1))^3 := Nat.pow_le_pow_left (by omega) _
         _ = 8*(r k+1)^3 := by ring
         _ ≤ (r k+1)*(r k+1)^3 := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  intro x hx hy; refine ⟨h.near_dyad hinit hwait hx hy,?_⟩
  have hz := ((C.cut_pos _).trans_le (hinit.trans hx)).ne'
  apply h.common_buffer (d := depth k) hinit hx
  · change x.log2 ≤ (2^(k-depth k) : ℕ).log2 + depth k; rw [Nat.log2_two_pow]
    have := (Nat.log2_lt hz).mpr hy; omega
  · have hr' : r k ≤ round C.N (C.era x) := round_mono C.N (C.era_mono hx)
    have hx' : 2*(r k+6)^3 < 2^(r k/2) := ht
    refine le_trans (by omega : depth k+depth k ≤ 2^(r k/2)) <|
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (c := 2) hr')).trans <|
      (C.pad_base_le _).trans (Nat.le_add_right ..)

end Calendar
/-! ## Fast evaluation at a binary scale

`era` has a simple flat maximum specification. For computation use `locate k`:
two bisections (round then slot), **no search up to `2^k` or even up to `k`** and
no attempt to decode huge ineligible flat indices. -/

private def bisect (f : ℕ → ℕ) (k lo hi : ℕ) : ℕ :=
  if lo+1 < hi then
    let m := (lo+hi)/2
    if f m ≤ k then bisect f k m hi else bisect f k lo m
  else lo
termination_by hi-lo
decreasing_by all_goals omega

private theorem bisect_spec (f : ℕ → ℕ) (k lo hi : ℕ) (hl : f lo ≤ k) (hr : k < f hi) (hlt : lo < hi) :
    let i := bisect f k lo hi
    lo ≤ i ∧ i < hi ∧ f i ≤ k ∧ k < f (i+1) := by
  rw [bisect]; dsimp only; split_ifs with h₁ h₂
  · obtain ⟨hle,hhi,hk,hk'⟩ := bisect_spec f k ((lo+hi)/2) hi h₂ hr (by omega)
    exact ⟨by omega,hhi,hk,hk'⟩
  · obtain ⟨hle,hhi,hk,hk'⟩ := bisect_spec f k lo ((lo+hi)/2) hl (by omega) (by omega)
    exact ⟨hle,by omega,hk,hk'⟩
  · have := show lo+1 = hi by omega
    exact ⟨le_rfl,hlt,hl,this ▸ hr⟩
termination_by hi-lo

namespace Calendar
private def headStamp (C : Calendar) (n : ℕ) := 2*C.A n 0 + C.pad n
private def slotStamp (C : Calendar) (n u : ℕ) :=
  if u < C.N n then 2*C.A n u + C.pad n + u*C.L n else C.headStamp (n+1)

/-- Locate the era at log scale `k` without constructing the physical site. -/
def locate (C : Calendar) (k : ℕ) :=
  if k < C.headStamp 0 then 0 else
    let n := bisect C.headStamp k 0 (k.log2+1)
    flat C.N n (bisect (C.slotStamp n) k 0 (C.N n))

private theorem headStamp_eq (C : Calendar) (n : ℕ) : C.headStamp n = C.κ (flat C.N n 0) := by
  rw [κ_flat C (C.N_pos n)]; simp [headStamp]

private theorem slotStamp_eq (C : Calendar) {n u : ℕ} (hu : u ≤ C.N n) : C.slotStamp n u = C.κ (flat C.N n u) := by
  rcases Nat.lt_or_eq_of_le hu with h|rfl
  · rw [κ_flat C h, slotStamp, if_pos h]
  · rw [slotStamp, if_neg (lt_irrefl _), headStamp_eq, flat, first_succ, Nat.add_zero, flat]

theorem Geometry.locate_correct {C : Calendar} {w : ℕ → ℕ} (h : C.Geometry w) (a : ℕ) :
    C.locate a.log2 = C.era a := by
  have hz : C.headStamp 0 = C.κ 0 := by simp [headStamp_eq C 0,flat]
  unfold locate
  split_ifs with hlow
  · apply Eq.symm; apply h.era_initial
    rcases eq_or_ne a 0 with rfl | ha; exact C.cut_pos _
    apply (Nat.log2_lt ha).mp; rwa [← hz]
  · let k := a.log2
    have hlo : C.headStamp 0 ≤ k := Nat.le_of_not_gt hlow
    have hhi : k < C.headStamp (k.log2+1) := by
      have := (h.band (k.log2+1) 0 (C.N_pos _)).1; have := Nat.lt_log2_self (n := k); unfold headStamp; omega
    let n := bisect C.headStamp k 0 (k.log2+1)
    obtain ⟨_,_,hs,ht⟩ := bisect_spec C.headStamp k 0 (k.log2+1) hlo hhi (by omega)
    have hs' : C.slotStamp n 0 ≤ k := by simpa [slotStamp,C.N_pos,headStamp,n] using hs
    have ht' : k < C.slotStamp n (C.N n) := by simpa [slotStamp,n] using ht
    let u := bisect (C.slotStamp n) k 0 (C.N n)
    obtain ⟨_,hu,huk,huk'⟩ := bisect_spec (C.slotStamp n) k 0 (C.N n) hs' ht' (C.N_pos n)
    change u < C.N n at hu; change C.slotStamp n u ≤ k at huk; change k < C.slotStamp n (u+1) at huk'
    rw [C.slotStamp_eq hu.le] at huk; rw [C.slotStamp_eq hu] at huk'
    have h₀ := hz ▸ hlo
    apply Nat.le_antisymm ((le_lastLE_iff h.κ_strictMono h₀).mpr huk)
    by_contra! hg
    exact huk'.not_ge ((le_lastLE_iff h.κ_strictMono h₀).mp (show flat C.N n (u+1) ≤ C.era a from hg))

/-- The normalized old-round counts are even summable, so the deterministic
six-width estimate can be summed over an unbounded number of rounds. -/
theorem Geometry.round_exposure_summable {C : Calendar} {level : ℕ → ℕ} (h : C.Geometry (width level))
    (hj : ∀ n, level n ≤ n) (hd : PolyBound (pieces level)) (hN : PolyBound C.N) (hL : PolyBound C.L)
    {labels : ℕ → ℕ} (ht : PolyBound labels) : Summable (fun n =>
    ((labels n * ∑ u ∈ range (C.N n), (C.macros (flat C.N n u)).card : ℕ):ℝ) / 2^(6*width level n)) := by
  have hid : PolyBound id := ⟨1,1,by simp⟩
  apply summable_geometric_two.of_norm_bounded_eventually_nat
  filter_upwards [h.round_exposure hj hd hN hL ht, hid.eventually_lt_pow_div (by decide : 0 < 2),
    pad_small hj hd hN hL 1] with n he hn hp
  have hx : n ≤ width level n := hn.le.trans <| le_trans
    ((Nat.pow_le_pow_right (by decide) (show n/2 ≤ (n+1)/2 by omega)).trans (C.pad_base_le _)) (by simpa using hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_pow, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n := 2) (by decide) hx)).trans he

end Calendar
end E66Time
