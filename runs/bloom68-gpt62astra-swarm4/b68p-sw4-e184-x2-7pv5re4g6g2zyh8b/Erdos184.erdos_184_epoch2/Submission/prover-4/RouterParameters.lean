import Mathlib

/-!
# Dyadic parameters for one large routing block

All sizes, powers, and divisions are natural numbers. Parameters are functions of the
block size `t`, and, where appropriate, the stopping round `i`. `Large t` is the only
size hypothesis. `Round t i` adds just `1 ≤ i ≤ J t`; in particular the user need not
supply any hypotheses about truncated subtraction, real logarithms, or rounding.
-/

namespace Erdos184.Router.Dyadic

def k (t : ℕ) := t.log2
def j (t : ℕ) := (k t).log2
def J0 : ℕ := 100000
def Large (t : ℕ) : Prop := J0 ≤ j t

def H : ℕ := 2 ^ 512
def J (t : ℕ) := j t / 32 + 1

structure Round (t i : ℕ) : Prop where
  large : Large t
  one_le : 1 ≤ i
  le_J : i ≤ J t

/-- Minimum degree in the original dense set. -/
def δ (t : ℕ) : ℕ := 2 ^ (k t - 10 * j t)
/-- Hit quota in the first (core) sample. -/
def d0 (t : ℕ) : ℕ := 2 ^ (k t - 40 * j t)
/-- The integer supplied to robust-core extraction, not the logarithm `k`. -/
def coreK (t : ℕ) : ℕ := 2 ^ (k t - 41 * j t)
def coreFloor (t : ℕ) : ℕ := 2 ^ (k t - 50 * j t)
def first (t : ℕ) : ℕ := 2 ^ (k t - 11 * j t)
def D (t : ℕ) : ℕ := 2 ^ (50 * j t)
def M (t : ℕ) : ℕ := 2 ^ (2 * k t - 90 * j t)

def u (t i : ℕ) := 1000 * j t * 8 ^ (i - 1)
def a (t i : ℕ) : ℕ := 2 ^ (k t - u t i)
def aout (t i : ℕ) : ℕ := 2 ^ (k t - 8 * u t i)
def sigma (t i : ℕ) : ℕ := 2 ^ (k t - 2 * u t i)
def gate (t i : ℕ) : ℕ := 2 ^ (k t - u t i - 20 * j t)

/-- Block sizes for greedy multitransversals, with common log multiplier `k t + 1`. -/
def coreB (t : ℕ) : ℕ := 2 ^ (10 * j t + 1)
def b (t i : ℕ) : ℕ := 2 ^ (u t i + 1)
def coreSample (t : ℕ) : ℕ := 2 ^ (k t - 15 * j t)
def attSample (t : ℕ) : ℕ := 2 ^ (k t - 17 * j t)

def batchSize (t i : ℕ) := sigma t i / (100 * D t)
/-- A common allowance for all previously used and newly requested route edges. -/
def useBudget (t i : ℕ) := 1024 * (t * aout t i * D t)

variable {t i : ℕ}

private theorem pow_le {x y : ℕ} (h : x ≤ y) : (2 : ℕ) ^ x ≤ 2 ^ y :=
  Nat.pow_le_pow_right (by decide) h

-- After replacing factors by powers of two, only linear exponent comparisons remain.
local macro "exponents" : tactic =>
  `(tactic| (simp only [← pow_mul, ← pow_add]; apply pow_le; omega))

theorem t_lt (t : ℕ) : t < 2 ^ (k t + 1) := Nat.lt_log2_self

theorem k_lt (t : ℕ) : k t < 2 ^ (j t + 1) := Nat.lt_log2_self

theorem Large.j_ge (h : Large t) : 100000 ≤ j t := h

theorem Large.k_window (h : Large t) : 2 ^ j t ≤ k t ∧ k t < 2 ^ (j t + 1) := by
  have := h.j_ge
  have : j t ≤ k t := Nat.log2_le_self _
  exact ⟨Nat.log2_self_le (by omega : k t ≠ 0), k_lt _⟩

theorem Large.t_window (h : Large t) : 2 ^ k t ≤ t ∧ t < 2 ^ (k t + 1) := by
  have := h.j_ge
  have hjk : j t ≤ k t := Nat.log2_le_self _
  have hkt : k t ≤ t := Nat.log2_le_self _
  exact ⟨Nat.log2_self_le (by omega : t ≠ 0), t_lt _⟩

private theorem loglog_iff {c : ℕ} (hc : 0 < c) : c ≤ j t ↔ 2 ^ (2 ^ c) ≤ t := by
  have hjk : j t ≤ k t := Nat.log2_le_self _
  have hkt : k t ≤ t := Nat.log2_le_self _
  constructor
  · intro h
    exact (Nat.le_log2 (by omega : t ≠ 0)).mp ((Nat.le_log2 (by omega : k t ≠ 0)).mp h)
  · intro ht
    have ht' : 0 < t := (Nat.two_pow_pos _).trans_le ht
    have hk : 2 ^ c ≤ k t := (Nat.le_log2 ht'.ne').mpr ht
    exact (Nat.le_log2 ((Nat.two_pow_pos _).trans_le hk).ne').mpr hk

/-- Explicit cutoff; the enormous power is never evaluated. -/
theorem large_iff : Large t ↔ 2 ^ (2 ^ J0) ≤ t := loglog_iff (c := J0) (by decide)

@[simp] theorem u_one (t : ℕ) : u t 1 = 1000 * j t := by simp [u]

theorem u_succ (hi : 1 ≤ i) : u t (i + 1) = 8 * u t i := by
  cases i with
  | zero => omega
  | succ n => simp only [u, Nat.add_sub_cancel, pow_succ]; ring

theorem a_succ (hi : 1 ≤ i) : a t (i + 1) = aout t i := by rw [a, u_succ hi, aout]

theorem u_mono (t : ℕ) : Monotone (u t) := fun _ _ hij =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hij 1))

theorem a_antitone (t : ℕ) : Antitone (a t) := fun _ _ hij =>
  pow_le (Nat.sub_le_sub_left (u_mono t hij) _)

theorem u_min (t i : ℕ) : 1000 * j t ≤ u t i := by
  simpa only [u, Nat.mul_one] using Nat.mul_le_mul_left (1000 * j t)
    (Nat.one_le_pow (i - 1) 8 (by decide))

/-- Pay for the polynomial factor `64000*j` with `16 + j/2 + 2` exponent bits;
`8^(i-1)` costs at most `3*(j/32)` more bits. Even their sum fits in `j`. -/
theorem u_room (h : Large t) (hi : i ≤ J t) : 64 * u t i ≤ k t := by
  have hj := h.j_ge
  have hd := Nat.lt_two_pow_self (n := j t / 2)
  have hpoly : j t ≤ 2 ^ (j t / 2 + 2) := by rw [pow_add]; omega
  change i ≤ j t / 32 + 1 at hi
  calc
    64 * u t i = (64 * 1000) * j t * 8 ^ (i - 1) := by unfold u; ac_rfl
    _ ≤ 2 ^ 16 * 2 ^ (j t / 2 + 2) * ((2 ^ 3) ^ (i - 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hpoly)
    _ ≤ 2 ^ j t := by exponents
    _ ≤ k t := h.k_window.1

theorem Round.room (h : Round t i) : 64 * u t i ≤ k t := u_room h.large h.le_J

theorem Large.linear_room (h : Large t) : 64000 * j t ≤ k t := by
  have hh := u_room (i := 1) h (by unfold J; omega)
  rw [u_one, ← Nat.mul_assoc] at hh
  exact hh

/-- Every natural subtraction in the layer, quota, and bulk exponents has room. -/
theorem Round.exponent_room (h : Round t i) :
    8 * u t i ≤ k t ∧ u t i + 20 * j t ≤ k t ∧
    2 * u t i + 50 * j t + 7 ≤ k t ∧ 90 * j t ≤ 2 * k t := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  omega

/-- The strict inequality used by the basin stopping theorem. -/
theorem Large.growth (h : Large t) : t < H ^ J t * first t := by
  have hj := h.j_ge
  have hk := h.linear_room
  apply (t_lt t).trans_le
  unfold H J first
  exponents

/-! ## The two samples and the seed for the first layer -/

private theorem scaled_pow {c e x y : ℕ} (hc : c ≤ 2 ^ e) (he : e + x ≤ y) :
    c * 2 ^ x ≤ 2 ^ y := (Nat.mul_le_mul_right _ hc).trans (by exponents)

private theorem cover_pow (t v : ℕ) : t ≤ 2 ^ (k t - v) * 2 ^ (v + 1) :=
  (t_lt t).le.trans (by exponents)

private theorem hit_cost {x v z : ℕ} (he : 1 + x + (v + 1) + (j t + 1) ≤ z) :
    2 * 2 ^ x * 2 ^ (v + 1) * (k t + 1) ≤ 2 ^ z := calc
  _ ≤ 2 ^ 1 * 2 ^ x * 2 ^ (v + 1) * 2 ^ (j t + 1) := Nat.mul_le_mul_left _ (k_lt t)
  _ ≤ _ := by exponents

/-- The numerical hypotheses of `Router.exists_multitransversal_pow`, with `r = k t + 1`.
The ambient size and the number of sets can each be any number at most `t`. -/
structure HitArgs (t s quota block : ℕ) : Prop where
  pos : 0 < s
  twice : 2 * quota ≤ s
  cover : t ≤ s * block
  count : t < 2 ^ (k t + 1)

theorem Large.core_hit (h : Large t) : HitArgs t (δ t) (d0 t) (coreB t) := by
  have := h.linear_room
  have := h.j_ge
  exact ⟨Nat.two_pow_pos _, scaled_pow (e := 1) (by decide) (by omega),
    cover_pow t _, t_lt _⟩

theorem Large.core_cost (h : Large t) :
    2 * d0 t * coreB t * (k t + 1) ≤ coreSample t := by
  have := h.linear_room
  have := h.j_ge
  apply hit_cost
  omega

theorem Round.att_hit (h : Round t i) : HitArgs t (a t i) (gate t i) (b t i) := by
  have := h.exponent_room
  have := h.large.j_ge
  exact ⟨Nat.two_pow_pos _, scaled_pow (e := 1) (by decide) (by omega), cover_pow t _, t_lt _⟩

theorem Round.att_cost (h : Round t i) :
    2 * gate t i * b t i * (k t + 1) ≤ attSample t := by
  have := h.exponent_room
  have := h.large.j_ge
  apply hit_cost
  omega

theorem attSample_le_coreSample (t : ℕ) : attSample t ≤ coreSample t :=
  pow_le (Nat.sub_le_sub_left (by omega : 15 * j t ≤ 17 * j t) _)

theorem Large.sample_small (h : Large t) : 1000 * coreSample t ≤ first t := by
  have := h.linear_room
  have := h.j_ge
  exact scaled_pow (e := 10) (by decide) (by omega)

theorem Large.att_small (h : Large t) : 1000 * attSample t ≤ first t :=
  (Nat.mul_le_mul_left _ (attSample_le_coreSample t)).trans h.sample_small

theorem coreK_pos (t : ℕ) : 0 < coreK t := Nat.two_pow_pos _

theorem coreFloor_le (t : ℕ) : coreFloor t ≤ coreK t :=
  pow_le (Nat.sub_le_sub_left (by omega : 41 * j t ≤ 50 * j t) _)

theorem Large.core_degree (h : Large t) : 32 * coreK t ≤ d0 t := by
  have := h.linear_room
  have := h.j_ge
  exact scaled_pow (e := 5) (by decide) (by omega)

theorem Large.cut_capacity (h : Large t) : M t ≤ 8 * coreK t * coreK t := by
  have := h.linear_room
  change 2 ^ (2 * k t - 90 * j t) ≤ 2 ^ 3 * 2 ^ (k t - 41 * j t) * 2 ^ (k t - 41 * j t)
  exponents

theorem Large.first_le_quarter (h : Large t) : first t ≤ δ t / 4 := by
  have := h.linear_room
  have := h.j_ge
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [Nat.mul_comm]
  exact scaled_pow (e := 2) (by decide) (by omega)

/-- Stronger than the seed budget with coefficient `δ/4`: `first` itself suffices. -/
theorem Large.first_budget (h : Large t) : t * a t 1 ≤ first t * coreFloor t := by
  have := h.linear_room
  have := h.j_ge
  apply (Nat.mul_le_mul_right _ (t_lt t).le).trans
  simp only [a, u_one, first, coreFloor]
  exponents

theorem Large.first_quarter_budget (h : Large t) : t * a t 1 ≤ δ t / 4 * coreFloor t :=
  h.first_budget.trans (Nat.mul_le_mul_right _ h.first_le_quarter)

/-- A radius bound for any extracted core of order `p ≤ t` and endpoint levels at most `J`. -/
theorem Large.route_length (h : Large t) {p x y : ℕ} (hp : p ≤ t) (hx : x ≤ J t) (hy : y ≤ J t) :
    x + y + 3 * (p / (2 * coreK t)) ≤ D t := by
  have hj := h.j_ge
  have hdiv : p / (2 * coreK t) ≤ 2 ^ (41 * j t) := by
    apply Nat.div_le_of_le_mul
    apply (hp.trans (t_lt t).le).trans
    change 2 ^ (k t + 1) ≤ 2 ^ 1 * 2 ^ (k t - 41 * j t) * 2 ^ (41 * j t)
    exponents
  have hJ : J t ≤ 2 ^ (41 * j t) := calc
    J t ≤ j t + 1 := by unfold J; omega
    _ ≤ 2 ^ j t := Nat.lt_two_pow_self
    _ ≤ _ := pow_le (by omega)
  calc
    _ ≤ 2 ^ 3 * 2 ^ (41 * j t) := by omega
    _ ≤ D t := by unfold D; exponents

/-! ## Capacities after stopping -/

theorem sigma_pos (t i : ℕ) : 0 < sigma t i := Nat.two_pow_pos _
theorem D_pos (t : ℕ) : 0 < D t := Nat.two_pow_pos _

theorem aout_le_sigma (t i : ℕ) : aout t i ≤ sigma t i :=
  pow_le (Nat.sub_le_sub_left (by omega : 2 * u t i ≤ 8 * u t i) _)

theorem sigma_le_attSample (t i : ℕ) : sigma t i ≤ attSample t := by
  have := u_min t i
  exact pow_le (Nat.sub_le_sub_left (by omega : 17 * j t ≤ 2 * u t i) _)

theorem Round.length_room (h : Round t i) : 2 ^ 20 * D t ≤ sigma t i := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  unfold D sigma
  exponents

theorem Round.length_le_sigma (h : Round t i) : D t ≤ sigma t i := by
  have := h.length_room
  omega

theorem Round.gate_room (h : Round t i) : 1000 * sigma t i ≤ gate t i := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  exact scaled_pow (e := 10) (by decide) (by omega)

theorem Round.core_room (h : Round t i) : 1000 * sigma t i ≤ coreK t := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  exact scaled_pow (e := 10) (by decide) (by omega)

/-- The external degree cap and the threshold for used edges need not be identical:
there is room for several families with bounded terminal load. -/
theorem Round.route_threshold (h : Round t i) {s : ℕ}
    (hs : sigma t i ≤ s) (hs' : s ≤ 256 * sigma t i) :
    0 < s ∧ s ≤ coreK t ∧ 3 * s < gate t i := by
  have := sigma_pos t i
  have := h.gate_room
  have := h.core_room
  omega

private theorem volume_pow {e z : ℕ}
    (hz : e + (k t + 1 + (k t - 8 * u t i) + 50 * j t) ≤ z) :
    2 ^ e * (t * aout t i * D t) ≤ 2 ^ z := calc
  _ ≤ 2 ^ e * (2 ^ (k t + 1) * aout t i * D t) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (t_lt t).le))
  _ ≤ _ := by unfold aout D; exponents

/-- Even a million times the external route-edge volume fits in the square capacity. -/
theorem Round.external_scaled (h : Round t i) :
    2 ^ 20 * (t * aout t i * D t) ≤ sigma t i * sigma t i := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  unfold sigma
  rw [← pow_add]
  exact volume_pow (by omega)

theorem Round.external_capacity (h : Round t i) :
    t * aout t i * D t ≤ (sigma t i * sigma t i) / 2 ^ 20 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_comm ..).trans_le h.external_scaled)

/-- Usable directly with `hot.card * sigma ≤ t * aout`, without floor division. -/
theorem Round.hot_scaled (h : Round t i) {n : ℕ} (hn : n * sigma t i ≤ t * aout t i) :
    n * (2 ^ 20 * D t) ≤ sigma t i := by
  apply Nat.le_of_mul_le_mul_right (c := sigma t i) _ (sigma_pos t i)
  calc
    _ = 2 ^ 20 * (n * sigma t i * D t) := by ac_rfl
    _ ≤ 2 ^ 20 * (t * aout t i * D t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
    _ ≤ _ := h.external_scaled

theorem Round.hot_quotient (h : Round t i) :
    t * aout t i / sigma t i ≤ sigma t i / (2 ^ 20 * D t) :=
  (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (D_pos t))).mpr
    (h.hot_scaled (Nat.div_mul_le_self ..))

theorem Round.used_square (h : Round t i) : 2 * useBudget t i ≤ sigma t i * sigma t i := by
  have := h.external_scaled
  unfold useBudget
  omega

/-- At most `sigma/256` vertices can have used degree at least `sigma`, even after
spending the full edge allowance (`n*sigma ≤ 2*F` is the incidence bound). -/
theorem Round.high_load (h : Round t i) {n F : ℕ} (hF : F ≤ useBudget t i)
    (hn : n * sigma t i ≤ 2 * F) : 256 * n ≤ sigma t i := by
  apply Nat.le_of_mul_le_mul_right (c := sigma t i) _ (sigma_pos t i)
  have := h.external_scaled
  unfold useBudget at hF
  rw [Nat.mul_assoc]
  omega

/-- Simultaneous edge/vertex deletions are tiny even relative to the *bulk* cut capacity. -/
theorem Round.bulk_slack (h : Round t i) :
    1024 * (1000 * sigma t i * t + useBudget t i) ≤ M t := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  have he : 2 ^ 21 * (t * aout t i * D t) ≤ M t := volume_pow (by omega)
  have hv : 2 ^ 21 * (sigma t i * t) ≤ M t := calc
    _ ≤ 2 ^ 21 * (sigma t i * 2 ^ (k t + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (t_lt t).le)
    _ ≤ _ := by unfold sigma M; exponents
  unfold useBudget
  rw [Nat.mul_assoc 1000]
  omega

/-- Example way to share the allowance evenly between previous and new families. -/
theorem cost_le_useBudget {F n : ℕ} (hF : F ≤ 512 * (t * aout t i * D t))
    (hn : n ≤ 512 * (t * aout t i)) : F + n * D t ≤ useBudget t i := by
  have hh := Nat.mul_le_mul_right (D t) hn
  rw [Nat.mul_assoc 512] at hh
  unfold useBudget
  omega

/-- The two deletion budgets in `GatewayCore.routeFamily`, for any chosen routing
threshold between the external cap and 256 times that cap. -/
theorem Round.route_budgets (h : Round t i) {F n p s : ℕ}
    (huse : F + n * D t ≤ useBudget t i) (hp : p ≤ t)
    (hs : sigma t i ≤ s) (hs' : s ≤ 256 * sigma t i) :
    2 * (F + n * D t) ≤ s * s ∧ F + n * D t + p * (2 * s) ≤ 8 * coreK t * coreK t := by
  refine ⟨((Nat.mul_le_mul_left 2 huse).trans h.used_square).trans (Nat.mul_le_mul hs hs), ?_⟩
  have hv : p * (2 * s) ≤ 1000 * sigma t i * t := calc
    _ ≤ t * (1000 * sigma t i) := Nat.mul_le_mul hp (by omega)
    _ = _ := Nat.mul_comm ..
  apply le_trans _ h.large.cut_capacity
  have := h.bulk_slack
  omega

/-! ## Batching and retention -/

/-- A *positive* dyadic lower bound on the floor `sigma/(100*D)`. Rounding down is
harmless here; no parity or divisibility hypothesis on `100*D` is needed. -/
theorem Round.batch_floor (h : Round t i) :
    2 ^ (k t - 2 * u t i - 50 * j t - 7) ≤ batchSize t i := by
  have := h.exponent_room
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 100) (D_pos t))).mpr
  calc
    _ ≤ 2 ^ (k t - 2 * u t i - 50 * j t - 7) * (2 ^ 7 * D t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := by unfold sigma D; exponents

theorem Round.batch_pos (h : Round t i) : 0 < batchSize t i :=
  (Nat.two_pow_pos _).trans_le h.batch_floor

/-- Each path has at most `D+1` support vertices (not just `D`). -/
theorem batch_support (t i : ℕ) : batchSize t i * (D t + 1) ≤ sigma t i := by
  have := D_pos t
  exact (Nat.mul_le_mul_left _ (by omega : D t + 1 ≤ 100 * D t)).trans (Nat.div_mul_le_self ..)

theorem Round.batch_quotient (h : Round t i) {q : ℕ} (hq : q ≤ t * aout t i) :
    q / batchSize t i ≤ sigma t i := by
  have := h.room
  have := u_min t i
  have := h.large.j_ge
  apply Nat.div_le_of_le_mul
  calc
    q ≤ 2 ^ (k t + 1) * aout t i := hq.trans (Nat.mul_le_mul_right _ (t_lt t).le)
    _ ≤ 2 ^ (k t - 2 * u t i - 50 * j t - 7) * sigma t i := by
      unfold aout sigma
      exponents
    _ ≤ _ := Nat.mul_le_mul_right _ h.batch_floor

/-- Stronger than the count in `RouterBatch.pathBatch_count`: even charging the full
incidence count `q` rather than `q/2`, the number of batches is at most `first/100`. -/
theorem Round.batch_count (h : Round t i) {q : ℕ} (hq : q ≤ t * aout t i) :
    100 * (3 * sigma t i + 1 + q / batchSize t i) ≤ first t := by
  have := h.batch_quotient hq
  have := sigma_pos t i
  have := sigma_le_attSample t i
  have := h.large.att_small
  omega

theorem Round.pathBatch_count (h : Round t i) {q : ℕ} (hq : q ≤ t * aout t i) :
    3 * sigma t i + 1 + q / (2 * batchSize t i) ≤ first t := by
  have := h.batch_count hq
  have := Nat.div_le_div_left (a := q) (by omega : batchSize t i ≤ 2 * batchSize t i) h.batch_pos
  omega

theorem Large.first_degree (h : Large t) : 2 * first t ≤ δ t := by
  have := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp h.first_le_quarter
  omega

/-- Both samples *and* all hot exterior columns combined still mark at most one percent
of the guaranteed first layer. Marked vertices need not be removed as relays. -/
theorem Round.marked_budget (h : Round t i) {p z hot : ℕ} (hp : p ≤ coreSample t)
    (hz : z ≤ attSample t) (hh : hot * sigma t i ≤ t * aout t i) :
    100 * (p + z + hot) ≤ first t := by
  have hpos : 1 ≤ 2 ^ 20 * D t := Nat.mul_pos (by decide) (D_pos t)
  have hhot : hot ≤ sigma t i := (Nat.le_mul_of_pos_right hot hpos).trans (h.hot_scaled hh)
  have := sigma_le_attSample t i
  have := attSample_le_coreSample t
  have := h.large.sample_small
  omega

/-- The exact expression in `Client.Reserve.marked_card_le`, with its `sigma+1` floor. -/
theorem Round.marked_cost (h : Round t i) {p n : ℕ} (hp : p ≤ coreSample t) (hn : n ≤ t) :
    100 * (p + 2 * gate t i * b t i * (k t + 1) + n * a t (i + 1) / (sigma t i + 1)) ≤ first t := by
  rw [a_succ h.one_le]
  apply h.marked_budget hp h.att_cost
  exact ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)).trans
    (Nat.mul_le_mul_right _ hn)

/-- Even if one actually forbids every hot external column, every high-used-degree
vertex, and the support of a batch, the remaining gate quota still exceeds `3*s`. -/
theorem Round.gates_after_loss (h : Round t i) {hot heavy B s : ℕ}
    (hh : hot * sigma t i ≤ t * aout t i) (hu : heavy * sigma t i ≤ 2 * useBudget t i)
    (hB : B ≤ batchSize t i * (D t + 1)) (hs : s ≤ 256 * sigma t i) :
    3 * s < gate t i - (hot + heavy + B) := by
  have hpos : 1 ≤ 2 ^ 20 * D t := Nat.mul_pos (by decide) (D_pos t)
  have hhot := (Nat.le_mul_of_pos_right hot hpos).trans (h.hot_scaled hh)
  have := h.high_load le_rfl hu
  have := hB.trans (batch_support t i)
  have := h.gate_room
  have := sigma_pos t i
  omega

end Erdos184.Router.Dyadic
