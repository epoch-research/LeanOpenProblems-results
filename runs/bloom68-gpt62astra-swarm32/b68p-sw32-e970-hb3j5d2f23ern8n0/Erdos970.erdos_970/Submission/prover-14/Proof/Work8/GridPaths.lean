import Submission.Proof.Work8.GridBase
import Submission.Proof.W31.Paths

/-! # Full prime dyads for positive passed endpoints

The path is a member of `Pass31.State.targetPaths`, in **descent** order. A dyad
is always the whole bin with index `Nat.log2 p`, not the intersection of that
bin with a path constraint. All powers of `L` below are real powers.
-/

namespace Box8
open Pass31 Real

/-- Iterating the half-level bound along the actual passed edges. -/
theorem ell_le_pow_length_end {s : State} {ps : List ℕ} (h : Passes s ps) :
    s.ell ≤ (2 : ℝ)^ps.length * (endState s ps).ell := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := passes_cons.mp h
    calc
      s.ell ≤ 2 * (s.child p).ell := by linarith only [ell_half_le_child hp]
      _ ≤ 2 * ((2 : ℝ)^ps.length * (endState (s.child p) ps).ell) := by
        exact mul_le_mul_of_nonneg_left (ih ht) (by norm_num)
      _ = _ := by rw [List.length_cons, pow_succ, endState_cons]; ring

/-- A uniform log-price for each edge is charged in addition to the terminal level. -/
theorem length_cost_add_end_le {s : State} {ps : List ℕ} {c : ℝ} (h : Passes s ps)
    (hc : ∀ p ∈ ps, c ≤ log p) : (ps.length : ℝ)*c + (endState s ps).ell ≤ s.ell := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := passes_cons.mp h
    have htail := ih ht (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    rw [ell_child hp] at htail
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, endState_cons]
    linarith only [htail, hc p List.mem_cons_self]

/-- Even allowing the empty path, the final cutoff is at most each chosen prime. -/
theorem end_w_le_mem {s : State} {ps : List ℕ} (h : Passes s ps) :
    ∀ p ∈ ps, (endState s ps).w ≤ p := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    have ht := (passes_cons.mp h).2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ht.endState_w_le
    · exact ih ht q hq

/-- The last-prime window at a target gives a lower log-price on *every* edge. -/
theorem targetPath_min_log {s : State} {ps : List ℕ} {t : ℝ}
    (h : ps ∈ s.targetPaths t) {p : ℕ} (hp : p ∈ ps) : 0.44*t < log p := by
  obtain ⟨hpass, ht⟩ := mem_targetPaths.mp h
  have hle : log (endState s ps).w ≤ log p := log_le_log ht.w_pos (by
    exact_mod_cast end_w_le_mem hpass p hp)
  linarith only [ht.le_ell, ht.window_lo, hle]

theorem targetPath_length_cost {s : State} {ps : List ℕ} {t : ℝ}
    (h : ps ∈ s.targetPaths t) : (ps.length : ℝ)*(0.44*t) ≤ s.ell := by
  obtain ⟨hpass, ht⟩ := mem_targetPaths.mp h
  have he := length_cost_add_end_le hpass (fun _ hp => (targetPath_min_log h hp).le)
  linarith only [he, ht.ell_pos]

private theorem bin_edges {p : ℕ} (hp : 0 < p) :
    (2 : ℝ)^p.log2 ≤ p ∧ (p : ℝ) < (2 : ℝ)^(p.log2 + 1) := by
  rw [Nat.log2_eq_log_two]
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 hp.ne',
    by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two p⟩

/-- The actual coordinate belongs to the complete enumeration of its prime bin. -/
theorem prime_mem_own_dyad {p : ℕ} (hp : p.Prime) : p ∈ primeDyad p.log2 := by
  rw [primeDyad, Finset.mem_filter, Finset.mem_Ico, Nat.log2_eq_log_two]
  exact ⟨⟨Nat.pow_log_le_self 2 hp.ne_zero, Nat.lt_pow_succ_log_self Nat.one_lt_two p⟩, hp⟩

/-- The `0.04 t` slack pays a factor of two at *both* ends. The upper
log-price is at most `0.46 * 1.1 * t`, not `0.46 * t`. -/
private theorem target_dyad_room {e : State} {L T : ℝ} (hL : 0 < L)
    (hroom : log 2 ≤ 0.04*(T*log L)) (ht : Target (T*log L) e) :
    2 * L^(0.40*T) < (e.w : ℝ) ∧ 2 * (e.w : ℝ) < L^(0.60*T) := by
  have ht0 : 0 < T*log L := by linarith only [hroom, log_pos (by norm_num : (1 : ℝ) < 2)]
  constructor
  · apply (log_lt_log_iff (mul_pos (by norm_num) (rpow_pos_of_pos hL _)) ht.w_pos).mp
    rw [log_mul (by norm_num) (rpow_pos_of_pos hL _).ne', log_rpow hL]
    linarith only [hroom, ht.le_ell, ht.window_lo]
  · apply (log_lt_log_iff (mul_pos (by norm_num) ht.w_pos) (rpow_pos_of_pos hL _)).mp
    rw [log_mul (by norm_num) ht.w_pos.ne', log_rpow hL]
    linarith only [hroom, ht.ell_le, ht.window_hi, ht0]

/-- Certificate for one actual endpoint, with root-independent length parameters.
The dyad bounds apply to bin **edges**, hence also to any fresh sample from the bin.
Use `passed.prime`, `passed.decreasing` for the W31 prime/order facts. -/
structure GridPathShape (L T : ℝ) (Hmin Hmax : ℕ) (s : State) (ps : List ℕ) : Prop where
  good : s.Good
  passed : Passes s ps
  target : Target (T*log L) (endState s ps)
  length_lo : Hmin + 1 ≤ ps.length
  length_hi : ps.length ≤ Hmax
  dyad_lo : ∀ p ∈ ps, L^(0.40*T) ≤ (2 : ℝ)^p.log2
  last_dyad_hi : (2 : ℝ)^((endState s ps).w.log2 + 1) ≤ L^(0.60*T)

/-- Finite shape test: dyadic padding, a strict separation from all paths of
length at most `Hmin`, and a root budget for `Hmax` edges. There is no separate
hypothesis that the path has a last element or that the path variables are prime. -/
theorem gridPathShape_of_mem {s : State} {ps : List ℕ} {L T : ℝ} {Hmin Hmax : ℕ}
    (hs : s.Good) (hL : 0 < L) (hroom : log 2 ≤ 0.04*(T*log L))
    (hdeep : (2 : ℝ)^Hmin * (1.1*(T*log L)) < s.ell)
    (hbudget : s.ell ≤ (Hmax : ℝ)*(0.44*(T*log L)))
    (h : ps ∈ s.targetPaths (T*log L)) : GridPathShape L T Hmin Hmax s ps := by
  obtain ⟨hpass, ht⟩ := mem_targetPaths.mp h
  obtain ⟨hlo, hhi⟩ := target_dyad_room hL hroom ht
  refine ⟨hs, hpass, ht, ?_, ?_, ?_, ?_⟩
  · by_contra! hshort
    have hlen : ps.length ≤ Hmin := by omega
    exact hdeep.not_ge <| (ell_le_pow_length_end hpass).trans <| mul_le_mul
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlen) ht.ell_le ht.ell_pos.le
      (by positivity)
  · have hc : 0 < 0.44*(T*log L) := by
      linarith only [hroom, log_pos (by norm_num : (1 : ℝ) < 2)]
    exact_mod_cast (le_of_mul_le_mul_right ((targetPath_length_cost h).trans hbudget) hc)
  · intro p hp
    have hedges := bin_edges (hpass.prime p hp).pos
    have hle : ((endState s ps).w : ℝ) ≤ p := by exact_mod_cast end_w_le_mem hpass p hp
    rw [pow_succ] at hedges
    linarith only [hlo, hle, hedges.2]
  · have hedge := (bin_edges (Nat.cast_pos.mp ht.w_pos)).1
    rw [pow_succ]
    linarith only [hedge, hhi]

namespace GridPathShape
variable {L T B : ℝ} {Hmin Hmax : ℕ} {s : State} {ps : List ℕ}

theorem ne_nil (g : GridPathShape L T Hmin Hmax s ps) : ps ≠ [] := by
  rintro rfl
  simpa using g.length_lo

/-- Positive endpoint from a minus root means an even number of passed steps. -/
theorem even_of_minus (g : GridPathShape L T Hmin Hmax s ps) (hσ : s.σ = false) :
    Even ps.length := by
  have hc := g.target.phase
  rw [endState_σ, hσ, Bool.false_xor] at hc
  rw [Nat.even_iff, Nat.mod_two_of_bodd, hc]
  rfl

theorem end_eq_last (g : GridPathShape L T Hmin Hmax s ps) :
    (endState s ps).w = ps.getLast g.ne_nil := by
  rw [endState_w, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast g.ne_nil]
  rfl

theorem lt_level (g : GridPathShape L T Hmin Hmax s ps) {p : ℕ} (hp : p ∈ ps) :
    (p : ℝ) < s.E := lt_of_lt_of_le (by exact_mod_cast g.passed.lt_w p hp) g.good.2

theorem length_estimates (g : GridPathShape L T Hmin Hmax s ps) :
    s.ell ≤ (2 : ℝ)^ps.length * (endState s ps).ell ∧
    (ps.length : ℝ)*(0.44*(T*log L)) ≤ s.ell :=
  ⟨ell_le_pow_length_end g.passed, targetPath_length_cost (mem_targetPaths.mpr ⟨g.passed, g.target⟩)⟩

/-- Both bin edges of every coordinate of `key`; no support mask on the bin. -/
theorem key_edges (g : GridPathShape L T Hmin Hmax s ps) {j b : ℕ}
    (hb : b ∈ (key (ps,j)).1) :
    L^(0.40*T) ≤ (2 : ℝ)^b ∧ (2 : ℝ)^(b+1) < 2*s.E := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  refine ⟨g.dyad_lo p hp, ?_⟩
  rw [pow_succ]
  linarith only [(bin_edges (g.passed.prime p hp).pos).1, g.lt_level hp]

/-- The final coordinate of the actual grouping key is the small target bin.
Equal or overlapping bin choices require no extra ordering restrictions. -/
theorem key_split (g : GridPathShape L T Hmin Hmax s ps) (j : ℕ) :
    (key (ps,j)).1 = ps.dropLast.map Nat.log2 ++ [(endState s ps).w.log2] := by
  rw [g.end_eq_last]
  simpa only [key, List.map_append, List.map_cons, List.map_nil] using
    (congrArg (List.map Nat.log2) (List.dropLast_append_getLast g.ne_nil)).symm

/-- In particular the **whole** final dyad lies in the common power band. -/
theorem last_band (g : GridPathShape L T Hmin Hmax s ps) {q : ℕ}
    (hq : q ∈ primeDyad (ps.getLast g.ne_nil).log2) :
    L^(0.40*T) ≤ (q : ℝ) ∧ (q : ℝ) ≤ L^(0.60*T) := by
  have hq' := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
  have hi := g.last_dyad_hi
  rw [g.end_eq_last] at hi
  exact ⟨(g.dyad_lo _ (List.getLast_mem _)).trans (by exact_mod_cast hq'.1),
    (le_of_lt (by exact_mod_cast hq'.2)).trans hi⟩

/-- Capacity at the micro scale. The factor `4` pays for the full bin (a
factor of two) and the upper micro-root bound (another factor of two). -/
theorem catalog_band (g : GridPathShape L T Hmin Hmax s ps) (hE : s.E ≤ 2*L^(1.1*B))
    {j b q : ℕ} (hb : b ∈ (key (ps,j)).1) (hq : q ∈ primeDyad b) :
    L^(0.40*T) ≤ (q : ℝ) ∧ (q : ℝ) < 4*L^(1.1*B) := by
  have hq' := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
  obtain ⟨hlo, hhi⟩ := g.key_edges hb
  refine ⟨hlo.trans (by exact_mod_cast hq'.1), ?_⟩
  have hu : (q : ℝ) < (2 : ℝ)^(b+1) := by exact_mod_cast hq'.2
  linarith only [hu, hhi, hE]

end GridPathShape

/-- The usual integer micro level and real sieving cutoff, rounded exactly as
in `Pass31.RealPasses`, give a good minus root. -/
theorem good_microRoot_of_window {M : ℕ} {w : ℝ} (hM : 2 ≤ M)
    (hwlo : (M : ℝ)^(0.43 : ℝ) ≤ w) (hwhi : w ≤ √(M : ℝ)) :
    (State.mk M ⌈w⌉₊ false).Good := by
  have h1 : (1 : ℝ) < M := by exact_mod_cast hM
  have hw : 1 < w := (one_lt_rpow h1 (by norm_num : (0 : ℝ) < 0.43)).trans_le hwlo
  exact ⟨Nat.lt_ceil.mpr (by simpa using hw), by
    change (⌈w⌉₊ : ℝ) ≤ M
    exact_mod_cast (Nat.ceil_le.mpr (hwhi.trans (sqrt_le_self_iff.mpr (Or.inr h1.le))) : ⌈w⌉₊ ≤ M)⟩

/-- `B` can be chosen *after* the desired arity. The displayed onset for `L`
is independent even of `B`. Neither the cutoff window nor the phase at the
root is needed once goodness is known. -/
theorem micro_gridPathShape {s : State} {ps : List ℕ} {L T B : ℝ} {Hmin : ℕ}
    (hT : 0 < T) (hB : (1.1*(2 : ℝ)^Hmin + 1)*T ≤ B)
    (hL : exp (25*log 2/T) ≤ L) (hs : s.Good)
    (hlo : L^B/2 ≤ s.E) (hhi : s.E ≤ 2*L^(1.1*B))
    (h : ps ∈ s.targetPaths (T*log L)) :
    GridPathShape L T Hmin ⌈3*B/T⌉₊ s ps := by
  have hL0 := (exp_pos _).trans_le hL
  have hlogL := (le_log_iff_exp_le hL0).mpr hL
  have hlog : 0 < log L := lt_of_lt_of_le (div_pos (mul_pos (by norm_num)
    (log_pos (by norm_num : (1 : ℝ) < 2))) hT) hlogL
  have hroom : log 2 ≤ 0.04*(T*log L) := by linarith only [(div_le_iff₀ hT).mp hlogL]
  have hlow := log_le_log (div_pos (rpow_pos_of_pos hL0 B) (by norm_num)) hlo
  have high := log_le_log (lt_of_lt_of_le (div_pos (rpow_pos_of_pos hL0 B) (by norm_num)) hlo) hhi
  rw [log_div (rpow_pos_of_pos hL0 B).ne' (by norm_num), log_rpow hL0] at hlow
  rw [log_mul (by norm_num) (rpow_pos_of_pos hL0 _).ne', log_rpow hL0] at high
  have hBT : T ≤ B := by linarith only [hB, mul_pos (by positivity : (0 : ℝ) < 2^Hmin) hT]
  have hH := (div_le_iff₀ hT).mp (Nat.le_ceil (3*B/T))
  apply gridPathShape_of_mem hs hL0 hroom _ _ h
  · change _ < log s.E
    linarith only [mul_le_mul_of_nonneg_right hB hlog.le, hroom, mul_pos hT hlog, hlow]
  · change log s.E ≤ _
    linarith only [mul_le_mul_of_nonneg_right hH hlog.le, hroom,
      mul_le_mul_of_nonneg_right hBT hlog.le, mul_pos hT hlog, high]

/-- Ordered scalar binders: any fixed `Hmin` and positive `T`; all `B` past
one threshold; then a constant `Hmax ≤ 4B/T`. The large-`L` event is uniform
in the micro root and in all actual positive endpoint paths from that root. -/
theorem eventually_micro_gridPathShape (Hmin : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∃ Hmax : ℕ, (Hmax : ℝ) ≤ 4*B/T ∧
      ∀ᶠ L : ℝ in Filter.atTop, ∀ s : State, s.Good → L^B/2 ≤ s.E → s.E ≤ 2*L^(1.1*B) →
        ∀ ps ∈ s.targetPaths (T*log L), GridPathShape L T Hmin Hmax s ps := by
  refine ⟨(1.1*(2 : ℝ)^Hmin + 1)*T, ?_⟩
  intro B hB
  refine ⟨⌈3*B/T⌉₊, ?_, ?_⟩
  · have hBT : T ≤ B := by linarith only [hB, mul_pos (by positivity : (0 : ℝ) < 2^Hmin) hT]
    have hB0 := hT.trans_le hBT
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*B/T)
    have hdiv := (one_le_div hT).mpr hBT
    calc
      _ ≤ 3*B/T + 1 := hceil.le
      _ ≤ 3*B/T + B/T := add_le_add le_rfl hdiv
      _ = 4*B/T := by ring
  · filter_upwards [Filter.eventually_ge_atTop (exp (25*log 2/T))] with L hL
    intro s hs hlo hhi ps hp
    exact micro_gridPathShape hT hB hL hs hlo hhi hp

end Box8
