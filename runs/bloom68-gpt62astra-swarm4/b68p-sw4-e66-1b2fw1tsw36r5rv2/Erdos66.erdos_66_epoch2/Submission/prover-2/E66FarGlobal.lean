import Submission.E66FarSlice

/-! # All-scale raw rare tail for the uncovered pool

`rareTail` is the exact marginal on `R`, not a tail for a price or for an auxiliary
superset. It accepts local address cells and two deterministic rates. `rareTail_polylog`
and `rareTail_of_slots` discharge those rates from polylogarithmic count budgets, the
latter using the guard/repeat lifts at the *actual physical slots*. No assumptions about
exposures, conditional means, old cross-era independence or a rare tail.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Far E66Certificate Finset Filter MeasureTheory
open scoped Topology
namespace E66FarGlobal
attribute [local instance low] Classical.propDecidable

/-- Largest actual short-prefix charge in a dyad. The menu contains at most two eras
eventually, not all the old eras back to the quarter or any unrepresented right era. -/
def prefixBudget (P : SitePlan) (k : ℕ) := (band k).sup fun n ↦ prefixCap P (rightEras P n)

/-- The only deterministic terms: `4*B*M²` at the center and the physical prefix. -/
def fixedCost (P : SitePlan) (k M B : ℕ) := centralCost M B + prefixBudget P k

structure Rates (P : SitePlan) (level m b : ℕ → ℕ) : Prop where
  deterministic : Tendsto (fun k ↦ (fixedCost P k (m k) (b k) : ℝ) / k) atTop (𝓝 0)
  leaves : Tendsto (fun k ↦ (leafBound (m k) (b k) : ℝ) / E66TimeFar.saving level k) atTop (𝓝 0)

/-- Convenient name for the `Marginal.rareTail` field, allowing the actual construction
to use a finite-exception fallback `Parts`. -/
abbrev RawTail (P : SitePlan) (A : P.Master → ℕ → Finset ℕ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
    P.tableLaw.real {x | ε*k ≤ ((A x n).card : ℝ)} ≤ Real.exp (-(2:ℝ)*k)

variable {P : SitePlan} {C : E66Time.Calendar} {level tags m b : ℕ → ℕ} {few : ℕ → ℕ → Prop}
  {ctr del : ℕ → ℕ → Deletion}

/-- Local data at ordinary targets, uniformly after throwing away finitely many dyads. -/
abbrev Local (P : SitePlan) (C : E66Time.Calendar) (level tags : ℕ → ℕ) (few : ℕ → ℕ → Prop)
    (ctr del : ℕ → ℕ → Deletion) (m b : ℕ → ℕ) : Prop :=
  ∀ᶠ k in atTop, ∀ n ∈ band k, Cells P C level tags n k few (ctr k n) (del k n) (m k) (b k)

/-- The uncovered sites outside the slice cost only the realized central cells. Prefix
is charged just once in the probability threshold. -/
theorem rareTail (h : CalendarOK P C level) (ht : E66Time.PolyBound tags)
    (hc : Local P C level tags few ctr del m b) (hr : Rates P level m b) : RawTail P (R P few) := by
  let V := fun k n ↦ slice P n k few (del k n) (b k)
  apply rareTail_of_slices P V (R P few) (fun k ↦ fixedCost P k (m k) (b k))
    (fun k ↦ leafBound (m k) (b k)) (tilt level)
  · filter_upwards [h.eventually_valid ht,hc] with k hv hg n hn; exact hv n hn (hg n hn)
  · filter_upwards [h.eventually_right,hc] with k hmenu hg n hn x
    have ha := (card_le_card (uncovered_sub (del := del k n) (B := b k) (few := few) hn x)).trans (card_union_le ..)
    have hcen := (hg n hn).central_bound h (hmenu n hn).1 x
    have hpre : prefixCap P (rightEras P n) ≤ prefixBudget P k := le_sup (f := fun i ↦ prefixCap P (rightEras P i)) hn
    change ((R P few x n).card : ℝ) + prefixCap P (rightEras P n) ≤ _
    exact_mod_cast (show (R P few x n).card + prefixCap P (rightEras P n) ≤
      fixedCost P k (m k) (b k) + ((V k n).raw P n x).card by
        unfold fixedCost; dsimp only [V]; omega)
  · exact hr.deterministic
  · simpa only [tilt,← div_div,zero_div] using hr.leaves.div_const (Real.log 2)

/-- Application to the rare field of `Parts`, also for an arbitrary finite initial
fallback. No extra dyadic exceptional-probability term. -/
theorem RawTail.for_parts (h : RawTail P (R P few)) (A : (x : P.Master) → Parts (P.host (P.shift x)))
    (hs : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ x, (A x).rare n ⊆ R P few x n) : RawTail P (fun x ↦ (A x).rare) := by
  intro ε hε; filter_upwards [h ε hε,hs] with k ht hk n hn
  refine (measureReal_mono ?_).trans (ht n hn)
  intro x hx; change ε*(k:ℝ) ≤ ((A x).rare n).card at hx; exact hx.trans (Nat.cast_le.mpr (card_le_card (hk n hn x)))

/-- An eventual polynomial upper bound in `log₂ k`, not in the target `n`, nor in `k`. -/
def Polylog (f : ℕ → ℕ) := ∃ g : ℕ → ℕ, E66Time.PolyBound g ∧ ∀ᶠ k in atTop, f k ≤ g k.log2

namespace Polylog
variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : Polylog (fun _ ↦ c) := ⟨_,E66Time.PolyBound.const c,.of_forall fun _ ↦ le_rfl⟩

theorem mono (h : Polylog g) (hfg : ∀ᶠ k in atTop, f k ≤ g k) : Polylog f := by
  obtain ⟨G,hG,h⟩ := h; exact ⟨G,hG,(hfg.and h).mono fun _ hh ↦ hh.1.trans hh.2⟩

theorem mul (hf : Polylog f) (hg : Polylog g) : Polylog (fun k ↦ f k * g k) := by
  obtain ⟨F,hF,hf⟩ := hf; obtain ⟨G,hG,hg⟩ := hg
  exact ⟨_,hF.mul hG,(hf.and hg).mono fun _ h ↦ Nat.mul_le_mul h.1 h.2⟩

theorem succ (hf : Polylog f) : Polylog (fun k ↦ f k + 1) := by
  obtain ⟨F,hF,hf⟩ := hf; exact ⟨_,hF.succ,hf.mono fun _ h ↦ Nat.succ_le_succ h⟩

theorem add (hf : Polylog f) (hg : Polylog g) : Polylog (fun k ↦ f k + g k) :=
  (hf.succ.mul hg.succ).mono (.of_forall fun k ↦ by nlinarith only [Nat.zero_le (f k * g k)])

theorem div_saving (hf : Polylog f) (hd : E66Time.PolyBound (E66Time.pieces level)) :
    Tendsto (fun k ↦ (f k : ℝ) / E66TimeFar.saving level k) atTop (𝓝 0) := by
  obtain ⟨F,hF,hf⟩ := hf
  exact squeeze_zero' (.of_forall (fun _ ↦ by positivity)) (hf.mono fun _ h ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (E66TimeFar.cost_div_saving hd hF)

theorem div_index (hf : Polylog f) (hd : E66Time.PolyBound (E66Time.pieces level)) :
    Tendsto (fun k ↦ (f k : ℝ) / k) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall (fun _ ↦ by positivity)) _ (hf.div_saving hd)
  filter_upwards [(E66TimeFar.saving_tendsto hd).eventually_ge_atTop 1] with k hk
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr (Nat.div_le_self ..))

end Polylog

/-- Geometric prefix allowance with no common right tag modulus, slot count, or wrapper
assumption, just a bound on each represented layout's literal inverse-lift product. -/
theorem Cells.prefix_le {n k M B I : ℕ} {ctr del : Deletion} (c : Cells P C level tags n k few ctr del M B)
    (hm : (rightEras P n).card ≤ 2) (hi : ∀ t ∈ rightEras P n, inverseCap P t ≤ I) :
    prefixCap P (rightEras P n) ≤ 4*M*I := by
  have hh := (rightEras P n).sum_le_card_nsmul (fun t ↦ 2*P.tagMod t*inverseCap P t) (2*M*I) (by
    intro t ht; obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (c.rightTags z hz).2) (hi _ ht))
  change _ ≤ (rightEras P n).card * (2*M*I) at hh
  exact hh.trans ((Nat.mul_le_mul_right _ hm).trans_eq (by ring))

/-- Pay the two margins from local deterministic sizes: no need to assume either rate
in `Rates`, and the literal guard/repeat cost is charged only on right addresses. -/
theorem rates_of_polylog {i : ℕ → ℕ} (h : CalendarOK P C level) (hc : Local P C level tags few ctr del m b)
    (hm : Polylog m) (hb : Polylog b) (hi : Polylog i)
    (hwrap : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ t ∈ rightEras P n, inverseCap P t ≤ i k) : Rates P level m b := by
  have hrow : Polylog (fun k ↦ leafBound (m k) (b k)) := (((Polylog.const 4).mul hm).mul hb).succ
  have hcenter : Polylog (fun k ↦ centralCost (m k) (b k)) := by
    simpa only [centralCost,pow_two,mul_assoc] using ((((Polylog.const 4).mul hb).mul hm).mul hm)
  have hprefix : Polylog (prefixBudget P) := by
    apply (((Polylog.const 4).mul hm).mul hi).mono
    filter_upwards [h.eventually_right,hwrap,hc] with k hk hw hcells
    exact Finset.sup_le_iff.mpr fun n hn ↦ (hcells n hn).prefix_le (hk n hn).1 (hw n hn)
  exact ⟨(hcenter.add hprefix).div_index h.pieces,hrow.div_saving h.pieces⟩

theorem rareTail_polylog {i : ℕ → ℕ} (h : CalendarOK P C level) (ht : E66Time.PolyBound tags)
    (hc : Local P C level tags few ctr del m b) (hm : Polylog m) (hb : Polylog b) (hi : Polylog i)
    (hwrap : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ t ∈ rightEras P n, inverseCap P t ≤ i k) : RawTail P (R P few) :=
  rareTail h ht hc (rates_of_polylog h hc hm hb hi hwrap)

/-- A slot-level sufficient condition. `U` and the actual number of links may vary
between the two right eras. The only cost raised to a power is the actual guard/repeat
lift bound, **not** the prime product or the grid size. -/
theorem rareTail_of_slots {i : ℕ → ℕ} (h : CalendarOK P C level) (ht : E66Time.PolyBound tags)
    (hc : Local P C level tags few ctr del m b) (hm : Polylog m) (hb : Polylog b) (hi : Polylog i)
    (hslots : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ t ∈ rightEras P n, ∃ U : ℕ,
      (∀ l ∈ (P.layout t).links, wraps l.xs.radix (P.guard l.bits) (P.prime l.bits) ≤ U) ∧
      (2*U)^(P.layout t).links.card ≤ i k) : RawTail P (R P few) := by
  apply rareTail_polylog h ht hc hm hb hi
  filter_upwards [hslots] with k hs n hn t ht
  obtain ⟨U,hU,hpow⟩ := hs n hn t ht
  exact (inverseCap_le_pow P t (2*U) (fun l hl ↦ Nat.mul_le_mul_left _ (hU l hl))).trans hpow

/- Optional physical-slot budget

Each slot of a round can have its own finite cost. The raw graph bound at `(d,e)` can
use either slot's cost; the prime product still uses the actual erased links at `d`.
Taking maxima (not sums) makes one polynomial bound per round suffice. -/

/-- Maximum over the actual calendar slots of one round; `cost` itself is indexed by
flat epoch, as are `SitePlan.layout` and `SitePlan.tagMod`. -/
def roundCost (C : E66Time.Calendar) (cost : ℕ → ℕ) (r : ℕ) :=
  (range (C.N r)).sup (fun u ↦ cost (E66Time.flat C.N r u))

theorem le_roundCost (C : E66Time.Calendar) (cost : ℕ → ℕ) (s : ℕ) :
    cost s ≤ roundCost C cost (E66Time.round C.N s) := by
  simpa only [roundCost,E66Time.flat_round_slot C.N_pos] using le_sup (f := fun u ↦ cost (E66Time.flat C.N (E66Time.round C.N s) u))
    (mem_range.mpr (E66Time.slot_lt C.N_pos s))

def dyadCost (C : E66Time.Calendar) (cost : ℕ → ℕ) (k : ℕ) := E66Medium.peak (roundCost C cost) k.log2

theorem polylog_dyadCost {cost : ℕ → ℕ} (hcost : E66Time.PolyBound (roundCost C cost)) : Polylog (dyadCost C cost) := by
  obtain ⟨a,p,h⟩ := hcost
  refine ⟨E66Medium.peak (roundCost C cost),⟨a,p,fun r ↦ Finset.sup_le_iff.mpr ?_⟩,.of_forall fun _ ↦ le_rfl⟩
  intro i hi
  exact (h i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) p))

/-- Pure physical arithmetic, for every site up to the target (even the initial epoch).
It is enough to use the large *target's* round here, by monotonicity. -/
theorem CalendarOK.slot_le_dyadCost (h : CalendarOK P C level) {n k x : ℕ} (hn : n ∈ band k)
    (hc : C.cut 0 ≤ n) (hx : x ≤ n) (cost : ℕ → ℕ) : cost (P.era x) ≤ dyadCost C cost k := by
  have hl := (h.geometry.era_log_bounds hc).1
  unfold E66Time.Calendar.κ at hl
  rw [E66Medium.band_log2 hn] at hl
  have hb := (h.geometry.half_band (C.era n)).1
  have hp := Nat.one_le_two_pow (n := E66Time.round C.N (C.era n))
  have hr : E66Time.round C.N (C.era n) ≤ k.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  rw [h.era]
  exact (le_roundCost C cost _).trans (E66Medium.le_peak ((E66Time.round_mono _ (C.era_mono hx)).trans hr))

/-- A literal candidate bound *per occupied pair of slots*. This stronger supplier
interface is optional; the `Local`/`Cells` interface allows caps depending on the dyad. -/
def SlotCap (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Deletion) (cost : ℕ → ℕ) : Prop :=
  ∀ d e, (cell P n S d e).Nonempty → ∀ r u, frozenCount P d.1 (del d e) (rightSites P n S d e u) r ≤
    max (cost d.1) (cost e.1)

structure SlotCells (P : SitePlan) (C : E66Time.Calendar) (level cost : ℕ → ℕ) (n k : ℕ)
    (few : ℕ → ℕ → Prop) (ctr del : Deletion) : Prop where
  regular : ∀ z ∈ Icc (n/2) n, (P.layout (P.era z)).Regular
  rightTags : ∀ z ∈ Icc (n/2) n, TagOK P (cost (P.era z)) z
  lifts : ∀ t ∈ rightEras P n, ∃ U : ℕ, (∀ l ∈ (P.layout t).links,
    wraps l.xs.radix (P.guard l.bits) (P.prime l.bits) ≤ U) ∧ (2*U)^(P.layout t).links.card ≤ cost t
  centralCap : SlotCap P n (central P n) ctr cost
  oldTags : ∀ a ∈ far P n k few, TagOK P (cost (P.era a)) a
  farCap : SlotCap P n (far P n k few) del cost
  units : Units P n (far P n k few) del
  tested : ∀ d e, (cell P n (far P n k few) d e).Nonempty →
    (2:ℝ)^(6*E66Time.width level (E66Time.round C.N d.1)) ≤ testedProduct P d.1 (del d e)

theorem SlotCells.cells {cost : ℕ → ℕ} {k n : ℕ} {ctr del : Deletion}
    (c : SlotCells P C level cost n k few ctr del) (h : CalendarOK P C level) (hn : n ∈ band k) (hc : C.cut 0 ≤ n) :
    Cells P C level (roundCost C cost) n k few ctr del (dyadCost C cost k) (dyadCost C cost k) := by
  have hcand {S : Finset ℕ} {D : Deletion} (hs : SlotCap P n S D cost) (hS : ∀ a ∈ S, a ≤ n) :
      Cap P n S D (C_B P n S (dyadCost C cost k)) := by
    apply cap_sparse_of_incident
    intro d e hi r u
    have hb := hs d e hi r u
    obtain ⟨a,ha⟩ := hi
    obtain ⟨hz,rfl,rfl⟩ := mem_cell.mp ha
    exact hb.trans (max_le (h.slot_le_dyadCost hn hc (hS a hz) cost) (h.slot_le_dyadCost hn hc (Nat.sub_le ..) cost))
  refine ⟨c.regular,fun z hz ↦ ⟨(c.rightTags z hz).1,(c.rightTags z hz).2.trans (h.slot_le_dyadCost hn hc (mem_Icc.mp hz).2 cost)⟩,
    hcand c.centralCap (fun a ha ↦ ?_),fun a ha ↦ ⟨(c.oldTags a ha).1,(c.oldTags a ha).2.trans (le_roundCost ..)⟩,
    hcand c.farCap (fun a ha ↦ (E66Medium.ordered (far_sub P n k few ha)).le.trans (Nat.sub_le ..)),c.units,c.tested⟩
  exact ((mem_central_iff h.era_mono).mp ha).1.le.trans (Nat.sub_le ..)

/-- All-scale endpoint with just a polynomial upper bound on **individual slots** in
round `r` (eventual is enough). Costs may vary arbitrarily inside a round. Neither a
global cap sum, nor a per-dyad asymptotic rate, nor a polynomial in the site is assumed. -/
theorem rareTail_of_slotCosts {cost : ℕ → ℕ} {a p : ℕ} (h : CalendarOK P C level)
    (hcost : ∀ᶠ r in atTop, ∀ u < C.N r, cost (E66Time.flat C.N r u) ≤ a*(r+1)^p)
    (hc : ∀ᶠ k in atTop, ∀ n ∈ band k, SlotCells P C level cost n k few (ctr k n) (del k n)) : RawTail P (R P few) := by
  have hp : E66Time.PolyBound (roundCost C cost) := E66Time.PolyBound.of_eventually
    (hcost.mono fun _ hr ↦ Finset.sup_le_iff.mpr fun _ hu ↦ hr _ (mem_range.mp hu))
  have hg := polylog_dyadCost hp
  have hcut : ∀ᶠ k in atTop, ∀ n ∈ band k, C.cut 0 ≤ n := (eventually_ge_atTop (C.cut 0)).mono
    (fun k hk n hn ↦ hk.trans ((Nat.lt_pow_self (a := 2) (n := k) (by decide)).le.trans (mem_Ico.mp hn).1))
  refine rareTail_of_slots (ctr := ctr) (del := del) (m := dyadCost C cost) (b := dyadCost C cost) (i := dyadCost C cost) h hp ?_ hg hg hg ?_
  · filter_upwards [hc,hcut] with k hh hcut n hn; exact (hh n hn).cells h hn (hcut n hn)
  · filter_upwards [hc,hcut] with k hh hcut n hn t ht
    obtain ⟨U,hU,hpow⟩ := (hh n hn).lifts t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨U,hU,hpow.trans (h.slot_le_dyadCost hn (hcut n hn) (mem_Icc.mp hz).2 cost)⟩

/-- Adapter to a preselected slow clock, e.g. `E66Slow.exists_clock charge spacing advance`.
The cost hook may be nonmonotone and allow stage lookahead; the later calendar just
identifies which of those finite costs pays for each of its actual slots. -/
theorem rareTail_of_clock {cost charge : ℕ → ℕ} {spacing advance : ℕ} (j : E66Slow.Clock spacing)
    (hj : ∀ᶠ r in atTop, ∀ i ≤ j (r+spacing)+advance, charge i ≤ r) (h : CalendarOK P C level)
    (hslot : ∀ᶠ r in atTop, ∀ u < C.N r, ∃ i ≤ j (r+spacing)+advance, cost (E66Time.flat C.N r u) ≤ charge i)
    (hc : ∀ᶠ k in atTop, ∀ n ∈ band k, SlotCells P C level cost n k few (ctr k n) (del k n)) : RawTail P (R P few) := by
  refine rareTail_of_slotCosts (a := 1) (p := 1) h ?_ hc
  filter_upwards [hj,hslot] with r hr hs u hu
  obtain ⟨i,hi,hc⟩ := hs u hu
  simpa using (hc.trans (hr i hi)).trans (Nat.le_succ _)

end E66FarGlobal
