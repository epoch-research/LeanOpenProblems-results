import Submission.GlobalRaw
import Submission.NearBox
import Submission.ScheduleNear

/-!
# Near raw contexts on one slab

`S.nearContexts N cut` is a target- and outcome-independent subset of the official
`S.frames (2*N)`. Both tests are on the *left endpoint* of the top tile; the last
permitted tile need not end at `2*N`. No digit table, activation, or represented
point is required for membership.

The `Window.Layout` lemmas work for arbitrary layouts and natural cutoffs. The
`RawNearBox` lemmas attach the existing `ScheduleNear` certificate to this very
finset. In particular an integer cutoff of `floor(target) + Q` is allowed.
-/

namespace Erdos66.Window
open Finset Carry
noncomputable section

/-- The three raw coordinates already form a key; there are no hidden fields. -/
theorem Raw.coords_injective : Function.Injective (fun v : Raw ↦ (v.era, v.low, v.top)) := by
  intro v w h
  simp only [Prod.mk.injEq] at h
  exact Raw.ext h.1 h.2.1 h.2.2

namespace Layout
variable (S : Layout)

/-- The same finite universe for every `n ≤ 2*N`, filtered by inclusive tile starts. -/
def nearContexts (N cut : ℕ) : Finset Raw :=
  (S.frames (2*N)).filter fun v ↦ cut ≤ v.top * S.U v.era ∧ v.top * S.U v.era ≤ 2*N

theorem nearContexts_subset_frames (N cut : ℕ) : S.nearContexts N cut ⊆ S.frames (2*N) :=
  filter_subset ..

/-- The coordinate caps in `frames` do not discard any structurally valid near tile. -/
theorem mem_nearContexts {N cut : ℕ} {v : Raw} : v ∈ S.nearContexts N cut ↔
    S.valid v ∧ cut ≤ v.top * S.U v.era ∧ v.top * S.U v.era ≤ 2*N := by
  rw [nearContexts, mem_filter]
  refine ⟨fun h ↦ ⟨(S.mem_frames.mp h.1).2.2.2, h.2⟩, ?_⟩
  rintro ⟨hv, hcut, htop⟩
  have he := hv.2.1.trans htop
  have hlo : S.lo v.era ≤ v.era := (Nat.le_add_right ..).trans (S.ends_le _)
  refine ⟨S.mem_frames.mpr ⟨(S.radix.idx_lt_period S.big _).le.trans he,
    hv.1.le.trans ((S.radix.period_mono hlo).trans he), ?_, hv⟩, hcut, htop⟩
  exact (Nat.le_mul_of_pos_right _ (S.radix.width_pos ..)).trans htop

/-- On a represented integer the upper endpoint test is automatic. -/
theorem ctx_mem_nearContexts_iff_of_pos {N cut x : ℕ} (hx : 0 < x) (hM : x ≤ 2*N) :
    S.ctx x ∈ S.nearContexts N cut ↔ cut ≤ (S.ctx x).top * S.U (S.ctx x).era := by
  rw [S.mem_nearContexts]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨S.ctx_valid hx, h, (Nat.div_mul_le_self x _).trans hM⟩⟩

/-- Era endpoints and coordinate bounds, with no rounding loss at either slab end. -/
structure NearBounds (N cut : ℕ) (v : Raw) : Prop where
  era_le : v.era ≤ S.radix.era S.big (2*N)
  period_le : S.radix.period v.era ≤ 2*N
  cut_lt : cut < S.radix.period (v.era+1)
  low_lt : v.low < S.L v.era
  top_le : v.top ≤ 2*N / S.U v.era
  top_pos : 0 < v.top

theorem nearContexts_bounds {N cut : ℕ} {v : Raw} (hv : v ∈ S.nearContexts N cut) :
    S.NearBounds N cut v := by
  obtain ⟨hs, hcut, hmax⟩ := S.mem_nearContexts.mp hv
  have he := hs.2.1.trans hmax
  have hU : 0 < S.U v.era := S.radix.width_pos ..
  refine ⟨?_, he, ?_, hs.1, (Nat.le_div_iff_mul_le hU).mpr hmax, ?_⟩
  · by_contra! h
    exact (S.radix.right_era S.big (2*N)).not_ge ((S.radix.period_mono h).trans he)
  · exact hcut.trans_lt ((Nat.mul_lt_mul_of_pos_right v.top.lt_succ_self hU).trans_le hs.2.2)
  · apply Nat.pos_of_ne_zero
    intro hz
    have hp := hs.2.1
    rw [hz, Nat.zero_mul] at hp
    exact (S.radix.width_pos 0 v.era).not_ge hp

/-- Pointwise near predicate on the whole slab, including `x = 0`. -/
theorem ctx_mem_nearContexts_iff {N cut x : ℕ} (hM : x ≤ 2*N) :
    S.ctx x ∈ S.nearContexts N cut ↔ 0 < x ∧ cut ≤ (S.ctx x).top * S.U (S.ctx x).era := by
  constructor
  · intro hv
    exact ⟨(S.nearContexts_bounds hv).top_pos.trans_le (Nat.div_le_self x _),
      (S.mem_nearContexts.mp hv).2.1⟩
  · rintro ⟨hx, hc⟩
    exact (S.ctx_mem_nearContexts_iff_of_pos hx hM).mpr hc

/-- Per-era dimensions suffice; no injection or coordinate bounds on an abstract
vertex type need to be supplied by the caller. -/
def NearDimensions (N cut E Lmax Hmax : ℕ) : Prop :=
  ∀ i, S.radix.period i ≤ 2*N → cut < S.radix.period (i+1) →
    i < E ∧ S.L i ≤ Lmax ∧ 2*N / S.U i < Hmax

theorem nearContexts_box {N cut E Lmax Hmax : ℕ} (d : S.NearDimensions N cut E Lmax Hmax)
    {v : Raw} (hv : v ∈ S.nearContexts N cut) : v.era < E ∧ v.low < Lmax ∧ v.top < Hmax := by
  have b := S.nearContexts_bounds hv
  obtain ⟨he, hl, ht⟩ := d v.era b.period_le b.cut_lt
  exact ⟨he, b.low_lt.trans_le hl, b.top_le.trans_lt ht⟩

theorem card_nearContexts_budget {N cut E Lmax Hmax D : ℕ} {F : ℝ}
    (d : S.NearDimensions N cut E Lmax Hmax) (b : NearBox.Budget E Lmax Hmax D F) :
    ((S.nearContexts N cut).card : ℝ) ≤ Real.exp (67*F/64) :=
  NearBox.card_budget _ Raw.era Raw.low Raw.top _ _ _ _ (fun _ ↦ S.nearContexts_box d)
    Raw.coords_injective.injOn b

theorem mass_nearContexts_budget {N cut E Lmax Hmax D : ℕ} {F : ℝ}
    (d : S.NearDimensions N cut E Lmax Hmax) (b : NearBox.Budget E Lmax Hmax D F)
    (q : Raw → ℝ) (hq : ∀ v ∈ S.nearContexts N cut, q v ≤ Real.exp (-(7*F)/16)) (r : ℕ) :
    ∑ v ∈ (S.nearContexts N cut).filter (fun v ↦ v.low % D = r), q v ≤ Real.exp (-F/3) :=
  NearBox.mass_budget _ Raw.era Raw.low Raw.top _ _ _ _ r (fun _ ↦ S.nearContexts_box d)
    Raw.coords_injective.injOn b q hq

/- Ordered representations

The complement below is a single set of ordered pairs, not two tails that would
count a pair of far operands twice. It includes every mixed and far–far pair.
-/

/-- On the support of an actual pair kernel, both vertices are in the finite slab
universe and the master test `cut ≤ top * U` is exactly membership in `nearContexts`.
This also applies to distinct tables on the two sides, as in an independent-copy sum. -/
theorem nearContexts_iff_of_kernel_ne_zero (D E : Raw → Table S.radix) {v w : Raw}
    (hv : S.valid v) (hw : S.valid w) {N n cut : ℕ} (hn : n ≤ 2*N)
    (hk : kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E w) n 0 0 ≠ 0) :
    v ∈ S.frames (2*N) ∧ w ∈ S.frames (2*N) ∧
      (v ∈ S.nearContexts N cut ↔ cut ≤ v.top * S.U v.era) ∧
      (w ∈ S.nearContexts N cut ↔ cut ≤ w.top * S.U w.era) := by
  rw [kernel_eq_card] at hk
  obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero hk)
  obtain ⟨hm, hsum⟩ := mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  have ha : x+y = n := by simpa using hsum
  have hxM : x ≤ 2*N := by omega
  have hyM : y ≤ 2*N := by omega
  obtain ⟨hpx, rfl⟩ := S.fiber_identifies_ctx D hv hx
  obtain ⟨hpy, rfl⟩ := S.fiber_identifies_ctx E hw hy
  exact ⟨S.ctx_mem_frames hpx hxM, S.ctx_mem_frames hpy hyM,
    S.ctx_mem_nearContexts_iff_of_pos hpx hxM, S.ctx_mem_nearContexts_iff_of_pos hpy hyM⟩

private theorem pair_sum_split {T : Type*} [AddCommMonoid T] {s t : Finset Raw} (h : t ⊆ s)
    (w : Raw → Raw → T) :
    (∑ v ∈ s, ∑ u ∈ s, w v u) = (∑ v ∈ t, ∑ u ∈ t, w v u) +
      ∑ p ∈ (s ×ˢ s) \ (t ×ˢ t), w p.1 p.2 := by
  rw [← sum_product' s s, ← sum_product' t t, add_comm]
  exact (sum_sdiff (product_subset_product h h)).symm

/-- Works directly on the unfiltered frame sum, e.g. with an edge function that
already vanishes on inactive frames. -/
theorem sum_frames_split_near {T : Type*} [AddCommMonoid T] (N cut : ℕ) (w : Raw → Raw → T) :
    let s := S.frames (2*N)
    let t := S.nearContexts N cut
    (∑ v ∈ s, ∑ u ∈ s, w v u) = (∑ v ∈ t, ∑ u ∈ t, w v u) +
      ∑ p ∈ (s ×ˢ s) \ (t ×ˢ t), w p.1 p.2 :=
  pair_sum_split (S.nearContexts_subset_frames N cut) w

open scoped Classical in
/-- Exact decomposition of the official infinite set at any target on the slab. -/
theorem sumRep_actual_split_near (active : Raw → Prop) (D : Raw → Table S.radix)
    {N n : ℕ} (cut : ℕ) (hn : n ≤ 2*N) :
    let s := (S.frames (2*N)).filter active
    let t := (S.nearContexts N cut).filter active
    let w := fun v u ↦ kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len D u) n 0 0
    AdditiveCombinatorics.sumRep (S.actual active D) n = (∑ v ∈ t, ∑ u ∈ t, w v u) +
      ∑ p ∈ (s ×ˢ s) \ (t ×ˢ t), w p.1 p.2 := by
  classical
  dsimp only
  rw [S.sumRep_actual active D hn]
  simp only [decide_eq_true_eq]
  apply pair_sum_split
  intro v hv
  obtain ⟨hnear, ha⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨S.nearContexts_subset_frames N cut hnear, ha⟩

/-- Cutting the activity by the tile base really selects the canonical near fibers
for all represented points up to `2*N`. -/
theorem mem_actual_near_cutoff (active : Raw → Prop) (D : Raw → Table S.radix)
    {N cut x : ℕ} (hx : x ≤ 2*N) :
    x ∈ S.actual (fun v ↦ active v ∧ cut ≤ v.top * S.U v.era) D ↔
      ∃ v ∈ S.nearContexts N cut, active v ∧ x ∈ rawSet S.lo S.len D v := by
  rw [S.mem_actual_cutoff hx]
  constructor
  · rintro ⟨v, hv, ⟨ha, hc⟩, hmem⟩
    obtain ⟨hp, he⟩ := S.fiber_identifies_ctx D (S.mem_frames.mp hv).2.2.2 hmem
    subst v
    exact ⟨_, (S.ctx_mem_nearContexts_iff_of_pos hp hx).mpr hc, ha, hmem⟩
  · rintro ⟨v, hv, ha, hmem⟩
    exact ⟨v, S.nearContexts_subset_frames N cut hv, ⟨ha, (S.mem_nearContexts.mp hv).2.1⟩, hmem⟩

open scoped Classical in
/-- Only the near–near term remains for the near-restricted activation. -/
theorem sumRep_actual_near (active : Raw → Prop) (D : Raw → Table S.radix)
    {N n : ℕ} (cut : ℕ) (hn : n ≤ 2*N) :
    let t := (S.nearContexts N cut).filter active
    AdditiveCombinatorics.sumRep (S.actual (fun v ↦ active v ∧ cut ≤ v.top * S.U v.era) D) n =
      ∑ v ∈ t, ∑ u ∈ t, kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len D u) n 0 0 := by
  classical
  let t := (S.nearContexts N cut).filter active
  have hv (v : Raw) (h : v ∈ t) : S.valid v := (S.mem_nearContexts.mp (mem_filter.mp h).1).1
  apply sumRep_split t
  · apply pairwiseDisjoint_rawSet
    · exact fun v h ↦ (hv v h).1
    · exact fun v h u h' ↦ S.disjoint_tiles (hv v h) (hv u h')
  · intro x hx
    rw [S.mem_actual_near_cutoff active D (hx.trans hn)]
    simp [t, and_assoc]

end Layout
end
end Erdos66.Window

namespace Erdos66.RawNearBox
open Window Schedule ScheduleNear Finset Real Filter
noncomputable section

variable {C : ℝ} {S : Layout} {G : Geometry C}

/-- Period identities for attaching a layout to the geometric estimates. There are
no analytic estimates or assumptions about the near set in this interface. -/
structure Matches (S : Layout) (G : Geometry C) : Prop where
  period_eq (i : ℕ) : S.radix.period i = period G.p i
  low_eq (i : ℕ) : S.L i = lowP G i
  high_eq (i : ℕ) : S.U i = highP G i

theorem Matches.of_cuts (hP : ∀ i, S.radix.period i = period G.p i)
    (hl : ∀ i, S.lo i = G.lo i) (hu : ∀ i, S.lo i + S.len i = G.hi i) : Matches S G :=
  ⟨hP, fun i ↦ (hP _).trans (congrArg _ (hl i)), fun i ↦ (hP _).trans (congrArg _ (hu i))⟩

theorem Matches.era_le_site (m : Matches S G) {N cut : ℕ} {v : Raw}
    (hv : v ∈ S.nearContexts N cut) : v.era ≤ G.site (2*N) := by
  by_contra! h
  have he := (S.radix.period_mono h).trans (S.nearContexts_bounds hv).period_le
  rw [m.period_eq] at he
  exact (G.site_lt_next (2*N)).not_ge he

/-- Strictness at `Q_(e+1)` allows even the *floor* of the real near threshold,
not just its ceiling. Larger tile cutoffs such as `floor(target) + Q` work as well. -/
theorem Matches.eligible_of_bounds (m : Matches S G) {N cut i : ℕ}
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut)
    (hl : S.radix.period i ≤ 2*N) (hr : cut < S.radix.period (i+1)) : Eligible G N i :=
  ⟨m.period_eq _ ▸ hl, (Nat.lt_of_floor_lt (hc.trans_lt (m.period_eq _ ▸ hr))).le⟩

theorem Matches.frameIn (m : Matches S G) {N cut : ℕ} {v : Raw}
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut) (hv : v ∈ S.nearContexts N cut) :
    FrameIn G N v.era v.low v.top := by
  have b := S.nearContexts_bounds hv
  exact ⟨m.eligible_of_bounds hc b.period_le b.cut_lt, m.low_eq _ ▸ b.low_lt,
    m.high_eq _ ▸ (S.mem_nearContexts.mp hv).2.2⟩

/-- Supplies the dimensions for `Layout.mass_nearContexts_budget` also when a
sampling law gives only an upper bound on its marginal probabilities. -/
theorem Matches.dimensions (m : Matches S G) {N cut : ℕ} (hN : 1 ≤ N)
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut) :
    S.NearDimensions N cut (J G N+1) (Lmax G N) (Hmax G N) := by
  intro i hl hr
  have he := m.eligible_of_bounds hc hl hr
  have hi := (mem_eras G hN).mpr he
  rw [m.low_eq, m.high_eq]
  exact ⟨Nat.lt_succ_of_le (he.le_J G), le_sup' _ hi,
    (Nat.lt_succ_self _).trans_le (le_sup' (tops G N) hi)⟩

theorem Matches.modulus_dvd (m : Matches S G) {N cut : ℕ} (hN : 1 ≤ N) {v : Raw}
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut) (hv : v ∈ S.nearContexts N cut) :
    D G N ∣ S.L v.era := by
  rw [m.low_eq]
  exact D_dvd G hN (m.frameIn hc hv).eligible

/-- The cap in the canonical activation is inactive and the per-context probability
is exponentially small, even for a tile starting at the right slab endpoint. -/
theorem Matches.activation (m : Matches S G) {N cut : ℕ} {K : ℕ → ℕ} {B : ℕ → ℝ}
    (H : Certificate G K N) (hB : ∀ x, B x * sqrt x ≤ 1)
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut) {v : Raw} (hv : v ∈ S.nearContexts N cut) :
    let k := palette G K v.era
    NearBox.activation B k (S.L v.era) (S.U v.era) v.top =
      NearBox.rawMass B k (S.L v.era) (S.U v.era) v.top ∧
    NearBox.rawMass B k (S.L v.era) (S.U v.era) v.top ≤ exp (-(7*F G N)/16) := by
  simpa only [m.low_eq, m.high_eq, q, uncapped] using
    H.activation G hB (m.frameIn hc hv) (S.nearContexts_bounds hv).top_pos

/-- Finite-slab budget on the typed set with actual raw projections and activation.
No box, projection injectivity, or pointwise probability hypothesis remains. -/
theorem Matches.card_mass (m : Matches S G) {N cut : ℕ} {K : ℕ → ℕ} {B : ℕ → ℝ}
    (H : Certificate G K N) (hB : ∀ x, B x * sqrt x ≤ 1)
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut) :
    ((S.nearContexts N cut).card : ℝ) ≤ exp (67*F G N/64) ∧ ∀ r : ℕ,
      ∑ v ∈ (S.nearContexts N cut).filter (fun v ↦ v.low % D G N = r),
        NearBox.activation B (palette G K v.era) (S.L v.era) (S.U v.era) v.top ≤ exp (-F G N/3) := by
  have d := m.dimensions H.pos hc
  have b := H.toEnvelope.budget G
  refine ⟨S.card_nearContexts_budget d b, fun r ↦ S.mass_nearContexts_budget d b _ ?_ r⟩
  intro v hv
  have h := m.activation H hB hc hv
  exact h.1.trans_le h.2

/-- One eventual dyadic threshold works simultaneously for all permitted integer
cutoffs and residue classes; the certificate itself comes from `dyadic_master`. -/
theorem Matches.dyadic_card_mass (m : Matches S G) (hC : 0 ≤ C)
    (hg : ∀ᶠ i in atTop, G.growthBudget i ≤ i) {K : ℕ → ℕ} (hK : SlotBudget G K)
    {B : ℕ → ℝ} (hB : ∀ x, B x * sqrt x ≤ 1) : ∀ᶠ j : ℕ in atTop,
    let N : ℕ := 2^j
    ∀ cut : ℕ, ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut →
      ((S.nearContexts N cut).card : ℝ) ≤ exp (67*F G N/64) ∧ ∀ r : ℕ,
        ∑ v ∈ (S.nearContexts N cut).filter (fun v ↦ v.low % D G N = r),
          NearBox.activation B (palette G K v.era) (S.L v.era) (S.U v.era) v.top ≤ exp (-F G N/3) := by
  filter_upwards [dyadic_master G hC hg hK] with j H
  exact fun _ hc ↦ m.card_mass H hB hc

end
end Erdos66.RawNearBox
