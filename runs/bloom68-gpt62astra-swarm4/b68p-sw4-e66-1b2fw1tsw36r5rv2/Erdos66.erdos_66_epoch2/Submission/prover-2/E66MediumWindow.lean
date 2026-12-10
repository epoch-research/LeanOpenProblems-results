import Submission.E66NearCaps

/-!
# The deterministic medium window and its physical clock

The pair classification `few l r` is on the two actual epochs, before sampling the
shift table. The cost estimates also work for any deterministic subset of the window.
The midpoint's own macro is clipped using the same integer boundary as in the near cut.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps Finset Filter
open scoped Classical Topology
namespace E66Medium

def quarter (k : ℕ) := 2^(k/4)

def window (P : SitePlan) (n k : ℕ) : Finset ℕ :=
  Ico (quarter k) (min (nearStart k) (centralStart P n))

def medium (P : SitePlan) (n k : ℕ) (few : ℕ → ℕ → Prop) : Finset ℕ :=
  (window P n k).filter fun a ↦ few (P.era a) (P.era (n-a))

theorem medium_sub (P : SitePlan) (n k : ℕ) (few : ℕ → ℕ → Prop) :
    medium P n k few ⊆ window P n k := filter_subset ..

theorem mem_medium {P : SitePlan} {n k a : ℕ} {few : ℕ → ℕ → Prop} :
    a ∈ medium P n k few ↔ quarter k ≤ a ∧ a < nearStart k ∧ a < centralStart P n ∧
      few (P.era a) (P.era (n-a)) := by simp [medium,window, and_assoc]

theorem window_left (P : SitePlan) (n k : ℕ) : window P n k ⊆ leftnear P n k quarter :=
  fun _ ha ↦ mem_Ico.mpr ⟨(mem_Ico.mp ha).1, (lt_min_iff.mp (mem_Ico.mp ha).2).2⟩

theorem sites {P : SitePlan} {n k : ℕ} {S : Finset ℕ} (hm : Monotone P.era) (hS : S ⊆ window P n k) :
    Sites P n S := (leftnear_sites hm n k quarter).mono (hS.trans (window_left ..))

theorem ordered {P : SitePlan} {n k a : ℕ} (ha : a ∈ window P n k) : a < n-a :=
  leftnear_ordered (window_left _ _ _ ha)

def rightMenu (P : SitePlan) (k : ℕ) : Finset ℕ := {P.era (nearStart k),P.era (nearStart k)+1}

/-- All the clock facts needed in one dyad. No graph, price, site count or probability. -/
structure Dyad (P : SitePlan) (k : ℕ) (T : Finset ℕ) : Prop where
  depth_le : depth k ≤ k
  near : NearDyad P k
  old : ∀ x, quarter k ≤ x → x < 2^(k+1) → P.era x ∈ T
  age : ∀ x, quarter k ≤ x → x < 2^(k+1) → 2^(depth k) ≤ P.idx (P.era x) x

variable {P : SitePlan} {k n a : ℕ} {T : Finset ℕ}

lemma depth_pos (k : ℕ) : 0 < depth k := by unfold depth; positivity

lemma Dyad.right_mem (g : Dyad P k T) (hlo : 2^k ≤ n) (hhi : n < 2^(k+1)) (ha : a ∈ window P n k) :
    P.era (n-a) ∈ rightMenu P k := by
  have hs := scale_mul_start g.depth_le
  have ht : 2 ≤ 2^depth k := Nat.le_self_pow (depth_pos k).ne' _
  have hN : 2*nearStart k ≤ n := ((Nat.mul_le_mul_right _ ht).trans hs.le).trans hlo
  have ho := ordered ha
  simpa only [rightMenu,mem_insert,mem_singleton] using
    g.near.menu (n-a) (by omega) ((Nat.sub_le ..).trans_lt hhi)

/-- The central clip removes *nothing* from the medium interval in the large physical
dyads. At the midpoint the buffer controls that midpoint's own period. -/
theorem Dyad.window_eq (g : Dyad P k T) (hd : 2 ≤ depth k) (hlo : 2^k ≤ n) (hi : n < 2^(k+1)) :
    window P n k = Ico (quarter k) (nearStart k) := by
  have hd' : 4 ≤ 2^depth k := Nat.pow_le_pow_right (n := 2) (by decide) hd
  have hfour := ((Nat.mul_le_mul_right (nearStart k) hd').trans (scale_mul_start g.depth_le).le).trans hlo
  have hh : nearStart k ≤ n/2 := by omega
  have hp := g.near.buffer _ hh ((Nat.div_le_self n 2).trans_lt hi)
  have hp' : midQ P n ≤ nearStart k := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans hp
  have hnext := mid_lt_next P n
  rw [add_mul,one_mul] at hnext
  have hl : nearStart k ≤ midIdx P n * midQ P n := by omega
  rw [window,centralStart,min_eq_left (hl.trans (le_max_right ..))]

theorem disjoint_leftnear (P : SitePlan) (n k : ℕ) (few : ℕ → ℕ → Prop) :
    Disjoint (medium P n k few) (leftnear P n k nearStart) := disjoint_left.mpr fun _ hm hn ↦
  (not_le_of_gt (mem_medium.mp hm).2.1) (mem_Ico.mp hn).1

lemma Dyad.row_card (g : Dyad P k T) {M : ℕ} {S : Finset ℕ} (hlo : 2^k ≤ n) (hhi : n < 2^(k+1))
    (hS : S ⊆ window P n k) (ht : ∀ a ∈ S, TagOK P M (n-a))
    (hQ : ∀ a ∈ S, (P.layout (P.era a)).period ≤ (P.layout (P.era (n-a))).period) (d : Address) :
    (rowNbr P n S d).card ≤ 4*M := by
  have h := card_rowNbr_le (d := d) (fun a ha _ ↦ g.right_mem hlo hhi (hS ha)) (fun a ha _ ↦ ht a ha)
    (fun a ha hd ↦ by rw [← hd]; exact hQ a ha)
  simpa [rightMenu, Nat.mul_assoc, ← Nat.mul_assoc 2 2 M] using h

lemma Dyad.age_pair (g : Dyad P k T) (hi : n < 2^(k+1)) (ha : a ∈ window P n k) :
    2^depth k ≤ P.idx (P.era a) a ∧ 2^depth k ≤ P.idx (P.era (n-a)) (n-a) := by
  have h := (mem_Ico.mp ha).1
  have ho := ordered ha
  exact ⟨g.age a h (ho.trans ((Nat.sub_le ..).trans_lt hi)),
    g.age _ (h.trans ho.le) ((Nat.sub_le ..).trans_lt hi)⟩

lemma period_le_of_age {x : ℕ} (h : 1 ≤ P.idx (P.era x) x) : (P.layout (P.era x)).period ≤ x :=
  (Nat.one_le_div_iff (P.layout (P.era x)).period_pos).mp h

/-- The raw top window is a fixed function of the *new* epoch, not the old partner.
When the requested width exceeds the whole grid this clips the width as well as the start. -/
def topSlot (P : SitePlan) (span : ℕ → ℕ) (t : ℕ) : Slot :=
  let top := 2*(P.layout t).half
  ⟨top - span t, top - (top - span t)⟩

/-- Literal sufficient few-promotion cut; e.g. use `span r = 64*wmax r`. Alternatively
use a smaller geometric `few` and prove its implication to this test on represented sites. -/
def slabFew (P : SitePlan) (span : ℕ → ℕ) (l r : ℕ) : Prop :=
  (P.layout l).half ≤ (P.layout r).half ∧ (topSlot P span r).start ≤ 2*(P.layout l).half

lemma slabFew_period {span : ℕ → ℕ} {l r : ℕ} (h : slabFew P span l r) :
    (P.layout l).period ≤ (P.layout r).period := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 h.1)

theorem slabFew_64 (P : SitePlan) (wmax : ℕ → ℕ) (l r : ℕ) :
    slabFew P (fun t ↦ 64*wmax t) l r ↔ (P.layout l).half ≤ (P.layout r).half ∧
      (P.layout r).half ≤ (P.layout l).half + 32*wmax r := by
  unfold slabFew topSlot; dsimp only; omega

theorem quarter_tendsto : Tendsto quarter atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (Nat.tendsto_div_const_atTop (by decide : 4≠0))

section Time
variable {C : E66Time.Calendar} {level : ℕ → ℕ}

/-- Uniform double-exponential macro age down to the *physical quarter*, not just at the
right-hand near window. With `r` the round at a site, `k < 40*2^r`, so the exponent in
`age_min` is at least a constant times `sqrt k`. -/
theorem eventually_quarter_age (h : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L) :
    ∀ᶠ k in atTop, ∀ x, quarter k ≤ x → x < 2^(k+1) → let r := E66Time.round C.N (C.era x)
      k < 40*2^r ∧ 2^(2^(r/2)) ≤ C.age x ∧ 2^(depth k) ≤ C.age x := by
  obtain ⟨x₀,hx₀⟩ := (h.eventually_scale hj hd hN hL).exists_forall_of_atTop
  have hpoly : E66Time.PolyBound (fun r : ℕ ↦ (r+7)^3) := ⟨343,3,fun r ↦ by
    change (r+7)^3 ≤ _
    calc _ ≤ (7*(r+1))^3 := Nat.pow_le_pow_left (by omega) 3
         _ = _ := by ring⟩
  obtain ⟨r₀,hr₀⟩ := (hpoly.eventually_lt_pow_div (by decide : 0 < 2)).exists_forall_of_atTop
  obtain ⟨x₁,hx₁⟩ := (h.round_era_tendsto.eventually_ge_atTop r₀).exists_forall_of_atTop
  filter_upwards [quarter_tendsto.eventually_ge_atTop x₀,quarter_tendsto.eventually_ge_atTop x₁,
    quarter_tendsto.eventually_ge_atTop (C.cut 0)] with k hk₀ hk₁ hk x hx _
  let r := E66Time.round C.N (C.era x)
  have hlo : k/4 ≤ x.log2 := (Nat.le_log2 (by have := (pow_pos (by decide : 0<2) (k/4)).trans_le hx; omega)).mpr hx
  have hscale := (hx₀ x (hk₀.trans hx)).2.1
  change x.log2 ≤ 9*2^r at hscale
  have hp := Nat.one_le_two_pow (n := r)
  have hkr : k < 40*2^r := by omega
  have hklog : k.log2 ≤ r+6 := by
    by_cases hz : k = 0
    · simp [hz]
    · apply Nat.le_of_lt_succ
      apply (Nat.log2_lt hz).mpr
      change k < 2^(r+7)
      rw [pow_add]; norm_num; omega
  have hage := h.age_min (hk.trans hx)
  refine ⟨hkr,hage,(Nat.pow_le_pow_right (by decide) ?_).trans hage⟩
  exact (Nat.pow_le_pow_left (by omega : k.log2+1 ≤ r+7) 3).trans
    (hr₀ r (hx₁ x (hk₁.trans hx))).le

/-- `first` directly counts a usable old-epoch menu. There is no epoch-count premise. -/
theorem eventually_dyad_of_time (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    (h : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L)
    (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n) :
    ∀ᶠ k in atTop, Dyad P k (range (E66Time.first C.N (k.log2+1))) := by
  filter_upwards [eventually_quarter_age h hj hd hN hL, eventually_nearDyad_of_time he hq h hj hd hN hL hspace,
    eventually_depth_le,quarter_tendsto.eventually_ge_atTop (C.cut 0),eventually_ge_atTop 1] with k ha hn hk hi hpos
  refine ⟨hk,hn,?_,?_⟩
  · intro x hx hhi
    have hc := hi.trans hx
    have hb := (h.era_log_bounds hc).1
    unfold E66Time.Calendar.κ at hb
    have hxk : x.log2 ≤ k := Nat.le_of_lt_succ ((Nat.log2_lt ((C.cut_pos _).trans_le hc).ne').mpr hhi)
    have hr : E66Time.round C.N (C.era x) ≤ k.log2 := (Nat.le_log2 (by omega)).mpr
      (by have := (h.half_band (C.era x)).1; omega)
    rw [he,mem_range]
    exact (E66Time.round_bounds C.N_pos _).2.trans_le ((E66Time.first_strictMono C.N_pos).monotone (by omega))
  · intro x hx hu
    change _ ≤ x / (P.layout (P.era x)).period
    rw [hq,he]; exact (ha x hx hu).2.2
/-- All represented precision levels down to the quarter are included in the same
lookahead envelope. Does not require a `NearDyad` assumption on old sites. -/
theorem eventually_levels_of_time {w : ℕ → ℕ} (h : C.Geometry w) {spacing : ℕ} (j : E66Slow.Clock spacing)
    (advance : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ x, quarter k ≤ x → x < 2^(k+1) →
      j (E66Time.round C.N (C.era x)+spacing)+advance ≤ j (k.log2+spacing)+advance := by
  filter_upwards [quarter_tendsto.eventually_ge_atTop (C.cut 0),eventually_ge_atTop 1] with k hk hpos x hx hu
  have hc := hk.trans hx
  have hb := (h.era_log_bounds hc).1
  unfold E66Time.Calendar.κ at hb
  have hhi : x.log2 ≤ k := Nat.le_of_lt_succ ((Nat.log2_lt ((C.cut_pos _).trans_le hc).ne').mpr hu)
  have hr : E66Time.round C.N (C.era x) ≤ k.log2 := (Nat.le_log2 (by omega)).mpr
    (by have := (h.half_band (C.era x)).1; omega)
  exact Nat.add_le_add_right (j.mono (Nat.add_le_add_right hr spacing)) advance
end Time
end E66Medium
