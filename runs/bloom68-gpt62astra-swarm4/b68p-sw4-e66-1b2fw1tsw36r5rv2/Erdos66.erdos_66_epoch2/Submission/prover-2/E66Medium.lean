import Submission.E66MediumBudget

/-! # The medium bad family: table-law tail and final Bernoulli degree

This is the actual matrix of pairs with small left endpoint but past the physical quarter.
No small-column-cap, mean, row-count, overlap, or independent-site assumption is made.
`Cells` is the local interface to the geometric candidate count and prime units; the
old-erasure saving is tested separately on each represented address pair.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Certificate
open Finset Filter MeasureTheory Real Asymptotics
open scoped Classical Topology
namespace E66Medium

variable {P : SitePlan} {n k M B : ℕ} {S : Finset ℕ} {J : ℝ} {del : Address → Address → Finset Link}

structure Cells (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Address → Address → Finset Link)
    (M B : ℕ) (J : ℝ) : Prop where
  inputs : Inputs P n S del M J
  cap : Cap P n S del (C_B P n S B)
  units : Units P n S del

/-- Only the geometric frozen count in **nonempty** cells is passed across from f100. -/
theorem Cells.of_frozen (hi : Inputs P n S del M J) (hu : Units P n S del)
    (hf : ∀ d e, (cell P n S d e).Nonempty → ∀ r u,
      E66Far.frozenCount P d.1 (del d e) (rightSites P n S d e u) r ≤ B) : Cells P n S del M B J :=
  ⟨hi,cap_sparse_of_incident hf,hu⟩

/-- Model-price constructor requiring prime size only on the represented sites (early
fallback cohorts need not fit). `withModelPrices` changes neither incidence nor shifts. -/
theorem inputs_model (hreg : ∀ t, (P.layout t).Regular) (hJ : 1 ≤ J)
    (ht : ∀ a ∈ S, TagOK P M a ∧ TagOK P M (n-a))
    (hp : ∀ a ∈ S, ∀ x ∈ ({a,n-a} : Finset ℕ), ∀ l ∈ (P.layout (P.era x)).links, P.prime l.bits ≤ 2^l.bits)
    (hprod : ∀ a ∈ S, rootQ P (P.era (n-a)) / (J*rootQ P (P.era a)) ≤
      E66Far.testedProduct P (P.era a) (del (P.addr a) (P.addr (n-a)))) : Inputs P.withModelPrices n S del M J :=
  ⟨hJ,ht,fun a ha ↦ ⟨model_priceBound (hreg _) (hp a ha a (by simp)) _,
    model_priceBound (hreg _) (hp a ha (n-a) (by simp)) _⟩,hprod⟩

/-- A physical constructor for the model-priced plan, with *no* a priori price, cap-sum
or tested-product inequality. The selected monitors must be distinct, deleted, active
old links; only their actual native wrapper losses are charged. The raw frozen count
itself is deliberately the f100 handoff, not an estimated random count. -/
theorem Cells.model (hreg : ∀ t, (P.layout t).Regular) (hJ : 1 ≤ J)
    (ht : ∀ a ∈ S, TagOK P M a ∧ TagOK P M (n-a))
    (hp : ∀ a ∈ S, ∀ x ∈ ({a,n-a} : Finset ℕ), ∀ l ∈ (P.layout (P.era x)).links, P.prime l.bits ≤ 2^l.bits)
    (hmon : ∀ a ∈ S, ∃ F ⊆ del (P.addr a) (P.addr (n-a)) ∩ P.activeLinks (P.era a),
      (P.layout (P.era (n-a))).half ≤ (P.layout (P.era a)).half + ∑ l ∈ F, l.bits ∧
      (∏ l ∈ F, (E66Far.wraps l.xs.radix (P.guard l.bits) (P.prime l.bits):ℝ)) ≤ J)
    (hu : Units P n S del) (hf : ∀ d e, (cell P n S d e).Nonempty → ∀ r u,
      E66Far.frozenCount P d.1 (del d e) (rightSites P n S d e u) r ≤ B) : Cells P.withModelPrices n S del M B J := by
  refine Cells.of_frozen (inputs_model hreg hJ ht hp ?_) hu hf
  intro a ha
  obtain ⟨F,hF,hbits,hwrap⟩ := hmon a ha
  exact tested_of_wrapped_monitors hJ hF hbits hwrap

/-- An optional sharper reading of the clock bound in physical dyad units. -/
theorem sqrt_age_of_round {k r j : ℕ} (h : k < 40*2^r) (hj : 2^(2^(r/2)) ≤ j) :
    2^(k.sqrt/10) ≤ j := by
  let v := 2^(r/2)
  have hpow : 2^r ≤ 2*v^2 := by
    calc (2:ℕ)^r ≤ 2^((r/2)*2+1) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = _ := by rw [pow_succ',pow_mul]
  have hs : k.sqrt < 10*v := Nat.sqrt_lt'.mpr (by
    have h₀ : 0 < v := pow_pos (by decide) _
    nlinarith only [h,hpow, sq_pos_of_pos h₀])
  exact (Nat.pow_le_pow_right (by decide) (by omega : k.sqrt/10 ≤ v)).trans hj

theorem eventually_sqrt_age_of_time {C : E66Time.Calendar} {level : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t) (g : C.Geometry (E66Time.width level))
    (hj : ∀ n, level n ≤ n) (hd : E66Time.PolyBound (E66Time.pieces level))
    (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L) :
    ∀ᶠ k : ℕ in atTop, ∀ x, quarter k ≤ x → x < 2^(k+1) → 2^(k.sqrt/10) ≤ P.idx (P.era x) x := by
  filter_upwards [eventually_quarter_age g hj hd hN hL] with k hk x hx hu
  have hh := hk x hx hu
  change _ ≤ x/(P.layout (P.era x)).period
  rw [hq,he]; exact sqrt_age_of_round hh.1 hh.2.1

/-- Use the *one-stage* bound for all hubs frozen. There is no approximation of the
master law and no bound on the unconditioned center supplied by the caller. -/
theorem measure_oneStage (hs : Sites P n S) (hc : Cap P n S del (C_B P n S B)) (hu : Units P n S del)
    {η : ℝ} (hη : 0 < η) (hk : 1 ≤ k)
    (hr : ∀ d, rowCap P n S (C_B P n S B) d ≤ η/2000)
    (hcol : ∑ e ∈ rights P n S, colCap P S del (C_B P n S B) e ≤ η/2000) :
    P.tableLaw.real {x | (k:ℝ)*η < mass P n S x} ≤ exp (-(2:ℝ)*k) := by
  let b := η/2000
  have hb : 0 < b := by dsimp only [b]; positivity
  have H := measure_upper_of_sum_colCap hs hc hu (B := b) (s := (k:ℝ)*η) (z := b⁻¹) hb
    (inv_pos.mpr hb).le (fun d _ ↦ hr d) hcol
  refine (measureReal_mono (s₂ := {x : P.Master | (k:ℝ)*η ≤ mass P n S x}) ?_).trans (H.trans ?_)
  · intro x hx
    change (k:ℝ)*η ≤ mass P n S x
    exact (show (k:ℝ)*η < mass P n S x from hx).le
  apply exp_le_exp.mpr
  rw [inv_mul_cancel₀ hb.ne',mul_div_cancel_right₀ _ hb.ne']
  have ht : b⁻¹*((k:ℝ)*η) = 2000*k := by dsimp only [b]; field_simp
  rw [ht]; have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [exp_one_lt_three,hk']

variable {m b D : ℕ → ℕ} {loss : ℕ → ℝ} {T : ℕ → Finset ℕ}

/-- Both required f96 cap comparisons, *uniform in the target, few selection and deletion
matrix*. Works even with a prescribed degree other than our explicit degree witness. -/
theorem eventually_caps (hg : ∀ᶠ k in atTop, Dyad P k (T k))
    (hf : SubexpBudget (fun k ↦ budget k (m k) (b k) (T k).card (loss k)))
    (hD : (fun k ↦ (D k:ℝ)) =o[atTop] (fun k ↦ (depth k:ℝ))) (K : ℝ) :
    ∀ᶠ k in atTop, ∀ {n S del}, n ∈ band k → S ⊆ window P n k →
      (∀ a ∈ S, (P.layout (P.era a)).period ≤ (P.layout (P.era (n-a))).period) →
      Inputs P n S del (m k) (loss k) → let η := exp (-K*D k)
      (∀ d, rowCap P n S (C_B P n S (b k)) d ≤ η/2000) ∧
        ∑ e ∈ rights P n S, colCap P S del (C_B P n S (b k)) e ≤ η/2000 := by
  filter_upwards [hg,eventually_absorb hf hD K (by norm_num : (0:ℝ)<2000)] with k g ht n S del hn hS hQ hi
  have H := medium_caps g (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 hS hQ hi (b k)
  have hc := bounds_le_budget k (m k) (b k) (T k).card (loss k)
  exact ⟨fun d ↦ (H.1 d).trans (hc.1.trans ht), H.2.trans (hc.2.trans ht)⟩

lemma band_log2 {n k : ℕ} (h : n ∈ band k) : n.log2 = k := by
  have hn : 0 < n := (pow_pos (by decide) _).trans_le (mem_Ico.mp h).1
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hn.ne').mpr (mem_Ico.mp h).2))
    ((Nat.le_log2 hn.ne').mpr (mem_Ico.mp h).1)

/-- The actual certificate `bad 1` family, as a function of the master table and target. -/
abbrev bad1 (P : SitePlan) (few : ℕ → ℕ → Prop) (x : P.Master) (n : ℕ) :=
  realized P n (medium P n n.log2 few) x

lemma bad1_noLoop (hm : Monotone P.era) (few : ℕ → ℕ → Prop) (x : P.Master) (n : ℕ) :
    ∀ a ∈ bad1 P few x n, (P.host (P.shift x)).key a ≠ (P.host (P.shift x)).key (n-a) := by
  intro a ha
  have hs := (mem_inter.mp ha).1
  exact keys_separated (sites hm (medium_sub ..)) a hs a hs

variable {few : ℕ → ℕ → Prop} {delAt : ℕ → ℕ → Address → Address → Finset Link}

/-- Exactly the `i=1` field of `Marginal.badTail`, even for `K=0`. The strict inequality,
dyadic prefactor, mass on the literal realized pool, and ordinary `n` in the band all match. -/
theorem bad1Tail (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hg : ∀ᶠ k in atTop, Dyad P k (T k))
    (hf : SubexpBudget (fun k ↦ budget k (m k) (b k) (T k).card (loss k)))
    (hD : (fun k ↦ (D k:ℝ)) =o[atTop] (fun k ↦ (depth k:ℝ)))
    (hc : ∀ᶠ k in atTop, ∀ n ∈ band k, Cells P n (medium P n k few) (delAt k n) (m k) (b k) (loss k)) :
    ∀ K : ℕ, ∀ᶠ k in atTop, ∀ n ∈ band k,
      P.tableLaw.real {x | (k:ℝ)*exp (-(K:ℝ)*D k) < (P.host (P.shift x)).mass n (bad1 P few x n)} ≤ exp (-(2:ℝ)*k) := by
  intro K
  filter_upwards [eventually_caps hg hf hD K,hc,eventually_ge_atTop 1] with k hnum hcells hk n hn
  have c := hcells n hn
  have hs := medium_sub P n k few
  have hh := hnum hn hs (fun a ha ↦ hq (hm (ordered (hs ha)).le)) c.inputs
  simpa only [bad1,band_log2 hn] using measure_oneStage (sites hm hs) c.cap c.units
    (exp_pos (-(K:ℝ)*D k)) hk hh.1 hh.2

/-- The `bad 1` fields of the selection certificate. Kept separate from `bad 0`, the
good matching and the many-promotions/prefix raw remainder. -/
structure Bad1Certificate (P : SitePlan) (few : ℕ → ℕ → Prop) (D : ℕ → ℕ) : Prop where
  noLoop : ∀ x n, ∀ a ∈ bad1 P few x n, P.key a ≠ P.key (n-a)
  pos : ∀ k, 0 < D k
  small : ∀ᶠ k in atTop, D k ≤ k
  degree_bound : ∀ x, ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ a ∈ bad1 P few x n,
    overlap (P.host (P.shift x)) n (bad1 P few x n) a ≤ D k
  tail : ∀ K : ℕ, ∀ᶠ k in atTop, ∀ n ∈ band k,
    P.tableLaw.real {x | (k:ℝ)*exp (-(K:ℝ)*D k) < (P.host (P.shift x)).mass n (bad1 P few x n)} ≤ exp (-(2:ℝ)*k)

/-- Handoff to actual `Parts`, allowing finite-exception fallbacks or a further
(table-dependent) thinning of the medium family. Neither changes the degree witness. -/
theorem Bad1Certificate.for_parts (h : Bad1Certificate P few D) (A : (x : P.Master) → Parts (P.host (P.shift x)))
    (hsub : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ x, (A x).bad 1 n ⊆ bad1 P few x n) :
    (∀ x, ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ a ∈ (A x).bad 1 n,
      overlap (P.host (P.shift x)) n ((A x).bad 1 n) a ≤ D k) ∧
    ∀ K : ℕ, ∀ᶠ k in atTop, ∀ n ∈ band k,
      P.tableLaw.real {x | (k:ℝ)*exp (-(K:ℝ)*D k) < (P.host (P.shift x)).mass n ((A x).bad 1 n)} ≤ exp (-(2:ℝ)*k) := by
  constructor
  · intro x
    filter_upwards [hsub,h.degree_bound x] with k hs hd n hn a ha
    exact (card_le_card (filter_subset_filter _ (hs n hn x))).trans (hd n hn a (hs n hn x ha))
  · intro K
    filter_upwards [hsub,h.tail K] with k hs ht n hn
    refine (measureReal_mono ?_).trans (ht n hn)
    intro x hx
    change (k:ℝ)*exp (-(K:ℝ)*D k) < (P.host (P.shift x)).mass n ((A x).bad 1 n) at hx
    exact hx.trans_le (sum_le_sum_of_subset_of_nonneg (hs n hn x) (fun a _ _ ↦
      mul_nonneg ((P.host (P.shift x)).bias _).property.1 ((P.host (P.shift x)).bias _).property.1))

theorem certificate {span : ℕ → ℕ} (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hg : ∀ᶠ k in atTop, Dyad P k (T k)) (hcst : Slow m b (fun k ↦ (T k).card) loss)
    (hgates : ∀ᶠ k in atTop, ∀ n ∈ band k, Cells P n (medium P n k few) (delAt k n) (m k) (b k) (loss k))
    (htop : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ a ∈ medium P n k few,
      slabFew P span (P.era a) (P.era (n-a)) ∧ topSlot P span (P.era (n-a)) ∈ P.extra (P.era (n-a))) :
    Bad1Certificate P few (fun k ↦ degree (m k) (b k) (T k).card) := by
  refine ⟨bad1_noLoop hm few,fun _ ↦ degree_pos .., hcst.degree_small,?_, bad1Tail hm hq hg hcst.costs hcst.degree_o hgates⟩
  intro x
  filter_upwards [hg,hgates,htop] with k g hG hT n hn a ha
  simp only [bad1,band_log2 hn] at ha ⊢
  have H := hG n hn
  exact medium_degree hm g (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 (medium_sub ..) H.inputs.tags
    (fun a ha ↦ (hT n hn a ha).1) (fun a ha ↦ (hT n hn a ha).2) H.cap x ha

/-- Direct application to f83 with the cost of the actual `first` menu. Use
`slow_of_clock` to construct `hcost` from per-round complexity instead of assuming
that the final degree or sum of prices is small. -/
theorem certificate_of_time {C : E66Time.Calendar} {level span : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t) (g : C.Geometry (E66Time.width level))
    (hj : ∀ n, level n ≤ n) (hd : E66Time.PolyBound (E66Time.pieces level))
    (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L) (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n)
    (hcost : Slow m b (fun k ↦ E66Time.first C.N (k.log2+1)) loss)
    (hgates : ∀ᶠ k in atTop, ∀ n ∈ band k, Cells P n (medium P n k few) (delAt k n) (m k) (b k) (loss k))
    (htop : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ a ∈ medium P n k few,
      slabFew P span (P.era a) (P.era (n-a)) ∧ topSlot P span (P.era (n-a)) ∈ P.extra (P.era (n-a))) :
    Bad1Certificate P few (fun k ↦ degree (m k) (b k) (E66Time.first C.N (k.log2+1))) := by
  have h := eventually_dyad_of_time he hq g hj hd hN hL hspace
  simpa only [card_range] using certificate (he ▸ C.era_mono) (period_mono_of_time g hq) h
    (by simpa only [card_range] using hcost) hgates htop

lemma Dyad.withTop {U : Finset ℕ} (g : Dyad P k U) (span : ℕ → ℕ) : Dyad (withTop P span) k U :=
  ⟨g.depth_le,⟨g.near.menu,g.near.buffer⟩,g.old,g.age⟩

lemma Cells.withTop (c : Cells P n S del M B J) (span : ℕ → ℕ) : Cells (withTop P span) n S del M B J :=
  ⟨⟨c.inputs.one_le,c.inputs.tags,c.inputs.prices,c.inputs.tested⟩,c.cap,c.units⟩

/-- Ready-to-use literal fixed-cut policy. The top-slot membership and span checks are
both discharged, not new assumptions on encoded-key coincidences. -/
theorem certificate_withTop {span : ℕ → ℕ} (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hg : ∀ᶠ k in atTop, Dyad P k (T k)) (hcst : Slow m b (fun k ↦ (T k).card) loss)
    (hgates : ∀ᶠ k in atTop, ∀ n ∈ band k, Cells P n (medium P n k (slabFew P span)) (delAt k n) (m k) (b k) (loss k)) :
    Bad1Certificate (withTop P span) (slabFew P span) (fun k ↦ degree (m k) (b k) (T k).card) := by
  apply certificate (P := withTop P span) (delAt := delAt) hm hq (hg.mono (fun _ g ↦ g.withTop span)) hcst
    (hgates.mono (fun _ c n hn ↦ (c n hn).withTop span))
  exact .of_forall fun _ _ _ _ ha ↦ ⟨(mem_medium.mp ha).2.2.2,top_mem_withTop ..⟩
/-- Full slow-clock adapter. The caller pays a finite tag/raw/wrapper/snapshots-per-round
charge, rather than hypothesizing a small *total* degree, row price, or exposure. The
`few` classifier can be the exact promotion cut from a geometric producer, not necessarily
all of `slabFew`. Costs at all represented sites fit by `eventually_levels_of_time`. -/
theorem certificate_of_clock {C : E66Time.Calendar} {level span : ℕ → ℕ} (c : Costs) {spacing advance : ℕ}
    (j : E66Slow.Clock spacing) (hjcost : ∀ᶠ k : ℕ in atTop, c.charge (j (k.log2+spacing)+advance) ≤ k.log2+1)
    (hcN : ∀ r, C.N r ≤ peak c.epochs (j (r+spacing)+advance))
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t) (g : C.Geometry (E66Time.width level))
    (hj : ∀ n, level n ≤ n) (hd : E66Time.PolyBound (E66Time.pieces level))
    (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L) (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n)
    (hgates : ∀ᶠ k in atTop, ∀ n ∈ band k, let s := j (k.log2+spacing)+advance
      Cells P n (medium P n k few) (delAt k n) (peak c.tags s) (peak c.candidates s) ((peak c.loss s:ℝ)+1))
    (htop : ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ a ∈ medium P n k few,
      slabFew P span (P.era a) (P.era (n-a)) ∧ topSlot P span (P.era (n-a)) ∈ P.extra (P.era (n-a))) :
    Bad1Certificate P few (fun k ↦ let s := j (k.log2+spacing)+advance
      degree (peak c.tags s) (peak c.candidates s) (E66Time.first C.N (k.log2+1))) :=
  certificate_of_time he hq g hj hd hN hL hspace (slow_of_clock hjcost hcN) hgates htop
end E66Medium
