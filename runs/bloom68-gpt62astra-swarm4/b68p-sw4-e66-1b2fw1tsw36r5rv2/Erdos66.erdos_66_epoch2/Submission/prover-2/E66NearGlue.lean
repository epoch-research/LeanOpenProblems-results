import Submission.E66NearReal

/-! Near caller on the installed, model-priced cohort. `trim` is the literal
f101 left window, not a cut by the maximum of the two layouts' periods. -/
set_option autoImplicit false
noncomputable section
namespace E66NearGlue
open E66Cohort E66Layout E66NearKey E66Time E66RowTags E66NearReal E66Certificate
open Finset Filter Asymptotics MeasureTheory

open scoped Classical in
private def eraStart (P : SitePlan) (x : ℕ) :=
  Nat.find (show ∃ y, P.era y = P.era x from ⟨x,rfl⟩)

def trim (P : SitePlan) (n k : ℕ) :=
  let m := n/2; let t := P.era m
  Ico (nearStart k) (max (eraStart P m) (P.idx t m * (P.layout t).period))

private theorem first_le {P : SitePlan} {a x : ℕ} (h : P.era a = P.era x) : eraStart P x ≤ a :=
  Nat.find_min' _ h

/-- Equality of the two addresses would put the midpoint between two sites of
one era and one macro index, contradicting the exclusive upper cut. -/
theorem trim_sites {P : SitePlan} (mono : Monotone P.era) {n k a : ℕ} (ha : a∈trim P n k) :
    nearStart k ≤ a ∧ a < n-a ∧ P.addr a ≠ P.addr (n-a) := by
  let m := n/2; let t := P.era m
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  change a < max (eraStart P m) (P.idx t m * (P.layout t).period) at hi
  have am : a < m := hi.trans_le (max_le (first_le rfl) (Nat.div_mul_le_self ..))
  have mr : m ≤ n-a := by dsimp [m] at *; omega
  refine ⟨lo,am.trans_le mr,fun eq ↦ ?_⟩
  have he : P.era a=P.era (n-a) := congrArg Prod.fst eq
  have hm : P.era a=t := le_antisymm (mono am.le) ((mono mr).trans_eq he.symm)
  have hj : P.idx (P.era a) a=P.idx (P.era (n-a)) (n-a) := congrArg (fun d : SitePlan.Address ↦ d.2.1) eq
  rw [← he,hm] at hj
  have jm : P.idx t m ≤ P.idx t a := (Nat.div_le_div_right mr).trans_eq hj.symm
  exact (not_le_of_gt hi) (max_le (first_le hm) ((Nat.le_div_iff_mul_le (P.layout t).period_pos).mp jm))

abbrev priced {q : Requests} (F : Factory q) (mon : ℕ → Finset Link) (span : ℕ → ℕ) :=
  (E66Policy.install mon span (F.physical {})).withModelPrices

abbrev z {q : Requests} (F : Factory q) (mon : ℕ → Finset Link) (span : ℕ → ℕ) : Policy :=
  policy F mon span (priced F mon span).chance

theorem physical_z {q : Requests} (F : Factory q) (mon : ℕ → Finset Link) (span : ℕ → ℕ) :
    F.physical (z F mon span) = priced F mon span := rfl

private theorem sum_bits_le {L : Layout} (h : L.Regular) : ∑ e ∈ L.links, e.bits ≤ L.half := by
  classical
  let bits (e : Link) := Ico e.x (e.x+e.bits)
  have sub : L.links.biUnion bits ⊆ range L.half := by
    intro i hi; obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (h.xpos.1 _ (mem_image_of_mem Link.xs he)).2.2)
  have sep : (L.links:Set Link).PairwiseDisjoint bits := by
    intro e he f hf hne; apply disjoint_left.mpr; intro i hi hj
    have hi' := mem_range.mp (sub (mem_biUnion.mpr ⟨e,he,hi⟩))
    exact hne (h.xmono he hf ((h.xpos.2 i (Nat.zero_le _) hi').unique
      ⟨mem_image_of_mem _ he, mem_Ico.mp hi⟩ ⟨mem_image_of_mem _ hf, mem_Ico.mp hj⟩))
  simpa [card_biUnion sep,bits] using card_le_card sub

/-- No late price assumption: the product of the fitted primes is at most
`2^half`, and the actual macro age dominates the site's logarithm. -/
theorem hOK {q : Requests} (F : Factory q) (mon : ℕ → Finset Link) (span : ℕ → ℕ) :
    ∀ᶠ a : ℕ in atTop, E66MixedBad.GateOK (priced F mon span) a := by
  let B := E66Policy.install mon span (F.physical {})
  filter_upwards [F.sized_sites {}, F.time_geometry.age_superpolylog F.level_le F.shape_poly F.count_poly F.spacing_poly 2,
    eventually_ge_atTop 4] with a fit age ha
  let t := F.time.era a; let L := F.schedule.layout t; let j := a/L.period
  refine ⟨fun e _ hz ↦ F.den_ne e.bits (row e) _ ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero hz)),
    B.withModelPrices_priceAt ?_⟩
  have hp (e : Link) (he : e∈L.links) : F.prime e.bits ≤ 2^e.bits := by
    have h1 := (F.spec e.bits).H_pos.trans_le (fit e he).1
    have hg : 0 < F.guard e.bits := (F.spec _).h_pos
    have h2 := (Nat.le_div_iff_mul_le (Nat.mul_pos hg (F.primeFact e.bits).out.pos)).mp h1
    change 1*(F.guard e.bits*F.prime e.bits) ≤ 2^e.bits at h2
    exact (Nat.le_mul_of_pos_left _ hg).trans (by simpa only [one_mul] using h2)
  have prod : B.primeProduct L.links ≤ (2:ℝ)^L.half := calc
    _ ≤ ∏ e∈L.links, (2:ℝ)^e.bits := prod_le_prod (fun _ _ ↦ by positivity) fun e he ↦ by exact_mod_cast hp e he
    _ = _ := prod_pow_eq_pow_sum ..
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (sum_bits_le (F.schedule.layout_regular t))
  have age' : a.log2^2 ≤ j := by simpa only [j,L,F.period_eq,t,Calendar.age] using age
  have hlog := E66MixedBad.logShift_le_band (Nat.lt_log2_self (n:=a))
  have htwo : 2 ≤ a.log2 := (Nat.le_log2 (by omega)).mpr ha
  have hl : E66Weight.logShift a ≤ j := hlog.trans (by exact_mod_cast (show a.log2+2 ≤ j by nlinarith))
  have hj : j*L.period ≤ a := Nat.div_mul_le_self ..
  have hlq := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg L.period)).trans (by exact_mod_cast hj : (j:ℝ)*L.period ≤ a)
  have hs : ((2:ℝ)^L.half)^2 = L.period := by
    simp only [Layout.period,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,Nat.mul_comm L.half 2]
  have sq : (E66Weight.w a * (2:ℝ)^L.half)^2 ≤ 1 := by
    rw [mul_pow, E66Weight.w,Real.sq_sqrt (div_nonneg (E66Weight.logShift_pos _).le (by positivity)),hs,div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith only [hlq]
  change E66Weight.w ((j+1)*L.period) * B.primeProduct L.links ≤ 1
  have ha' : a < (j+1)*L.period := (Nat.div_lt_iff_lt_mul L.period_pos).1 (Nat.lt_succ_self _)
  apply (mul_le_mul (E66Window.w_antitone ha'.le) prod (B.primeProduct_pos _).le (E66Weight.w_pos _).le).trans
  nlinarith only [sq,sq_nonneg (E66Weight.w a * (2:ℝ)^L.half-1)]

variable (inner : ℕ → ℕ) (outer : Charge {}) (mon : ℕ → Finset Link) (span : ℕ → ℕ)
local notation "F" => tuned inner outer
local notation "P" => priced F mon span

/-- No loops anywhere in the full near clip, not just on its smooth part. -/
theorem noLoop {n k a : ℕ} (ha : a∈trim P n k) : (P).key a ≠ (P).key (n-a) := by
  intro eq
  obtain ⟨he,hj,hi⟩ := SitePlan.keyAt_info eq
  exact (trim_sites (F).time.era_mono ha).2.2 (Prod.ext he (Prod.ext hj hi))

private theorem dyad_log {n k : ℕ} (hn : n ∈ band k) : n.log2 = k := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have hn₀ := ((Nat.two_pow_pos k).trans_le lo).ne'
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log2_lt hn₀).mpr hi)) ((Nat.le_log2 hn₀).mpr lo)

/-- `hel` in `settle`: the dyad threshold works for every master table. -/
theorem eligible : ∀ᶠ n : ℕ in atTop, ∀ x : (P).Master, let H := (P).host ((P).shift x)
    ((mainClip P n (trim P n n.log2) ∩ H.pool n : Finset ℕ) : Set ℕ).PairwiseDisjoint (H.support n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (near_matching F mon span (P).chance)
  filter_upwards [eventually_ge_atTop (2^N)] with n hn x
  have hk := (Nat.le_log2 ((Nat.two_pow_pos N).trans_le hn).ne').mpr hn
  exact hN n.log2 hk n Nat.lt_log2_self (trim P n n.log2) (fun _ ha ↦ (mem_Ico.mp ha).1) ((P).shift x)

/-- `hdeg` uses the bad part of the original window, realized on this same table. -/
theorem degree : ∀ x : (P).Master, ∀ᶠ k : ℕ in atTop, ∀ n∈band k, let H := (P).host ((P).shift x)
    let A := badClip P n (trim P n n.log2) ∩ H.pool n
    ∀ a∈A, overlap H n A a ≤ D₀ F k := by
  intro x; filter_upwards [near_degree F mon span (P).chance] with k h n hn
  rw [dyad_log hn]; dsimp only; intro a _
  exact h n (mem_Ico.mp hn).2 (trim P n k) (fun _ ha ↦ (mem_Ico.mp ha).1) ((P).shift x) _
    (fun _ ha ↦ mem_inter.mpr ((mem_inter.mp ha).imp_left fun hb ↦ (mem_badClip.mp hb).1)) a

/-- The `TinyMean` bound including its factor `1/2`, before fixing the shift. -/
theorem tinyMean : ∀ K : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n∈band k,
    (∫ x, ((P).host ((P).shift x)).mass n (badClip P n (trim P n n.log2) ∩ ((P).host ((P).shift x)).pool n) ∂(P).tableLaw)
      ≤ Real.exp (-(K:ℝ)*D₀ F k)*k/2 := by
  intro K; filter_upwards [tiny mon span (P).chance inner outer K (hOK F mon span)] with k h n hn
  have sites := @trim_sites P (F).time.era_mono n k
  rw [dyad_log hn,neg_mul,mul_comm (Real.exp _)]; exact h n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 (trim P n k)
    (fun _ ha ↦ ⟨(sites ha).1,(sites ha).2.1⟩) (fun _ ha ↦ (sites ha).2.2)

theorem degree_bigO : (fun k : ℕ ↦ (D₀ F k : ℝ)) =O[atTop] (fun k : ℕ ↦ ((k.log2:ℝ)+1)^2) := by
  apply IsBigO.of_bound 1
  filter_upwards [degree_le_log inner outer] with k h
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg (D₀ F k)), Real.norm_of_nonneg (sq_nonneg ((k.log2:ℝ)+1))]
  exact (by exact_mod_cast h : (D₀ F k:ℝ) ≤ k.log2).trans (by nlinarith [sq_nonneg (k.log2:ℝ)])
end E66NearGlue
