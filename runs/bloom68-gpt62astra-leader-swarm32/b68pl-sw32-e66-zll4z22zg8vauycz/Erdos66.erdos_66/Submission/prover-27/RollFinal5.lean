import Submission.RollCore
import Submission.GlobalBernoulli24

/-! # Producing one globally coherent rolling mask

All input probability estimates concern finite tables, with no consistency of the
tables between different cutoffs. The mask ultimately obtained is an assignment
to the actual `Key`s of `M`, not merely an unrelated subset of the naturals.
-/
namespace Erdos66.Roll.Model
open AdditiveCombinatorics Filter Finset
open scoped Topology

/-- Finite consistency on the actual global table. -/
theorem compact_selected (M : Model) (P : ℕ → ℕ → Prop)
    (h : ∀ B : ℕ, ∃ on : Key → Bool, ∀ n ≤ B, P n (sumRep (M.selected on) n)) :
    ∃ on : Key → Bool, ∀ n, P n (sumRep (M.selected on) n) := by
  classical
  choose on hg using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let mask : Key → Bool := fun i ↦ decide (∀ᶠ b in U, on b i = true)
  refine ⟨mask, ?_⟩
  have stable (i : Key) : ∀ᶠ b in U, (on b i = true ↔ mask i = true) := by
    by_cases hi : ∀ᶠ b in U, on b i = true
    · simp [mask, hi]
    · simpa [mask, hi] using Ultrafilter.eventually_not.mpr hi
  have hel (a : ℕ) : ∀ᶠ b in U, (a ∈ M.selected (on b) ↔ a ∈ M.selected mask) := by
    filter_upwards [stable (M.key (M.epoch a) a)] with b hb
    simp only [Model.selected, Set.mem_ofPred_eq, hb]
  intro n
  have hall := (Filter.eventually_all_finite (Set.finite_Iic n)).mpr (fun a _ ↦ hel a)
  have hle : ∀ᶠ b in U, n ≤ b := (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  obtain ⟨b, hs, hn⟩ := (hall.and hle).exists
  have hc : sumRep (M.selected (on b)) n = sumRep (M.selected mask) n := by
    simp only [sumRep_def]
    congr 1
    apply Finset.filter_congr
    rintro ⟨x,y⟩ hxy
    have h : x + y = n := by simpa using hxy
    exact and_congr (hs x (show x ≤ n by omega)) (hs y (show y ≤ n by omega))
  exact hc ▸ hg b n hn

/-- Stage failures for a finite table. Includes only targets inside both the
prefix and the stage interval. This predicate is empty for a prefix too short
to meet the stage. -/
def failStage (M : Model) (B t : ℕ) (P : ℕ → ℕ → Prop) (on : Key → Bool) : Prop :=
  ∃ n ≤ B, M.N t ≤ n ∧ n < M.N (t+1) ∧ ¬P n (sumRep (M.selected on) n)

/-- Summable finite-table estimates, uniform in the cutoff, suffice on every
sufficiently late stage. `table` may be `M.keyUniverse`, and `extend` may be
`M.liftMask`. -/
theorem selected_eventually_of_stage_budget (M : Model)
    (table : ℕ → Finset Key)
    (extend : (B : ℕ) → (↥(table B) → Bool) → Key → Bool)
    (rate : Key → ℝ) (hvalid : ∀ B, Bern.Valid (fun i : table B ↦ rate i.val))
    (P : ℕ → ℕ → Prop) (budget : ℕ → ℝ)
    (hsum : Summable budget) (hbudget : ∀ t, 0 ≤ budget t)
    (hpr : ∀ᶠ t in atTop, ∀ B, Bern.prob (fun i : table B ↦ rate i.val)
      (fun b ↦ M.failStage B t P (extend B b)) ≤ budget t) :
    ∃ on : Key → Bool, ∀ᶠ n in atTop, P n (sumRep (M.selected on) n) := by
  classical
  have ht : ∀ᶠ J in atTop, (∑' k : ℕ, budget (k+J)) < 1 :=
    (tendsto_sum_nat_add budget).eventually_lt_const zero_lt_one
  obtain ⟨T, hT⟩ := eventually_atTop.1 hpr
  obtain ⟨J,hJT,hJ⟩ := ((eventually_ge_atTop T).and ht).exists
  obtain ⟨on, hgood⟩ := M.compact_selected
    (fun n r ↦ M.N 0 ≤ n → J ≤ M.epoch n → P n r) (by
    intro B
    let bad (i : Fin (B+1)) (b : table B → Bool) := M.failStage B (i.val+J) P (extend B b)
    have htail : (∑ i : Fin (B+1), budget (i.val+J)) < 1 := calc
      _ = ∑ k ∈ range (B+1), budget (k+J) := Fin.sum_univ_eq_sum_range _ _
      _ ≤ ∑' k : ℕ, budget (k+J) := ((summable_nat_add_iff J).2 hsum).sum_le_tsum _
        (fun k _ ↦ hbudget _)
      _ < 1 := hJ
    obtain ⟨b,hb⟩ := Bern.exists_avoid_of_sum_lt_one _ (hvalid B) bad (fun i ↦ budget (i.val+J))
      (fun i ↦ hT _ (by omega) B) htail
    refine ⟨extend B b, ?_⟩
    intro n hnB h0 he
    have heB := (M.epoch_le_self h0).trans hnB
    let i : Fin (B+1) := ⟨M.epoch n - J, by omega⟩
    have hi : i.val + J = M.epoch n := Nat.sub_add_cancel he
    by_contra h
    apply hb i
    change M.failStage B (i.val+J) P (extend B b)
    rw [hi]
    exact ⟨n,hnB,(M.epoch_mem h0).1,(M.epoch_mem h0).2,h⟩)
  exact ⟨on, ((eventually_ge_atTop (M.N 0)).and
    (M.tendsto_epoch.eventually (eventually_ge_atTop J))).mono fun n hn ↦ hgood n hn.1 hn.2⟩

/-- Global assembly against any already-known principal term. The error may be
scaled by `log n` with stage-dependent tolerance. -/
theorem selected_limit_of_stage_budget (M : Model)
    (table : ℕ → Finset Key)
    (extend : (B : ℕ) → (↥(table B) → Bool) → Key → Bool)
    (rate : Key → ℝ) (hvalid : ∀ B, Bern.Valid (fun i : table B ↦ rate i.val))
    (target : ℕ → ℝ) (c : ℝ)
    (hmain : Tendsto (fun n : ℕ ↦ target n / Real.log n) atTop (𝓝 c))
    (tol : ℕ → ℝ) (htol : Tendsto tol atTop (𝓝 0))
    (budget : ℕ → ℝ) (hsum : Summable budget) (hbudget : ∀ t, 0 ≤ budget t)
    (hpr : ∀ᶠ t in atTop, ∀ B, Bern.prob (fun i : table B ↦ rate i.val)
      (fun b ↦ ∃ n ≤ B, M.N t ≤ n ∧ n < M.N (t+1) ∧
        tol (M.epoch n) * Real.log n < |(sumRep (M.selected (extend B b)) n : ℝ) - target n|) ≤ budget t) :
    ∃ on : Key → Bool,
      Tendsto (fun n ↦ (sumRep (M.selected on) n : ℝ) / Real.log n) atTop (𝓝 c) := by
  let P := fun (n r : ℕ) ↦ |(r : ℝ) - target n| ≤ tol (M.epoch n) * Real.log n
  have hpr' : ∀ᶠ t in atTop, ∀ B, Bern.prob (fun i : table B ↦ rate i.val)
      (fun b ↦ M.failStage B t P (extend B b)) ≤ budget t := by
    simpa only [failStage, P, not_le] using hpr
  obtain ⟨on,hon⟩ := M.selected_eventually_of_stage_budget table extend rate hvalid P budget
    hsum hbudget hpr'
  refine ⟨on, Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  have hd := half_pos hδ
  filter_upwards [hon, (htol.comp M.tendsto_epoch).eventually_lt_const hd,
    Metric.tendsto_nhds.mp hmain (δ/2) hd, eventually_ge_atTop 2] with n hn hεn htn h₂n
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast show 1 < n by omega)
  have herr : dist ((sumRep (M.selected on) n : ℝ) / Real.log n) (target n / Real.log n)
      ≤ tol (M.epoch n) := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hl]
    exact (div_le_iff₀ hl).mpr hn
  exact (dist_triangle _ (target n / Real.log n) c).trans_lt ((add_lt_add (herr.trans_lt hεn) htn).trans_eq (add_halves δ))

/-- A compressed profile union, and one uncompressed event per actual target.
The same `Bern.prob` and key law appear on every bound. `rawErr` may already
be a (small) sum of several bad-packet and distant-pair tails. -/
theorem prob_failStage_le_profiles (M : Model) {B t : ℕ}
    {K : Type*} [Fintype K] (rates : K → ℝ) (hr : Bern.Valid rates)
    (extend : (K → Bool) → Key → Bool) (P : ℕ → ℕ → Prop)
    {T : Type*} (S : Finset T) (near : T → (K → Bool) → Prop)
    (raw : ℕ → (K → Bool) → Prop) (nearErr rawErr : ℝ)
    (hnear : ∀ s ∈ S, Bern.prob rates (near s) ≤ nearErr)
    (hraw : ∀ n ∈ Ico (M.N t) (M.N (t+1)), n ≤ B → Bern.prob rates (raw n) ≤ rawErr)
    (raw_nonneg : 0 ≤ rawErr)
    (covers : ∀ n ∈ Ico (M.N t) (M.N (t+1)), n ≤ B → ∀ b : K → Bool,
      ¬P n (sumRep (M.selected (extend b)) n) → (∃ s ∈ S, near s b) ∨ raw n b) :
    Bern.prob rates (fun b ↦ M.failStage B t P (extend b)) ≤
      (S.card : ℝ) * nearErr + ((M.N (t+1) - M.N t : ℕ) : ℝ) * rawErr := by
  classical
  let V := (Ico (M.N t) (M.N (t+1))).filter (· ≤ B)
  let F (i : ↥S ⊕ ↥V) (b : K → Bool) := Sum.elim (fun s : S ↦ near s.val b)
    (fun n : V ↦ raw n.val b) i
  calc
    _ ≤ Bern.prob rates (fun b ↦ ∃ i, F i b) := Bern.prob_mono hr (by
      rintro b ⟨n,hnB,h₁,h₂,hf⟩
      rcases covers n (mem_Ico.mpr ⟨h₁,h₂⟩) hnB b hf with ⟨s,hs,h⟩ | h
      · exact ⟨Sum.inl ⟨s,hs⟩,h⟩
      · exact ⟨Sum.inr ⟨n,mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,h₂⟩,hnB⟩⟩,h⟩)
    _ ≤ ∑ i, Bern.prob rates (F i) := Bern.prob_exists_le_sum hr F
    _ ≤ ∑ i : ↥S ⊕ ↥V, Sum.elim (fun _ => nearErr) (fun _ => rawErr) i := sum_le_sum (by
      rintro (i|n) _
      · exact hnear i.val i.prop
      · exact hraw n.val (mem_filter.mp n.prop).1 (mem_filter.mp n.prop).2)
    _ = (S.card : ℝ) * nearErr + (V.card : ℝ) * rawErr := by
      rw [Fintype.sum_sum_type]; simp [nsmul_eq_mul]
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ raw_nonneg)
      exact_mod_cast (Finset.card_filter_le _ _).trans (Nat.card_Ico _ _).le

/-- Input contract for the close/remote construction. Per-stage tests may use
the finite table up to the horizon B. The only semantic assumption on the
near tests is that at least one is triggered if neither the ideal bound nor
the raw-error alternative holds. -/
theorem selected_limit_of_profiles (M : Model) (hl : Monotone M.left)
    (table : ℕ → Finset Key)
    (extend : (B : ℕ) → (↥(table B) → Bool) → Key → Bool)
    (rate : Key → ℝ) (hvalid : ∀ B, Bern.Valid (fun i : table B ↦ rate i.val))
    (target : ℕ → ℝ) (c : ℝ)
    (hmain : Tendsto (fun n : ℕ ↦ target n / Real.log n) atTop (𝓝 c))
    (tol : ℕ → ℝ) (htol : Tendsto tol atTop (𝓝 0))
    {T : ℕ → Type*} (S : (t : ℕ) → Finset (T t))
    (near : (B t : ℕ) → T t → (↥(table B) → Bool) → Prop)
    (rawErr : (B t n : ℕ) → (↥(table B) → Bool) → Prop)
    (p q : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (hsum : Summable (fun t ↦ ((S t).card : ℝ) * p t + ((M.N (t+1)-M.N t : ℕ) : ℝ) * q t))
    (hnear : ∀ᶠ t in atTop, ∀ B s, s ∈ S t →
      Bern.prob (fun i : table B ↦ rate i.val) (near B t s) ≤ p t)
    (hraw : ∀ᶠ t in atTop, ∀ B n, n ∈ Ico (M.N t) (M.N (t+1)) → n ≤ B →
      Bern.prob (fun i : table B ↦ rate i.val) (rawErr B t n) ≤ q t)
    (covers : ∀ᶠ t in atTop, ∀ B n, n ∈ Ico (M.N t) (M.N (t+1)) → n ≤ B →
      ∀ b : ↥(table B) → Bool,
      tol t * Real.log n < |(sumRep (M.selected (extend B b)) n : ℝ) - target n| →
      (∃ s ∈ S t, near B t s b) ∨ rawErr B t n b) :
    ∃ on : Key → Bool,
      Tendsto (fun n ↦ (sumRep (M.selected on) n : ℝ) / Real.log n) atTop (𝓝 c) := by
  refine M.selected_limit_of_stage_budget table extend rate hvalid target c hmain tol htol _
    hsum (fun t => add_nonneg (mul_nonneg (Nat.cast_nonneg' _) (hp t))
      (mul_nonneg (Nat.cast_nonneg' _) (hq t))) ?_
  filter_upwards [hnear,hraw,covers] with t ht hq' hc
  intro B
  let P (n r : ℕ) : Prop := |(r : ℝ) - target n| ≤ tol (M.epoch n) * Real.log n
  have h := M.prob_failStage_le_profiles (B := B) (t := t) _ (hvalid B) (extend B) P (S t)
    (near B t) (rawErr B t) (p t) (q t) (ht B) (hq' B) (hq t) (by
      intro n hn hB b hh
      have he := M.epoch_eq_of_mem hl (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
      apply hc B n hn hB b
      have hb := lt_of_not_ge hh
      simpa [P, he] using hb)
  simpa only [failStage,P,not_le] using h

end Erdos66.Roll.Model
