import Submission.Basic184

/-!
# High-degree localization

Split the entire support (not just a remainder after extracting cores). For
fixed `L, d ≥ 0`, stop at sets of order less than `L`, or at sets of order
`h` with cut expansion `d * h`. At a failed cut with sides of orders `x ≤ y`
the crossing edges cost at most `d * (x + y) * x ≤ 2 * d * x * y`. This is
the drop in the quadratic potential `d * h²`. Small leaves cost at most
`L` edges per vertex. Thus all edges except those internal to the retained
cores cost at most `L * q + d * q²`, **including** edges between the cores
and the uncovered vertices. In particular no assignment of vertices to
already extracted cores is necessary.

`EG184.high_degree_localization_bound` takes `L = q^(999/1000)` and
`d = q^(-1/1000)`. Every retained leaf then has the required expansion;
double counting spill incidences bounds the number of missed high-degree
vertices by `4 * q^(9991/10000)`. `EG184.high_degree_localization` gives
both this power bound and the eventual bound `q / 100`.
-/

namespace EG184
namespace Cores

variable {V : Type*}

open scoped Classical in
/-- An edge of the parent lies in one of the two children or crosses the cut. -/
private theorem inside_split {E : Finset (Sym2 V)} {S X : Finset V} {e : Sym2 V}
    (he : e ∈ inside E S) :
    e ∈ inside E X ∨ e ∈ inside E (S \ X) ∨ e ∈ cut E X (S \ X) := by
  classical
  obtain ⟨hE, hS⟩ := Finset.mem_filter.mp he
  by_cases hx : ∀ v ∈ e, v ∈ X
  · exact Or.inl (Finset.mem_filter.mpr ⟨hE, hx⟩)
  by_cases hy : ∀ v ∈ e, v ∈ S \ X
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hE, hy⟩))
  push Not at hx hy
  obtain ⟨v, hv, hvx⟩ := hx
  obtain ⟨w, hw, hwy⟩ := hy
  have hwx : w ∈ X := by
    by_contra h
    exact hwy (Finset.mem_sdiff.mpr ⟨hS w hw, h⟩)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hE, ⟨w, hw, hwx⟩,
    ⟨v, hv, Finset.mem_sdiff.mpr ⟨hS v hv, hvx⟩⟩⟩))

private theorem inside_card_le (E : Finset (Sym2 V)) (S : Finset V) :
    (inside E S).card ≤ S.card ^ 2 := by
  classical
  calc
    _ ≤ S.sym2.card := Finset.card_le_card fun e he =>
      Finset.mem_sym2_iff.mpr (Finset.mem_filter.mp he).2
    _ ≤ (S ×ˢ S).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, pow_two]

/-- The spill contains every internal edge of `S` not internal to a retained core. -/
private structure Decomposition (E : Finset (Sym2 V)) (L d : ℝ) (S : Finset V) where
  cores : Finset (Finset V)
  spill : Finset (Sym2 V)
  disjoint : (cores : Set (Finset V)).PairwiseDisjoint id
  good : ∀ C ∈ cores, C ⊆ S ∧ L ≤ (C.card : ℝ) ∧ expands E C (d * C.card)
  cover : ∀ e ∈ inside E S, e ∈ spill ∨ ∃ C ∈ cores, e ∈ inside E C
  cost : (spill.card : ℝ) ≤ L * S.card + d * (S.card : ℝ) ^ 2

/-- The sum of the two child budgets and the cost of the cut is within the parent budget. -/
private theorem split_cost {L d x y h f g c : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hs : x + y = h) (hf : f ≤ L * x + d * x ^ 2)
    (hg : g ≤ L * y + d * y ^ 2) (hc : c ≤ d * h * x) :
    f + g + c ≤ L * h + d * h ^ 2 := by
  subst h
  nlinarith only [hf, hg, hc, mul_nonneg (mul_nonneg hd hx) (sub_nonneg.mpr hxy)]

open scoped Classical in
private theorem combine {E : Finset (Sym2 V)} {L d : ℝ} {S X : Finset V}
    (hd : 0 ≤ d) (hX : X ⊆ S) (half : 2 * X.card ≤ S.card)
    (hc : ((cut E X (S \ X)).card : ℝ) ≤ d * S.card * X.card)
    (p : Decomposition E L d X) (r : Decomposition E L d (S \ X)) :
    Nonempty (Decomposition E L d S) := by
  classical
  let Y := S \ X
  let K := cut E X Y
  refine ⟨⟨p.cores ∪ r.cores, p.spill ∪ r.spill ∪ K, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.coe_union]
    exact p.disjoint.union r.disjoint fun i hi j hj _ =>
      Disjoint.mono (p.good i hi).1 (r.good j hj).1 Finset.disjoint_sdiff
  · intro C hC
    rcases Finset.mem_union.mp hC with h | h
    · obtain ⟨hs, hg⟩ := p.good C h
      exact ⟨hs.trans hX, hg⟩
    · obtain ⟨hs, hg⟩ := r.good C h
      exact ⟨hs.trans Finset.sdiff_subset, hg⟩
  · intro e he
    rcases inside_split (X := X) he with h | h | h
    · rcases p.cover e h with hF | ⟨C, hC, heC⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hF))
      · exact Or.inr ⟨C, Finset.mem_union_left _ hC, heC⟩
    · rcases r.cover e h with hF | ⟨C, hC, heC⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hF))
      · exact Or.inr ⟨C, Finset.mem_union_right _ hC, heC⟩
    · exact Or.inl (Finset.mem_union_right _ h)
  · have hn : Y.card + X.card = S.card := Finset.card_sdiff_add_card_eq_card hX
    have hxy : X.card ≤ Y.card := by omega
    have hF : (p.spill ∪ r.spill ∪ K).card ≤ p.spill.card + r.spill.card + K.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact (show ((p.spill ∪ r.spill ∪ K).card : ℝ) ≤
        p.spill.card + (r.spill.card : ℝ) + K.card by exact_mod_cast hF).trans
      (split_cost hd (Nat.cast_nonneg X.card) (by exact_mod_cast hxy)
        (by exact_mod_cast (show X.card + Y.card = S.card by omega)) p.cost r.cost hc)

/-- Recursive cut decomposition. Both scales are fixed at the root; the
expansion threshold in the recursion is relative to the current order. -/
private theorem decompose (E : Finset (Sym2 V)) (L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (S : Finset V) : Nonempty (Decomposition E L d S) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hsize : L ≤ (S.card : ℝ)
    · by_cases hexp : expands E S (d * S.card)
      · refine ⟨⟨{S}, ∅, ?_, ?_, ?_, ?_⟩⟩
        · simpa only [Finset.coe_singleton] using Set.pairwiseDisjoint_singleton S id
        · intro C hC
          obtain rfl := Finset.mem_singleton.mp hC
          exact ⟨Finset.Subset.rfl, hsize, hexp⟩
        · exact fun e he => Or.inr ⟨S, Finset.mem_singleton_self _, he⟩
        · simp only [Finset.card_empty, Nat.cast_zero]; positivity
      · unfold expands at hexp
        push Not at hexp
        obtain ⟨X, hX, half, hc⟩ := hexp
        have xpos : 0 < X.card := by
          by_contra! h
          have hz : X.card = 0 := by omega
          simp only [hz, Nat.cast_zero, mul_zero] at hc
          exact (Nat.cast_nonneg _).not_gt hc
        have hn := Finset.card_sdiff_add_card_eq_card hX
        have strict {T : Finset V} (h : T ⊆ S) (hlt : T.card < S.card) : T ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he => hlt.ne (congrArg Finset.card he)⟩
        obtain ⟨p⟩ := ih X (strict hX (by omega))
        obtain ⟨r⟩ := ih (S \ X) (strict Finset.sdiff_subset (by omega))
        exact combine hd hX half hc.le p r
    · refine ⟨⟨∅, inside E S, ?_, by simp, fun _ he => Or.inl he, ?_⟩⟩
      · simpa only [Finset.coe_empty] using
          (Set.pairwiseDisjoint_empty (f := id) : (∅ : Set (Finset V)).PairwiseDisjoint id)
      · have h₁ : ((inside E S).card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
          exact_mod_cast inside_card_le E S
        have h₂ := mul_le_mul_of_nonneg_right (le_of_not_ge hsize) (Nat.cast_nonneg (α := ℝ) S.card)
        nlinarith only [h₁, h₂, mul_nonneg hd (sq_nonneg (S.card : ℝ))]

/-- Disjoint cores of order at least `L` use at least `L` vertices each. -/
private theorem cores_mass {S : Finset V} {A : Finset (Finset V)} {L : ℝ}
    (hd : (A : Set (Finset V)).PairwiseDisjoint id)
    (hs : ∀ C ∈ A, C ⊆ S) (hL : ∀ C ∈ A, L ≤ (C.card : ℝ)) :
    (A.card : ℝ) * L ≤ S.card := by
  classical
  calc
    _ ≤ ∑ C ∈ A, (C.card : ℝ) := by
      simpa only [nsmul_eq_mul] using A.card_nsmul_le_sum _ _ hL
    _ = ((A.biUnion id).card : ℝ) := by exact_mod_cast (Finset.card_biUnion hd).symm
    _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr hs)

/-- Spending at most two ends per spill edge bounds the number of exceptional
vertices. The injection on each star uses actual neighbors in `adj E v`. -/
private theorem count_ends {E F : Finset (Sym2 V)} {H : Finset V} {k : ℝ}
    (hk : ∀ v ∈ H, k ≤ ((adj E v).card : ℝ))
    (hF : ∀ v ∈ H, ∀ e ∈ E, v ∈ e → e ∈ F) :
    (H.card : ℝ) * k ≤ (F.card : ℝ) * 2 := by
  classical
  let inc (v : V) (e : Sym2 V) := v ∈ e
  have lo (v : V) (hv : v ∈ H) : k ≤ ((F.bipartiteAbove inc v).card : ℝ) := by
    apply (hk v hv).trans
    have hle : (adj E v).card ≤ (F.bipartiteAbove inc v).card := by
      apply Finset.card_le_card_of_injOn (fun w : V => s(v,w)) ?_
        (fun _ _ _ _ h => Sym2.congr_right.mp h)
      intro w hw
      obtain ⟨e, he, hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨heE, hvE⟩ := Finset.mem_filter.mp he
      obtain ⟨hne, hwe⟩ := Finset.mem_erase.mp hw
      have hpair := (Sym2.mem_and_mem_iff hne.symm).mp ⟨hvE, Sym2.mem_toFinset.mp hwe⟩
      have hspill : s(v,w) ∈ F := by rw [← hpair]; exact hF v hv e heE hvE
      exact (Finset.mem_bipartiteAbove inc).mpr ⟨hspill, Sym2.mem_mk_left _ _⟩
    exact_mod_cast hle
  have hi (e : Sym2 V) (_ : e ∈ F) : ((H.bipartiteBelow inc e).card : ℝ) ≤ 2 := by
    have hs : H.bipartiteBelow inc e ⊆ e.toFinset := fun _ hx =>
      Sym2.mem_toFinset.mpr ((Finset.mem_bipartiteBelow inc).mp hx).2
    have hh : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
    exact_mod_cast (Finset.card_le_card hs).trans hh
  simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_card_nsmul inc lo hi

open scoped Classical in
/-- Localization with free size, density, and degree scales. Count only the
high-degree vertices outside the union, not all vertices outside the union. -/
theorem localize_at_scales (E : Finset (Sym2 V)) (U : Finset V)
    (hU : ∀ e ∈ E, ∀ v ∈ e, v ∈ U) (L d k : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    ∃ A : Finset (Finset V), (A : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ C ∈ A, C ⊆ U ∧ L ≤ (C.card : ℝ) ∧ expands E C (d * C.card)) ∧
      (A.card : ℝ) * L ≤ U.card ∧
      (((U.filter (fun v => k ≤ ((adj E v).card : ℝ))) \ A.biUnion id).card : ℝ) * k ≤
        2 * (L * U.card + d * (U.card : ℝ) ^ 2) := by
  classical
  obtain ⟨p⟩ := decompose E L d hL hd U
  refine ⟨p.cores, p.disjoint, p.good, cores_mass p.disjoint (fun C h => (p.good C h).1)
    (fun C h => (p.good C h).2.1), ?_⟩
  let H := (U.filter (fun v => k ≤ ((adj E v).card : ℝ))) \ p.cores.biUnion id
  have hdeg (v : V) (hv : v ∈ H) : k ≤ ((adj E v).card : ℝ) :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have hspill (v : V) (hv : v ∈ H) (e : Sym2 V) (he : e ∈ E) (hve : v ∈ e) : e ∈ p.spill := by
    apply (p.cover e (Finset.mem_filter.mpr ⟨he, hU e he⟩)).resolve_right
    rintro ⟨C, hC, heC⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr
      ⟨C, hC, (Finset.mem_filter.mp heC).2 v hve⟩)
  exact (count_ends hdeg hspill).trans (by linarith only [p.cost])

/-- The gap `1 - 9991/10000` absorbs the absolute constant for large orders. -/
private theorem eventually_small : ∃ q₀ : ℕ, ∀ n : ℕ, q₀ ≤ n →
    1 ≤ n ∧ 4 * (n : ℝ) ^ (9991 / 10000 : ℝ) ≤ (n : ℝ) / 100 := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, 400 ≤ (n : ℝ) ^ (9 / 10000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 400
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 1 q₀, fun n hn => ?_⟩
  have h₁ : 1 ≤ n := (le_max_left 1 q₀).trans hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr h₁
  have hh := mul_le_mul_of_nonneg_left (hq₀ n ((le_max_right 1 q₀).trans hn))
    (Real.rpow_nonneg hp.le (9991 / 10000 : ℝ))
  rw [← Real.rpow_add hp, show (9991 / 10000 : ℝ) + 9 / 10000 = 1 by norm_num,
    Real.rpow_one] at hh
  exact ⟨h₁, by linarith only [hh]⟩

end Cores

universe u

open scoped Classical in
/-- Quantitative high-degree localization on any nonempty finite support.
The implied constant in the exceptional-set estimate is at most `4`. -/
theorem high_degree_localization_bound {V : Type u} (E : Finset (Sym2 V)) (U : Finset V)
    (_hE : proper E) (hU : ∀ e ∈ E, ∀ v ∈ e, v ∈ U) (hq₁ : 1 ≤ U.card) :
    let q : ℝ := U.card
    ∃ A : Finset (Finset V), (A : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ C ∈ A, C ⊆ U ∧ q ^ (999 / 1000 : ℝ) ≤ (C.card : ℝ) ∧
        expands E C ((C.card : ℝ) ^ (63 / 64 : ℝ))) ∧
      (A.card : ℝ) ≤ q ^ (1 / 1000 : ℝ) ∧
      (((U.filter (fun v => q ^ (9999 / 10000 : ℝ) ≤ ((adj E v).card : ℝ))) \
        A.biUnion id).card : ℝ) ≤ 4 * q ^ (9991 / 10000 : ℝ) := by
  classical
  let q : ℝ := U.card
  let L := q ^ (999 / 1000 : ℝ)
  let d := q ^ (-1 / 1000 : ℝ)
  let k := q ^ (9999 / 10000 : ℝ)
  have hq : 1 ≤ q := by change (1 : ℝ) ≤ U.card; exact_mod_cast hq₁
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hL : 0 < L := Real.rpow_pos_of_pos hqp _
  have hd : 0 ≤ d := Real.rpow_nonneg hqp.le _
  have hk : 0 < k := Real.rpow_pos_of_pos hqp _
  obtain ⟨A, hdis, hgood, hcount, hbad⟩ := Cores.localize_at_scales E U hU L d k hL.le hd
  refine ⟨A, hdis, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hCU, hsize, hexp⟩ := hgood C hC
    have hmax : (C.card : ℝ) ≤ q := by
      change (C.card : ℝ) ≤ U.card; exact_mod_cast Finset.card_le_card hCU
    have hrate : (C.card : ℝ) ^ (63 / 64 : ℝ) ≤ d * C.card := calc
      _ ≤ q ^ (63 / 64 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hmax (by norm_num)
      _ ≤ q ^ ((-1 / 1000 : ℝ) + 999 / 1000) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
      _ = d * L := Real.rpow_add hqp _ _
      _ ≤ d * C.card := mul_le_mul_of_nonneg_left hsize hd
    exact ⟨hCU, hsize, fun X hX half => (mul_le_mul_of_nonneg_right hrate
      (Nat.cast_nonneg X.card)).trans (hexp X hX half)⟩
  · apply le_of_mul_le_mul_right _ hL
    calc
      (A.card : ℝ) * L ≤ q := hcount
      _ = q ^ (1 / 1000 : ℝ) * L := by
        rw [show (L : ℝ) = q ^ (999 / 1000 : ℝ) from rfl, ← Real.rpow_add hqp,
          show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  · have hdq : d * q = L := calc
      _ = q ^ (-1 / 1000 : ℝ) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L := by rw [← Real.rpow_add hqp]; norm_num [L]
    have hbalance : q ^ (9991 / 10000 : ℝ) * k = L * q := calc
      _ = q ^ ((9991 / 10000 : ℝ) + 9999 / 10000) := (Real.rpow_add hqp _ _).symm
      _ = q ^ ((999 / 1000 : ℝ) + 1) := by norm_num
      _ = L * q := by rw [Real.rpow_add hqp, Real.rpow_one]
    apply le_of_mul_le_mul_right _ hk
    calc
      _ ≤ 2 * (L * q + d * q ^ 2) := hbad
      _ = (4 * q ^ (9991 / 10000 : ℝ)) * k := by
        rw [mul_assoc (4 : ℝ), hbalance, pow_two, ← mul_assoc d, hdq]; ring

open scoped Classical in
/-- High-degree localization, uniformly in the ambient type and the supported
graph. Both bounds on the exceptional count hold for the **same** cores. -/
theorem high_degree_localization : ∃ q₀ : ℕ,
    ∀ {V : Type u} (E : Finset (Sym2 V)) (U : Finset V), proper E →
      (∀ e ∈ E, ∀ v ∈ e, v ∈ U) → q₀ ≤ U.card →
      let q : ℝ := U.card
      ∃ A : Finset (Finset V), (A : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ C ∈ A, C ⊆ U ∧ q ^ (999 / 1000 : ℝ) ≤ (C.card : ℝ) ∧
          expands E C ((C.card : ℝ) ^ (63 / 64 : ℝ))) ∧
        (A.card : ℝ) ≤ q ^ (1 / 1000 : ℝ) ∧
        let missed := (U.filter (fun v => q ^ (9999 / 10000 : ℝ) ≤ ((adj E v).card : ℝ))) \
          A.biUnion id
        (missed.card : ℝ) ≤ 4 * q ^ (9991 / 10000 : ℝ) ∧ (missed.card : ℝ) ≤ q / 100 := by
  obtain ⟨q₀, hq₀⟩ := Cores.eventually_small
  refine ⟨q₀, fun E U hE hU hq => ?_⟩
  obtain ⟨h₁, hsmall⟩ := hq₀ U.card hq
  obtain ⟨A, hdis, hgood, hcount, hbad⟩ := high_degree_localization_bound E U hE hU h₁
  exact ⟨A, hdis, hgood, hcount, hbad, hbad.trans hsmall⟩

end EG184
