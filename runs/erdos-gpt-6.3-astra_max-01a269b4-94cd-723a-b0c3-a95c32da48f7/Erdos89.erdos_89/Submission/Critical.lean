import FormalConjecturesUtil

/-!
# Reductions for the planar distinct-distance problem

`Erdos89.critical_iff` restricts the uniform finite inequality to configurations
with the properties listed in `Erdos89.Critical`. It is an equivalence, not a
proof that all such configurations satisfy the inequality.

* A smallest violation of any given constant has strictly greater point-to-distance
  ratio than every smaller set. This implies both a bound on distance losses on
  deletion and a rigidity result for ratios of segments of equal length.
* The values of squared distances to three suitably chosen points control all
  zero-sum linear combinations of squared-distance profiles. A rational-linear
  normalization of the nonzero squared distances therefore gives a linear bound.
-/

open Filter EuclideanGeometry Finset

namespace Erdos89

variable {X : Type*} [MetricSpace X]

theorem distance_count_pos {s : Finset X} (hs : 2 ≤ #s) : 0 < distinctDistances s := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hs
  exact Finset.card_pos.mpr ⟨dist p q, Finset.mem_image.mpr
    ⟨(p,q), Finset.mem_offDiag.mpr ⟨hp,hq,hpq⟩, rfl⟩⟩

theorem minimum_le_count (s : Finset X) :
    minimalDistinctDistances X #s ≤ distinctDistances s :=
  Nat.sInf_le ⟨s, rfl, rfl⟩

theorem minimum_attained (X : Type*) [MetricSpace X] [Infinite X] (n : ℕ) :
    ∃ P : Finset X, #P = n ∧ distinctDistances P = minimalDistinctDistances X n := by
  have h : {m | ∃ P : Finset X, #P = n ∧ distinctDistances P = m}.Nonempty := by
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq X n
    exact ⟨_, P, hP, rfl⟩
  exact Nat.sInf_mem h

/-- A finite estimate which includes every set of at least two points. -/
def FiniteBound (X : Type*) [MetricSpace X] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset X, 2 ≤ #P →
    (#P : ℝ) ≤ c * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ))

theorem finiteBound_iff (X : Type*) [MetricSpace X] [Infinite X] :
    FiniteBound X ↔ (fun n : ℕ => n / (n : ℝ).log.sqrt) =O[atTop]
      (fun n => (minimalDistinctDistances X n : ℝ)) := by
  have hpos : ∀ n : ℕ, 2 ≤ n → 0 < Real.sqrt (Real.log (n : ℝ)) := fun n hn =>
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n from hn)))
  rw [Asymptotics.isBigO_iff']
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, eventually_atTop.mpr ⟨2, ?_⟩⟩
    intro n hn
    obtain ⟨P,hP,hd⟩ := minimum_attained X n
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (hpos n hn), ← hd, ← hP]
    exact h P (hP.symm ▸ hn)
  · rintro ⟨c, hc, he⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    let t := Real.sqrt (Real.log 2)
    have ht : 0 < t := by unfold t; positivity
    let C := max c ((N:ℝ) / t)
    have hcC : c ≤ C := le_max_left _ _
    have hC : 0 < C := lt_of_lt_of_le hc hcC
    refine ⟨C, hC, ?_⟩
    intro P hP
    by_cases hp : N ≤ #P
    · have hi := hN _ hp
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        div_le_iff₀ (hpos _ hP)] at hi
      refine hi.trans ?_
      have hd := minimum_le_count P
      gcongr
    · calc
        (#P : ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.le_of_lt (not_le.mp hp)
        _ ≤ C * t := (div_le_iff₀ ht).mp (le_max_right _ _)
        _ = C * (1 : ℝ) * t := by ring
        _ ≤ _ := by
          have hd : (1 : ℝ) ≤ distinctDistances P := by
            exact_mod_cast (show 1 ≤ distinctDistances P from distance_count_pos hP)
          have hl : t ≤ Real.sqrt (Real.log (#P : ℝ)) :=
            Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast hP))
          gcongr

/-- A configuration violating the bound for a given constant for the first time. -/
structure FirstViolation (C : ℝ) (P : Finset X) : Prop where
  card : 2 ≤ #P
  violates : C * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) < (#P : ℝ)
  smaller : ∀ Q : Finset X, 2 ≤ #Q → #Q < #P →
    (#Q : ℝ) ≤ C * (distinctDistances Q : ℝ) * Real.sqrt (Real.log (#Q : ℝ))

lemma FirstViolation.denser {P : Finset X} {C : ℝ} (v : FirstViolation C P) (hC : 0 < C)
    {Q : Finset X} (hQ : 2 ≤ #Q) (hs : #Q < #P) :
    (#Q : ℝ) * distinctDistances P < (#P : ℝ) * distinctDistances Q := by
  have hs' : (#Q : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hs.le
  have hq : 0 < (#Q : ℝ) := by exact_mod_cast (show 0 < #Q by omega)
  have hd : 0 < (distinctDistances Q : ℝ) := by exact_mod_cast distance_count_pos hQ
  calc
    _ ≤ C * (distinctDistances Q : ℝ) * Real.sqrt (Real.log (#P : ℝ)) * distinctDistances P := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (v.smaller Q hQ hs).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log hq hs')) (by positivity)
    _ = C * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) * distinctDistances Q := by ring
    _ < _ := mul_lt_mul_of_pos_right v.violates hd

theorem not_finiteBound_iff (X : Type*) [MetricSpace X] :
    ¬FiniteBound X ↔ ∀ C : ℝ, 0 < C → ∃ P : Finset X, FirstViolation C P := by
  classical
  unfold FiniteBound
  push Not
  constructor
  · intro h C hc
    let bad : ℕ → Prop := fun n => ∃ P : Finset X, #P = n ∧ 2 ≤ #P ∧
      C * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) < (#P : ℝ)
    have ex : ∃ n, bad n := by
      obtain ⟨P, hP, hbad⟩ := h C hc
      exact ⟨#P, P, rfl, hP, hbad⟩
    obtain ⟨P, heq, hP, hb⟩ := Nat.find_spec ex
    refine ⟨P, hP, hb, ?_⟩
    intro Q hQ hs
    by_contra! hq
    exact (Nat.find_min ex (hs.trans_eq heq)) ⟨Q, rfl, hQ, hq⟩
  · intro h C hc
    obtain ⟨P, v⟩ := h C hc
    exact ⟨P, v.card, v.violates⟩

/-- If a labeling of the lengths has the property that, in each triangle,
whenever two labels agree the third must also agree, there is just one label. -/
lemma FirstViolation.fusion {P : Finset X} {C : ℝ} (v : FirstViolation C P) (hC : 0 < C)
    {α : Type*} (f : ℝ → α)
    (h : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, q ≠ p → r ≠ p → q ≠ r →
      f (dist p q) = f (dist p r) → f (dist q r) = f (dist p q)) :
    ∃ a, ∀ d ∈ distanceSet P, f d = a := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp v.card
  let g := fun b : X => f (dist p b)
  let T := (P.erase p).image g
  have hT : T.Nonempty := ⟨g q, mem_image.mpr ⟨q, mem_erase.mpr ⟨hpq.symm, hq⟩, rfl⟩⟩
  let Q := fun a => insert p ((P.erase p).filter fun b => g b = a)
  have hQ : ∀ a, Q a ⊆ P := by
    intro a b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hp
    · exact (mem_erase.mp (mem_filter.mp hb).1).2
  have hdist : ∀ a, distanceSet (Q a) ⊆ (distanceSet P).filter fun d => f d = a := by
    intro a d hd
    obtain ⟨⟨b,c⟩, hbc, rfl⟩ := mem_image.mp hd
    obtain ⟨hb,hc,hne⟩ := mem_offDiag.mp hbc
    change b ∈ Q a at hb
    change c ∈ Q a at hc
    change b ≠ c at hne
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(b,c), mem_offDiag.mpr
      ⟨hQ a hb, hQ a hc, hne⟩, rfl⟩, ?_⟩
    change f (dist b c) = a
    rcases mem_insert.mp hb with rfl | hb
    · exact (mem_filter.mp ((mem_insert.mp hc).resolve_left hne.symm)).2
    rcases mem_insert.mp hc with rfl | hc
    · rw [dist_comm]; exact (mem_filter.mp hb).2
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    obtain ⟨hbp,hb⟩ := mem_erase.mp hb
    obtain ⟨hcp,hc⟩ := mem_erase.mp hc
    exact (h p hp b hb c hc hbp hcp hne (hb'.trans hc'.symm)).trans hb'
  by_cases hall : ∃ a ∈ T, Q a = P
  · obtain ⟨a,_,ha⟩ := hall
    refine ⟨a, fun d hd => (mem_filter.mp (hdist a ?_)).2⟩
    rw [ha]; exact hd
  push Not at hall
  have hsum : #P ≤ ∑ a ∈ T, #(Q a) := by
    have hi : ∀ a, #(Q a) = #((P.erase p).filter fun b => g b = a) + 1 := by
      intro a
      exact card_insert_of_notMem (by simp)
    simp_rw [hi]
    rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter (P.erase p) T g, filter_eq_self.mpr
      (fun b hb => mem_image_of_mem g hb), sum_const, smul_eq_mul, mul_one]
    exact (card_erase_add_one hp).symm.le.trans (Nat.add_le_add_left hT.card_pos _)
  have hcount : ∑ a ∈ T, distinctDistances (Q a) ≤ distinctDistances P := by
    calc
      _ ≤ ∑ a ∈ T, #((distanceSet P).filter fun d => f d = a) :=
        sum_le_sum fun a _ => card_le_card (hdist a)
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter (distanceSet P) T f]
        exact card_filter_le _ _
  have he : ∀ a ∈ T, #(Q a) * distinctDistances P < #P * distinctDistances (Q a) := by
    intro a ha
    have ha₂ : 2 ≤ #(Q a) := by
      obtain ⟨b,hb,hba⟩ := mem_image.mp ha
      apply one_lt_card.mpr
      exact ⟨b, mem_insert_of_mem (mem_filter.mpr ⟨hb,hba⟩), p, mem_insert_self _ _,
        (mem_erase.mp hb).1⟩
    exact_mod_cast v.denser hC ha₂ (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQ a, hall a ha⟩))
  have hh := sum_lt_sum_of_nonempty hT he
  rw [← sum_mul, ← mul_sum] at hh
  exact (not_le.mpr hh ((Nat.mul_le_mul_left _ hcount).trans
    (Nat.mul_le_mul_right _ hsum))).elim

section Coordinates

variable {F : Type*} [Field F] {P : Finset X} {C : ℝ}

/-- Deformations that preserve the ratios between directed segments in each
length class are affine, with a single slope. -/
lemma FirstViolation.same_slope (v : FirstViolation C P) (hC : 0 < C)
    (z w : X → F) (hz : Set.InjOn z P)
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → c ≠ d → dist a b = dist c d →
      (w a - w b) / (z a - z b) = (w c - w d) / (z c - z d)) :
    ∃ t : F, ∀ a ∈ P, ∀ b ∈ P, w a - w b = t * (z a - z b) := by
  let L := fun ab : ↥(P.offDiag) => dist ab.val.1 ab.val.2
  let s := fun ab : ↥(P.offDiag) =>
    (w ab.val.1 - w ab.val.2) / (z ab.val.1 - z ab.val.2)
  have hs : Function.FactorsThrough s L := by
    intro ab cd he
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp ab.prop
    obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp cd.prop
    exact h _ ha _ hb _ hc _ hd hab hcd he
  let f := Function.extend L s (fun _ => 0)
  have he : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → f (dist a b) * (z a - z b) = w a - w b := by
    intro a ha b hb hn
    apply (eq_div_iff (sub_ne_zero.mpr (hz.ne ha hb hn))).mp
    exact hs.extend_apply (fun _ => 0) ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hn⟩⟩
  have ht : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, q ≠ p → r ≠ p → q ≠ r →
      f (dist p q) = f (dist p r) → f (dist q r) = f (dist p q) := by
    intro p hp q hq r hr hqp hrp hqr hf
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hz.ne hq hr hqr))
    rw [he q hq r hr hqr]
    calc
      _ = (w p - w r) - (w p - w q) := by ring
      _ = _ := by rw [← he p hp r hr hrp.symm, ← he p hp q hq hqp.symm, hf]; ring
  obtain ⟨t, ht⟩ := v.fusion hC f ht
  refine ⟨t, ?_⟩
  intro a ha b hb
  by_cases hab : a = b
  · simp [hab]
  · have hm : dist a b ∈ distanceSet P :=
      mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hab⟩, rfl⟩
    rw [← ht _ hm, he a ha b hb hab]

/-- In particular, if ratios between equally long displacements are in a subfield,
then *all* displacement ratios are in the same subfield. -/
lemma FirstViolation.all_ratios (v : FirstViolation C P) (hC : 0 < C)
    (z : X → F) (hz : Set.InjOn z P) (K : Subfield F)
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → c ≠ d → dist a b = dist c d →
      (z a - z b) / (z c - z d) ∈ K) :
    ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, (z a - z b) / (z c - z d) ∈ K := by
  intro a ha b hb c hc d hd
  by_cases hcd : c = d
  · simp [hcd]
  have hcd' := sub_ne_zero.mpr (hz.ne hc hd hcd)
  by_contra hn
  have hnot : z a - z b ∉ Submodule.span K {z c - z d} := by
    intro hm
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
    change (k : F) * (z c - z d) = z a - z b at hk
    rw [← hk, mul_div_cancel_right₀ _ hcd'] at hn
    exact hn k.prop
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let w := fun x => (φ (z x) : F)
  have he : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, p ≠ q → r ≠ s → dist p q = dist r s →
      (w p - w q) / (z p - z q) = (w r - w s) / (z r - z s) := by
    intro p hp q hq r hr s hs hpq hrs hlen
    let k : K := ⟨_, h p hp q hq r hr s hs hpq hrs hlen⟩
    have hk : (k : F) * (z r - z s) = z p - z q := div_mul_cancel₀ _
      (sub_ne_zero.mpr (hz.ne hr hs hrs))
    have hφk := map_smul φ k (z r - z s)
    change φ ((k : F) * (z r - z s)) = k * φ (z r - z s) at hφk
    rw [hk, map_sub, map_sub] at hφk
    have hw : w p - w q = (k : F) * (w r - w s) := by
      simpa [w] using congrArg K.subtype hφk
    rw [div_eq_div_iff (sub_ne_zero.mpr (hz.ne hp hq hpq))
      (sub_ne_zero.mpr (hz.ne hr hs hrs)), hw, ← hk]
    ring
  obtain ⟨t,ht⟩ := v.same_slope hC z w hz he
  have h0 : φ (z c - z d) = 0 :=
    LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_singleton _)))
  have hw0 : w c - w d = 0 := by
    rw [map_sub] at h0
    simpa [w] using congrArg K.subtype h0
  have ht0 : t = 0 := (mul_eq_zero.mp ((ht c hc d hd).symm.trans hw0)).resolve_right hcd'
  have ha0 := ht a ha b hb
  rw [ht0, zero_mul] at ha0
  apply hφ
  rw [map_sub]
  apply K.subtype_injective
  simpa [w] using ha0

end Coordinates
end Erdos89

/- # Linear dimension obstruction for finite planar distance sets -/

open EuclideanGeometry Finset Module
namespace Erdos89

/-- Three suitably chosen pins determine any zero-total-mass linear combination of
squared-distance profiles. Over the rationals, each pin needs only the dimension
of the rational span of the distance alphabet. -/
theorem squared_linear_bound (P : Finset ℝ²) (f : ℝ →ₗ[ℚ] ℚ)
    (hf : ∀ d ∈ distanceSet P, f (d ^ 2) = 1) :
    #P ≤ 1 + 3 * distinctDistances P := by
  classical
  let S := (distanceSet P).image fun d => d ^ 2
  let U := Submodule.span ℚ (S : Set ℝ)
  let : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  have hU : finrank ℚ U ≤ distinctDistances P :=
    (finrank_span_finset_le_card (R := ℚ) S).trans card_image_le
  let e : ↥P → ℝ × ℝ² := fun p => (1, p.val)
  obtain ⟨κ, a, ha, hsp, hind⟩ := exists_linearIndependent' ℝ e
  let : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ ≤ 3 := by
    simpa [finrank_prod] using hind.fintype_card_le_finrank
  have hd : ∀ q r : ↥P, q ≠ r → dist q.val r.val ∈ distanceSet P := by
    intro q r hqr
    exact mem_image.mpr ⟨(q.val, r.val), mem_offDiag.mpr ⟨q.prop, r.prop,
      fun he => hqr (Subtype.ext he)⟩, rfl⟩
  have hmem : ∀ q r : ↥P, dist q.val r.val ^ 2 ∈ U := by
    intro q r
    by_cases hqr : q = r
    · simp [hqr]
    exact Submodule.subset_span (mem_image.mpr ⟨_, hd q r hqr, rfl⟩)
  let W : ↥P → ℚ × (κ → U) := fun q =>
    (1, fun j => ⟨_, hmem q (a j)⟩)
  have hi : LinearIndependent ℚ W := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have htotal : ∑ q, c q = 0 := by
      simpa [W] using congrArg (LinearMap.fst ℚ ℚ (κ → U)) hc
    have hc' : ∑ q, (c q : ℝ) = 0 := by exact_mod_cast htotal
    have hpins : ∀ j, ∑ q, (c q : ℝ) * dist q.val (a j).val ^ 2 = 0 := by
      intro j
      have he := congrArg (LinearMap.snd ℚ ℚ (κ → U)) hc
      rw [map_sum, map_zero] at he
      have hj := congrFun he j
      rw [Finset.sum_apply, Pi.zero_apply] at hj
      have ht := congrArg U.subtype hj
      rw [map_sum, map_zero] at ht
      simpa [W, Rat.smul_def] using ht
    let L : (ℝ × ℝ²) →ₗ[ℝ] ℝ := ∑ q : ↥P, (c q : ℝ) •
      (‖q.val‖ ^ 2 • LinearMap.fst ℝ ℝ ℝ² -
        (2 : ℝ) • (innerₗ ℝ² q.val).comp (LinearMap.snd ℝ ℝ ℝ²))
    have he : ∀ p : ↥P, L (e p) = ∑ q, (c q : ℝ) * dist q.val p.val ^ 2 := by
      intro p
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, e,
        smul_eq_mul, mul_one, innerₗ_apply_apply, dist_eq_norm, norm_sub_sq_real]
      simp only [mul_add, sum_add_distrib, ← sum_mul, hc', zero_mul, add_zero]
    have hker : Submodule.span ℝ (Set.range e) ≤ LinearMap.ker L := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr ((he (a j)).trans (hpins j))
    intro p
    have he0 : L (e p) = 0 := LinearMap.mem_ker.mp
      (hker (Submodule.subset_span (Set.mem_range_self p)))
    rw [he p] at he0
    have hg : ∑ q, c q • dist q.val p.val ^ 2 = (0 : ℝ) := by
      simpa [Rat.smul_def] using he0
    apply_fun f at hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hg
    have hval : ∀ q : ↥P, c q * f (dist q.val p.val ^ 2) =
        c q - (if p = q then c q else 0) := by
      intro q
      by_cases hpq : p = q
      · simp [hpq]
      · rw [hf _ (hd q p (Ne.symm hpq)), if_neg hpq, sub_zero, mul_one]
    simp only [hval, sum_sub_distrib, htotal, sum_ite_eq, mem_univ, if_true, zero_sub,
      neg_eq_zero] at hg
    exact hg
  have hdim := hi.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_prod, Module.finrank_self, finrank_pi_fintype,
    sum_const, card_univ, smul_eq_mul] at hdim
  exact hdim.trans (Nat.add_le_add_left (Nat.mul_le_mul hk hU) _)

/-- Once `#P > 1 + 3 * D`, every squared length is a rational linear combination of
differences of squared lengths. Thus zero is in their rational affine span. -/
theorem squared_mem_span_of_sub {P : Finset ℝ²} (hP : 1 + 3 * distinctDistances P < #P)
    (t : ℝ) : t ^ 2 ∈ Submodule.span ℚ ((fun r : ℝ => r ^ 2 - t ^ 2) '' (distanceSet P : Set ℝ)) := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  refine hP.not_ge (squared_linear_bound P ((f (t ^ 2))⁻¹ • f) ?_)
  intro d hd
  have h : f (d ^ 2 - t ^ 2) = 0 :=
    LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨d,hd,rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  rw [LinearMap.smul_apply, h, smul_eq_mul, inv_mul_cancel₀ hf]

end Erdos89

/- ## The configurations that a sharp estimate still has to address -/

namespace Erdos89

variable {X : Type*} [MetricSpace X]
lemma FirstViolation.deletion [DecidableEq X] {P : Finset X} {C : ℝ} (v : FirstViolation C P) (hC : 0 < C)
    {Q : Finset X} (hs : Q ⊂ P) (hQ : 2 ≤ #Q) :
    #P * #(distanceSet P \ distanceSet Q) < distinctDistances P * #(P \ Q) := by
  classical
  have hsub : Q ⊆ P := hs.1
  have hdsub : distanceSet Q ⊆ distanceSet P := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hx
    exact mem_image.mpr ⟨x, mem_offDiag.mpr ⟨hsub ha,hsub hb,hne⟩, rfl⟩
  have h : #Q * distinctDistances P < #P * distinctDistances Q := by
    exact_mod_cast v.denser hC hQ (card_lt_card hs)
  have hab := congrArg (fun n => #P * n) (card_sdiff_add_card_eq_card hdsub)
  have hcd := congrArg (fun n => n * distinctDistances P) (card_sdiff_add_card_eq_card hsub)
  change #P * (#(distanceSet P \ distanceSet Q) + distinctDistances Q) =
    #P * distinctDistances P at hab
  change (#(P \ Q) + #Q) * distinctDistances P = #P * distinctDistances P at hcd
  rw [mul_add] at hab
  rw [add_mul] at hcd
  rw [Nat.mul_comm (distinctDistances P)]
  omega

/-- Complex coordinates of a point in the Euclidean plane. -/
noncomputable def position : ℝ² → ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- Properties necessary for a first failure with a sufficiently large constant. -/
structure Critical (P : Finset ℝ²) : Prop where
  size : 1 + 3 * distinctDistances P < #P
  dense : ∀ Q : Finset ℝ², 2 ≤ #Q → #Q < #P →
    #Q * distinctDistances P < #P * distinctDistances Q
  deletion : ∀ Q : Finset ℝ², Q ⊂ P → 2 ≤ #Q →
    #P * #(distanceSet P \ distanceSet Q) < distinctDistances P * #(P \ Q)
  origin : ∀ t : ℝ, t ^ 2 ∈ Submodule.span ℚ
    ((fun r : ℝ => r ^ 2 - t ^ 2) '' (distanceSet P : Set ℝ))
  fusion : ∀ f : ℝ → ℝ, (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, q ≠ p → r ≠ p → q ≠ r →
      f (dist p q) = f (dist p r) → f (dist q r) = f (dist p q)) →
    ∃ a, ∀ d ∈ distanceSet P, f d = a
  rigidity : ∀ w : ℝ² → ℂ,
    (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → c ≠ d → dist a b = dist c d →
      (w a - w b) / (position a - position b) = (w c - w d) / (position c - position d)) →
    ∃ t : ℂ, ∀ a ∈ P, ∀ b ∈ P, w a - w b = t * (position a - position b)
  ratios : ∀ K : Subfield ℂ,
    (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → c ≠ d → dist a b = dist c d →
      (position a - position b) / (position c - position d) ∈ K) →
    ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      (position a - position b) / (position c - position d) ∈ K

theorem FirstViolation.critical {P : Finset ℝ²} {C : ℝ} (v : FirstViolation C P)
    (hC : 0 < C) (hC' : 4 ≤ C * Real.sqrt (Real.log 2)) : Critical P := by
  have hD := distance_count_pos v.card
  have h4 : 4 * distinctDistances P < #P := by
    have hl : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (#P : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast v.card))
    have hh : (4 : ℝ) * distinctDistances P < #P := calc
      _ ≤ (C * Real.sqrt (Real.log (#P : ℝ))) * distinctDistances P := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hC'.trans (mul_le_mul_of_nonneg_left hl hC.le)
      _ = C * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) := by ring
      _ < _ := v.violates
    exact_mod_cast hh
  have hsize : 1 + 3 * distinctDistances P < #P := by omega
  have hpos : Set.InjOn position P := Complex.orthonormalBasisOneI.repr.symm.injective.injOn
  refine ⟨hsize, ?_, fun _ hs hQ => v.deletion hC hs hQ, squared_mem_span_of_sub hsize,
    v.fusion hC, fun w => v.same_slope hC position w hpos, v.all_ratios hC position hpos⟩
  intro Q hQ hs
  exact_mod_cast v.denser hC hQ hs

theorem critical_iff :
    ((fun (n : ℕ) => n/(n : ℝ).log.sqrt) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ))) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℝ², Critical P →
      (#P : ℝ) ≤ C * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) := by
  rw [← finiteBound_iff]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,fun P hp => h P ?_⟩
    have := hp.size
    omega
  · rintro ⟨C,hC,h⟩
    by_contra hn
    let t := Real.sqrt (Real.log 2)
    have ht : 0 < t := by unfold t; positivity
    let M := max C (4 / t)
    have hCM : C ≤ M := le_max_left _ _
    have hM := hC.trans_le hCM
    obtain ⟨P,v⟩ := (not_finiteBound_iff ℝ²).mp hn M hM
    have hp := v.critical hM ((div_le_iff₀ ht).mp (le_max_right _ _))
    apply v.violates.not_ge
    refine (h P hp).trans ?_
    gcongr

end Erdos89
