import Submission.Stages
import Submission.Barrier

/-!
# Selecting a tower

At stage `t` one forbidden length serves all tile lengths `1 ≤ k ≤ t`.
The scale is chosen only after the host constants and all these finitely
many budget requirements are known.
-/

namespace EP713
open Filter SimpleGraph Finset
open scoped Classical

private def commonLength (t : ℕ) := 4 * (20*t) * t.factorial

private lemma commonLength_eq {k t : ℕ} (hk : 0 < k) (hkt : k ≤ t) :
    ∃ m : ℕ, 20*t ≤ m ∧ commonLength t = 4*k*m := by
  obtain ⟨n, hn⟩ := Nat.dvd_factorial hk hkt
  have hn' : 0 < n := by
    have h := Nat.factorial_pos t
    rw [hn] at h
    exact Nat.pos_of_mul_pos_left h
  refine ⟨20*t*n, Nat.le_mul_of_pos_right _ hn', ?_⟩
  rw [commonLength, hn]
  ring

/-- Beyond a single threshold, a host avoiding the common length admits
short guard lists for all the required tile lengths. -/
private lemma eventual_guards (guards : GuardsExist) (budgets : BudgetsExist)
    (t : ℕ) (ht : 0 < t) :
    ∀ᶠ l : ℕ in atTop, ∀ k ∈ Ioc 0 t, let q := scales t l
      ∀ G : SimpleGraph (Fin (q^2)), ¬ Contains G (commonLength t) →
        ∃ p : Guard (Fin (q^2)), Guarded G k p ∧
          ∀ L M u, (p L M u).card ≤ (2^l)^2 := by
  rw [eventually_all_finset]
  intro k hk
  obtain ⟨hk, hkt⟩ := mem_Ioc.mp hk
  obtain ⟨m, hm, heq⟩ := commonLength_eq hk hkt
  filter_upwards [eventually_gt_atTop 0, budgets t k m ht hk hm] with l hl hb
  obtain ⟨d, e, hd, he, hb, hb', hc⟩ := hb
  intro q G hG
  rw [heq] at hG
  obtain ⟨p, hp, hs⟩ := guards q k m d e (2^l) hk (by omega)
    (one_lt_pow₀ (by decide) hl.ne') hd he hb hb' G hG
  exact ⟨p, hp, fun L M u => (hs L M u).trans hc⟩

/-- The common cost allowance `(2^l)^2` is at most any fixed positive
power of the scale once `t` is large enough, independently of `l`. -/
private lemma allowance_le (t l : ℕ) (a : ℝ) (ha : 0 < a) (ht : 1 ≤ (t:ℝ)*a) :
    ((2:ℝ)^l)^2 ≤ (scales t l : ℝ)^a := by
  have hq : (((2:ℝ)^l)^2)^t ≤ (scales t l : ℝ) := by
    simp only [scales, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pow_mul' (2:ℝ) (2*t) l, pow_mul ((2:ℝ)^l) 2 t]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hq ha.le)
  rw [← Real.rpow_natCast_mul (by positivity)]
  exact Real.self_le_rpow_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) ht

/-- All three estimates at one level use the same allowance. -/
private structure TowerLevel (t : ℕ) where
  q : ℕ
  hq : t+1 ≤ q
  G : SimpleGraph (Fin (q^2))
  pred : ℕ → Guard (Fin (q^2))
  blocked : ∀ k ∈ Ioc 0 t, Guarded G k (pred k)
  allowance : ℝ
  small : ∀ a : ℝ, 0 < a → 1 ≤ (t:ℝ)*a → allowance ≤ (q:ℝ)^a
  sparse : ∀ k L M u, ((pred k L M u).card : ℝ) ≤ allowance
  degree : ∀ v, (G.degree v : ℝ) ≤ allowance * q
  mass : (q:ℝ)^4 ≤ allowance * (crowd G).card

private lemma selectLevel (h : PowerLaw) (guards : GuardsExist) (budgets : BudgetsExist)
    (t : ℕ) (ht : 0 < t) : Nonempty (TowerLevel t) := by
  have hj : 0 < commonLength t := by
    have := Nat.factorial_pos t
    unfold commonLength
    positivity
  have he : commonLength t % 2 = 0 := by
    unfold commonLength
    rw [mul_assoc]
    omega
  obtain ⟨ε, D, hε, hhost⟩ := hosts h (commonLength t) hj he (plane_barrier _ hj he)
  have hr : Tendsto (fun l : ℕ => 2*t*l) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_left l (by positivity)) tendsto_id
  have hA : Tendsto (fun l : ℕ => ((2:ℝ)^l)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨l, hl, hD, hinv, hg, G, hG, hmass, hdeg⟩ :=
    ((hr.eventually_ge_atTop t).and ((hA.eventually_ge_atTop D).and
      ((hA.eventually_ge_atTop ε⁻¹).and ((eventual_guards guards budgets t ht).and
        (hr.eventually hhost))))).exists
  let q := scales t l
  have hq : t+1 ≤ q :=
    (Nat.succ_le_of_lt (hl.trans_lt Nat.lt_two_pow_self)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hp (k : ℕ) : ∃ p : Guard (Fin (q^2)), (k ∈ Ioc 0 t → Guarded G k p) ∧
      ∀ L M u, (p L M u).card ≤ (2^l)^2 := by
    by_cases hk : k ∈ Ioc 0 t
    · obtain ⟨p, hp, hs⟩ := hg k hk G hG
      exact ⟨p, fun _ => hp, hs⟩
    · exact ⟨fun _ _ _ => ∅, fun h' => (hk h').elim, fun _ _ _ => Nat.zero_le _⟩
  choose p hb hs using hp
  refine ⟨⟨q, hq, G, p, hb, ((2:ℝ)^l)^2, allowance_le t l, ?_, ?_, ?_⟩⟩
  · intro k L M u
    exact_mod_cast hs k L M u
  · intro v
    have hd : (G.degree v : ℝ) ≤ D * (q:ℝ) := by exact_mod_cast hdeg v
    exact hd.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
  · calc
      (q:ℝ)^4 ≤ ((2:ℝ)^l)^2 * ε * (q:ℝ)^4 :=
        le_mul_of_one_le_left (by positivity) ((inv_le_iff_one_le_mul₀ hε).mp hinv)
      _ = ((2:ℝ)^l)^2 * (ε * (q:ℝ)^4) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass.le (sq_nonneg _)

/-- Choose the level with `t = i+1`. Each fixed positive tile length is
then covered eventually, and the common allowance costs `q^o(1)`. -/
theorem selectTower (h : PowerLaw) (guards : GuardsExist) (budgets : BudgetsExist) :
    Nonempty Tower := by
  let s (i : ℕ) : TowerLevel (i+1) :=
    Classical.choice (selectLevel h guards budgets (i+1) (Nat.succ_pos _))
  have hq (i : ℕ) : 0 < ((s i).q : ℝ) :=
    Nat.cast_pos.mpr ((Nat.succ_pos _).trans_le (s i).hq)
  have hsmall (a : ℝ) (ha : 0 < a) :
      ∀ᶠ i : ℕ in atTop, (s i).allowance ≤ ((s i).q : ℝ)^a := by
    have ht : Tendsto (fun i : ℕ => ((i+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually_ge_atTop a⁻¹] with i hi
    exact (s i).small a ha ((inv_le_iff_one_le_mul₀ ha).mp hi)
  refine ⟨{
    q := fun i => (s i).q
    hq := fun i => (show 2 ≤ i+1+1 by omega).trans (s i).hq
    large := tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i => (s i).hq) (tendsto_add_atTop_nat 2))
    G := fun i => (s i).G
    pred := fun i => (s i).pred
    blocked := ?_
    sparse := ?_
    degree := ?_
    mass := ?_
  }⟩
  · intro k hk
    filter_upwards [eventually_ge_atTop k] with i hi
    exact (s i).blocked k (mem_Ioc.mpr ⟨hk, hi.trans (Nat.le_succ _)⟩)
  · intro k a ha
    filter_upwards [hsmall a ha] with i hi
    exact fun L M u => ((s i).sparse k L M u).trans hi
  · intro a ha
    filter_upwards [hsmall (a-1) (sub_pos.mpr ha)] with i hi
    rw [Real.rpow_sub_one (hq i).ne', le_div_iff₀ (hq i)] at hi
    exact fun v => ((s i).degree v).trans hi
  · intro a ha
    filter_upwards [hsmall (4-a) (sub_pos.mpr ha)] with i hi
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (hq i) (4-a))).mp
    rw [← Real.rpow_add (hq i), sub_add_cancel, Real.rpow_ofNat]
    exact (s i).mass.trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _))

end EP713
