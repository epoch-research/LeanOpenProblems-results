import Submission.PtBase
import Submission.AvWeigh

/-! # The local second moment with a probe at a fresh residue -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {p k l z t h : ℕ} {W : ℕ → ℕ} {x : Chart k}

private lemma probe_class (hp : p.Prime) (h : ℕ) :
    ∃ u ∈ range p, p ∣ u + h ∧
      ∀ n ∈ (range p).erase u, probe p h n = 1 / ((p:ℝ)-1) := by
  let u := ((p-1)*h) % p
  have hu : u < p := Nat.mod_lt _ hp.pos
  have he : u + h ≡ 0 [MOD p] := by
    refine ((Nat.mod_modEq ((p-1)*h) p).add_right h).trans ?_
    rw [← Nat.succ_mul, show (p - 1).succ = p by have := hp.pos; omega]
    exact (dvd_mul_right p h).modEq_zero_nat
  refine ⟨u, mem_range.mpr hu, Nat.modEq_zero_iff_dvd.mp he, fun n hn => if_neg ?_⟩
  obtain ⟨hne, hn⟩ := mem_erase.mp hn
  intro hd
  have e : n ≡ u [MOD p] := Nat.ModEq.rfl.add_right_cancel (hd.modEq_zero_nat.trans he.symm)
  exact hne (e.eq_of_lt_of_lt (mem_range.mp hn) hu)

/-- For two empty labels only the mean square of the probe adds to the main term. -/
private lemma empty_pair (hp : p.Prime) (x : Chart k) (z t h : ℕ) (r s : Levels k l) :
    (∑ d, ∑ e, cellAvg x z t h r s p none none d e) = 1 + 1 / ((p:ℝ)-1) := by
  obtain ⟨u, hu, hd, hoff⟩ := probe_class hp h
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hq : 0 < (p:ℝ)-1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have hs (f : ℝ → ℝ) : (∑ n ∈ range p, f (probe p h n)) =
      f (-1) + ((p:ℝ)-1) * f (1 / ((p:ℝ)-1)) := by
    rw [← add_sum_erase _ _ hu, show probe p h u = -1 from if_pos hd]
    refine congrArg (f (-1) + ·) ?_
    calc
      _ = ∑ _n ∈ (range p).erase u, f (1 / ((p:ℝ)-1)) :=
        sum_congr rfl fun n hn => congrArg f (hoff n hn)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_erase_of_mem hu, card_range,
        Nat.cast_sub hp.pos, Nat.cast_one]
  have h0 : (∑ n ∈ range p, probe p h n) = 0 := by
    rw [hs (fun a => a), mul_div_cancel₀ _ hq.ne', neg_add_cancel]
  have h2 : (∑ n ∈ range p, probe p h n * probe p h n) = (p:ℝ) / ((p:ℝ)-1) := by
    rw [hs (fun a => a*a)]
    field_simp
    ring
  have hn (v : Levels k l) (n : ℕ) : place x z v p none n t = 1 := by simp [place, atMark]
  simp only [Fintype.sum_bool, cellAvg, cell, hn, Bool.false_eq_true, ↓reduceIte, one_mul,
    mul_one, h0, h2, abs_zero, zero_div, add_zero, zero_add, sum_const, card_range, nsmul_eq_mul]
  rw [abs_of_pos (by positivity), abs_of_pos hp']
  field_simp
  ring

private lemma bare_avg (hp : p.Prime) (hx : Marks p k W (x p)) (z t h : ℕ)
    (r s : Levels k l) (a b : Label k) :
    cellAvg x z t h r s p a b false false ≤ rho x z r s p a b := by
  by_cases hab : a = none ∧ b = none
  · rw [hab.1, hab.2, (rho_bounds hp hx z r s).2.1]
    simp [cellAvg, cell, place, atMark, hp.ne_zero]
  obtain ⟨h₀, h₁⟩ := (place_local hp hx z t r s a b hab).mean
  simp only [cellAvg, cell, Bool.false_eq_true, ↓reduceIte, mul_one, abs_of_nonneg h₀]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos), mul_comm (rho ..)]
  exact h₁

/-- Division by a unit permutes the residues. A used label therefore has mass at
most two, and at the exceptional residue of a fresh probe its value is small. -/
private lemma fresh_place (hp : p.Prime) (hx : Marks p k W (x p))
    (hf : ∀ i : Fin k, ¬ h ≡ W i.val * t [MOD p]) (z : ℕ) (r : Levels k l) (i : Fin k) :
    (∑ n ∈ range p, |place x z r p (some i) n t|) ≤ 2 ∧
      ∀ u, p ∣ u + h → |place x z r p (some i) u t| ≤ 4*k/(p:ℝ) := by
  by_cases ht : p ∣ t
  · constructor
    · simp [place, ht]
    · intro u _
      simp only [place, if_pos ht, reduceCtorEq, ↓reduceIte, abs_zero]
      positivity
  have hb (n) : |place x z r p (some i) n t| ≤ |x p i (ratio p t n)| := by
    rw [place, if_neg ht, atMark, inc]
    split <;> simp
  constructor
  · let : NeZero p := ⟨hp.ne_zero⟩
    have hinj : Set.InjOn (ratio p t) (range p) := by
      intro u hu v hv e
      have heu := ratio_spec hp ht u
      rw [e] at heu
      exact (heu.symm.trans (ratio_spec hp ht v)).eq_of_lt_of_lt
        (mem_range.mp hu) (mem_range.mp hv)
    calc
      _ ≤ ∑ n ∈ range p, |x p i (ratio p t n)| := sum_le_sum fun n _ => hb n
      _ = ∑ n ∈ (range p).image (ratio p t), |x p i n| := by rw [sum_image hinj]
      _ ≤ ∑ n ∈ range p, |x p i n| := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
        intro n hn
        obtain ⟨m, _, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (ZMod.val_lt _)
      _ ≤ 2 := hx.mass i
  · intro u hu
    refine (hb u).trans (hx.gentle i _ ?_)
    intro hd
    have he := Nat.dvd_mul_left_of_dvd hd t
    rw [Nat.mul_add, Nat.mul_comm t (W i.val)] at he
    have hu' : p ∣ u + W i.val * t :=
      (((ratio_spec hp ht u).add_right _).dvd_iff (dvd_refl p)).mp he
    exact hf i (Nat.ModEq.rfl.add_left_cancel (hu.modEq_zero_nat.trans hu'.modEq_zero_nat.symm))

/-- With at least one probe, separate the exceptional term. Away from it the
probe, even when squared, costs at most `2/p` times the absolute mass. -/
private lemma weighted_probe (hp : p.Prime) (m : ℕ → ℝ)
    (hm : (∑ n ∈ range p, |m n|) ≤ 2) (hf : ∀ u, p ∣ u + h → |m u| ≤ 4*k/(p:ℝ))
    (d e : Bool) (hde : d = true ∨ e = true) :
    |∑ n ∈ range p, m n * ((if d then probe p h n else 1) * (if e then probe p h n else 1))| / p
      ≤ 4*((k:ℝ)+1) / (p:ℝ)^2 := by
  obtain ⟨u, hu, hd, hoff⟩ := probe_class hp h
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 0 < (p:ℝ)-1 := by linarith
  let q := 1 / ((p:ℝ)-1)
  have hq0 : 0 ≤ q := (one_div_pos.mpr hq).le
  have hq1 : q ≤ 1 := (div_le_iff₀ hq).mpr (by linarith)
  have hq2 : q ≤ 2 / (p:ℝ) := (div_le_div_iff₀ hq hp').mpr (by linarith)
  let f (n : ℕ) := m n * ((if d then probe p h n else 1) * (if e then probe p h n else 1))
  have hex : |f u| = |m u| := by cases d <;> cases e <;> simp [f, probe, hd]
  have hb (n) (hn : n ∈ (range p).erase u) : |f n| ≤ |m n| * q := by
    unfold f
    rw [abs_mul, hoff n hn]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    change |(if d then q else 1) * (if e then q else 1)| ≤ q
    cases d <;> cases e <;> simp [abs_mul, abs_of_nonneg hq0] at hde ⊢
    exact mul_le_of_le_one_right hq0 hq1
  have herase : (∑ n ∈ (range p).erase u, |m n|) ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hm
  change |∑ n ∈ range p, f n| / p ≤ _
  calc
    _ ≤ (∑ n ∈ range p, |f n|) / p := div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hp'.le
    _ ≤ (4*k/(p:ℝ) + 2*(2/(p:ℝ))) / p := by
      rw [← add_sum_erase _ _ hu, hex]
      refine div_le_div_of_nonneg_right (add_le_add (hf u hd) ?_) hp'.le
      refine (sum_le_sum hb).trans ?_
      rw [← sum_mul]
      exact mul_le_mul herase hq2 hq0 (by norm_num)
    _ = _ := by ring

private lemma mixed_avg (hp : p.Prime) (hx : Marks p k W (x p))
    (hf : ∀ i : Fin k, ¬ h ≡ W i.val * t [MOD p]) (z : ℕ) (r s : Levels k l)
    (a b : Label k) (hab : ¬(a = none ∧ b = none)) (d e : Bool) (hde : d = true ∨ e = true) :
    cellAvg x z t h r s p a b d e ≤ 4*((k:ℝ)+1) / (p:ℝ)^2 := by
  let m (n : ℕ) := place x z r p a n t * place x z s p b n t
  obtain ⟨v, i, hv⟩ : ∃ (v : Levels k l) (i : Fin k),
      ∀ n, |m n| ≤ |place x z v p (some i) n t| := by
    unfold m
    cases a with
    | some i =>
      refine ⟨r, i, fun n => ?_⟩
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_place hx z t s b n)
    | none =>
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.mp (fun e => hab ⟨rfl, e⟩)
      exact ⟨s, i, fun n => by simp [place, atMark]⟩
  obtain ⟨hm, hg⟩ := fresh_place hp hx hf z v i
  exact weighted_probe hp m ((sum_le_sum fun n _ => hv n).trans hm)
    (fun u hu => (hv u).trans (hg u hu)) d e hde

private def localY (F : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ F then 1 + 1 / ((p:ℝ)-1) else 1

private lemma one_le_localY (hp : p.Prime) (F : Finset ℕ) : 1 ≤ localY F p := by
  have hq : 0 < (p:ℝ)-1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  unfold localY
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

private lemma cells_pair (hp : p.Prime) (hx : Marks p k W (x p)) (F : Finset ℕ)
    (hf : p ∈ F → ∀ i : Fin k, ¬ h ≡ W i.val * t [MOD p]) (z : ℕ) (r s : Levels k l)
    (a b : Label k) :
    cells x F z t h r s p a b ≤ localY F p * rho x z r s p a b +
      3 * (4*((k:ℝ)+1) / (p:ℝ)^2) := by
  have hmain := (bare_avg hp hx z t h r s a b).trans
    (le_mul_of_one_le_left ((rho_bounds hp hx z r s).1 a b) (one_le_localY hp F))
  by_cases hm : p ∈ F
  · rw [cells, if_pos hm]
    by_cases hab : a = none ∧ b = none
    · rw [hab.1, hab.2, empty_pair hp, (rho_bounds hp hx z r s).2.1, mul_one, localY, if_pos hm]
      exact le_add_of_nonneg_right (by positivity)
    · have hu := mixed_avg hp hx (hf hm) z r s a b hab
      simp only [Fintype.sum_bool]
      linarith only [hmain, hu true true (Or.inl rfl), hu true false (Or.inl rfl),
        hu false true (Or.inr rfl)]
  · rw [cells, if_neg hm]
    exact hmain.trans (le_add_of_nonneg_right (by positivity))

private lemma main_ge_one (z : ℕ) (r s : Levels k l) (p : ℕ) :
    1 ≤ 1 + active z r s p * (1 + 4*k/(p:ℝ)) / p := by
  have hi (v : Levels k l) (i : Fin k) : 0 ≤ inc z v i p := by unfold inc; split <;> norm_num
  have ha : 0 ≤ active z r s p := sum_nonneg fun i _ => mul_nonneg (hi r i) (hi s i)
  exact le_add_of_nonneg_right (by positivity)

private def cellCost (k : ℕ) : ℝ := 12 * ((k:ℝ)+1)^3

/-- The three mixed terms for each label pair give a summable relative error. -/
private lemma cells_prime (hp : p.Prime) (hx : Marks p k W (x p)) (F : Finset ℕ)
    (hf : p ∈ F → ∀ i : Fin k, ¬ h ≡ W i.val * t [MOD p]) (z : ℕ) (r s : Levels k l) :
    (∑ a, ∑ b, cells x F z t h r s p a b) ≤
      (1 + cellCost k / (p:ℝ)^2) * localY F p *
        (1 + active z r s p * (1 + 4*k/(p:ℝ)) / p) := by
  have hY := one_le_localY hp F
  calc
    _ ≤ ∑ a, ∑ b, (localY F p * rho x z r s p a b + 3 * (4*((k:ℝ)+1) / (p:ℝ)^2)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => cells_pair hp hx F hf z r s a b
    _ = localY F p * (∑ a, ∑ b, rho x z r s p a b) + cellCost k / (p:ℝ)^2 := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Label, Fintype.card_option,
        Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← mul_sum, cellCost]
      ring
    _ ≤ _ := by
      rw [mul_assoc (1 + cellCost k / (p:ℝ)^2), add_mul, one_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (rho_bounds hp hx z r s).2.2
        (zero_le_one.trans hY)) ?_
      exact le_mul_of_one_le_right (by unfold cellCost; positivity)
        (one_le_mul_of_one_le_of_one_le hY (main_ge_one z r s p))

/-- Uniformly absorb the product of mixed-probe errors, keeping the exact
fresh-prime factor and the unconditioned comparison from `SiteScale`. -/
theorem cells_est (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {l w z t h : ℕ} {W : ℕ → ℕ} {x : Chart k},
    SiteScale w z k l → (∀ p ∈ zone w z l, Marks p k W (x p)) →
    ∀ r s : Levels k l, let P := zone w z l; let F := fresh P k W t h
    (∏ p ∈ P, ∑ a, ∑ b, cells x F z t h r s p a b) ≤
      C * fullY F * ∏ i, common w z r s i := by
  let err (n : ℕ) := cellCost k / (n:ℝ)^2
  have herr (n) : 0 ≤ err n := by unfold err cellCost; positivity
  have hs : Summable err := by
    simpa only [err, ← mul_div_assoc, mul_one] using
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (cellCost k)
  let M := exp (∑' n, err n)
  have hM : 0 < M := exp_pos _
  refine ⟨2 * M, by positivity, ?_⟩
  intro l w z t h W x H hx r s P F
  have hp : Primes P := H.pset
  have he : (∏ p ∈ P, (1 + err p)) ≤ M :=
    (prod_one_add_le_exp_sum P herr).trans (exp_monotone (hs.sum_le_tsum P fun n _ => herr n))
  have hsub : F ⊆ P := filter_subset _ _
  have hY : (∏ p ∈ P, localY F p) = fullY F := by
    calc
      _ = ∏ p ∈ F, localY F p := (prod_subset hsub fun _ _ hn => if_neg hn).symm
      _ = _ := prod_congr rfl fun _ hm => if_pos hm
  have hy : 0 ≤ fullY F := by
    rw [← hY]
    exact prod_nonneg fun p hP => zero_le_one.trans (one_le_localY (hp p hP) F)
  let B (p : ℕ) := 1 + active z r s p * (1 + 4*k/(p:ℝ)) / p
  have hB : 0 ≤ ∏ p ∈ P, B p := prod_nonneg fun p _ => zero_le_one.trans (main_ge_one z r s p)
  calc
    _ ≤ ∏ p ∈ P, (1 + err p) * localY F p * B p := by
      refine prod_le_prod ?_ ?_
      · intro p _
        refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
        unfold cells cellAvg
        split
        · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
        · positivity
      · intro p hP
        exact cells_prime (hp p hP) (hx p hP) F (fun hf => (mem_filter.mp hf).2) z r s
    _ = (∏ p ∈ P, (1 + err p)) * fullY F * (∏ p ∈ P, B p) := by
      rw [prod_mul_distrib, prod_mul_distrib, hY]
    _ ≤ M * fullY F * (2 * ∏ i, common w z r s i) :=
      mul_le_mul (mul_le_mul_of_nonneg_right he hy) (H.good r s).1 hB (mul_nonneg hM.le hy)
    _ = _ := by ring

end Erdos5.Av
