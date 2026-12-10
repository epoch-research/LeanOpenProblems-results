import FormalConjecturesUtil

/-!
# A small reservoir meeting a polynomial-size family many times

Greedily insert a vertex that helps the largest number of unfinished sets.
We count deficits over the natural numbers, grouping steps into blocks to
avoid logarithms and all real-valued rounding estimates.
-/

namespace EG184

variable {V : Type*} [DecidableEq V]

private def coverDeficit (d : ℕ) (R s : Finset V) : ℕ := d - (s ∩ R).card

private def coverPotential (F : Finset (Finset V)) (d : ℕ) (R : Finset V) : ℕ :=
  ∑ s ∈ F, coverDeficit d R s

private def coverGain (d : ℕ) (R s : Finset V) (v : V) : ℕ :=
  if (s ∩ R).card < d ∧ v ∈ s \ R then 1 else 0

private theorem coverGain_le (d : ℕ) (R s : Finset V) (v : V) :
    coverDeficit d (insert v R) s + coverGain d R s v ≤ coverDeficit d R s := by
  by_cases hv : v ∈ s \ R
  · obtain ⟨hs, hR⟩ := Finset.mem_sdiff.mp hv
    have hnot : v ∉ s ∩ R := by simp [hR]
    simp only [coverDeficit, Finset.inter_insert_of_mem hs, Finset.card_insert_of_notMem hnot,
      coverGain, hv, and_true]
    split <;> omega
  · have hstable : s ∩ insert v R = s ∩ R := by
      by_cases hs : v ∈ s
      · have hR : v ∈ R := by
          by_contra hn
          exact hv (Finset.mem_sdiff.mpr ⟨hs, hn⟩)
        rw [Finset.insert_eq_of_mem hR]
      · exact Finset.inter_insert_of_notMem hs
    simp [coverDeficit, coverGain, hv, hstable]

variable [Fintype V]

/-- Row-count the total gains, then take a column of maximum sum. -/
private theorem cover_step (F : Finset (Finset V)) (d q : ℕ)
    (hn : 0 < Fintype.card V) (R : Finset V)
    (fresh : ∀ s ∈ F, (s ∩ R).card < d → Fintype.card V ≤ q * (s \ R).card) :
    ∃ T : Finset V, T.card ≤ R.card + 1 ∧
      coverPotential F d T ≤ coverPotential F d R ∧
      (q * d + 1) * coverPotential F d T ≤ q * d * coverPotential F d R := by
  let n := Fintype.card V
  let score (x : V) := ∑ s ∈ F, coverGain d R s x
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ score
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))
  have hrow (s : Finset V) (hs : s ∈ F) :
      n * coverDeficit d R s ≤ (q * d) * ∑ x, coverGain d R s x := by
    by_cases h : (s ∩ R).card < d
    · have heq : ∑ x, coverGain d R s x = (s \ R).card := by
        simp only [coverGain, h, true_and]
        exact (Finset.card_eq_sum_ite (Finset.subset_univ _)).symm
      rw [heq]
      calc
        _ ≤ n * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ (q * (s \ R).card) * d := Nat.mul_le_mul_right _ (fresh s hs h)
        _ = _ := by ring
    · simp [coverDeficit, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
  have hscore : coverPotential F d R ≤ q * d * score v := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    calc
      n * coverPotential F d R = ∑ s ∈ F, n * coverDeficit d R s := by
        rw [coverPotential, Finset.mul_sum]
      _ ≤ ∑ s ∈ F, (q * d) * ∑ x, coverGain d R s x := Finset.sum_le_sum hrow
      _ = (q * d) * ∑ x, score x := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (q * d) * ∑ _x : V, score v := Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
      _ = n * (q * d * score v) := by simp [n]; ring
  have hreduce : coverPotential F d (insert v R) + score v ≤ coverPotential F d R := by
    dsimp only [coverPotential, score]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => coverGain_le d R s v
  have hmono : coverPotential F d (insert v R) ≤ coverPotential F d R := by omega
  refine ⟨insert v R, Finset.card_insert_le _ _, hmono, ?_⟩
  calc
    _ = q * d * coverPotential F d (insert v R) + coverPotential F d (insert v R) := by ring
    _ ≤ q * d * coverPotential F d (insert v R) + q * d * score v :=
      Nat.add_le_add_left (hmono.trans hscore) _
    _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hreduce

/-- After `k` steps the terminal potential times `C + k` is at most `C`
    times the initial potential. -/
private theorem cover_steps {X : Type*} (cost P : X → ℕ) (C : ℕ)
    (step : ∀ r, ∃ t, cost t ≤ cost r + 1 ∧ P t ≤ P r ∧ (C + 1) * P t ≤ C * P r)
    (r : X) (k : ℕ) : ∃ t, cost t ≤ cost r + k ∧ (C + k) * P t ≤ C * P r := by
  induction k with
  | zero => exact ⟨r, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, hp⟩ := ih
    obtain ⟨u, hu, hle, hdec⟩ := step t
    refine ⟨u, by omega, ?_⟩
    calc
      _ = (C + 1) * P u + k * P u := by ring
      _ ≤ C * P t + k * P t := Nat.add_le_add hdec (Nat.mul_le_mul_left _ hle)
      _ = (C + k) * P t := by ring
      _ ≤ _ := hp

/-- Each block of `C * b` steps saves a factor of `b + 1`. -/
private theorem cover_blocks {X : Type*} (cost P : X → ℕ) (C : ℕ) (hC : 0 < C)
    (step : ∀ r, ∃ t, cost t ≤ cost r + 1 ∧ P t ≤ P r ∧ (C + 1) * P t ≤ C * P r)
    (r : X) (b m : ℕ) : ∃ t, cost t ≤ cost r + m * (C * b) ∧ (b + 1)^m * P t ≤ P r := by
  induction m with
  | zero => exact ⟨r, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨t, ht, hp⟩ := ih
    obtain ⟨u, hu, hdec⟩ := cover_steps cost P C step t (C * b)
    have hblock : (b + 1) * P u ≤ P t := by
      apply Nat.le_of_mul_le_mul_left (c := C) _ hC
      calc
        C * ((b + 1) * P u) = (C + C * b) * P u := by ring
        _ ≤ _ := hdec
    refine ⟨u, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · calc
        _ = (b + 1)^m * ((b + 1) * P u) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ _ := (Nat.mul_le_mul_left _ hblock).trans hp

/-- Greedy multicover for an arbitrary finite set system. If every unfinished
set has at least a `1/q` fraction of fresh choices, we can meet every set `d`
times within `m` blocks of `q * d * b` vertices. -/
theorem exists_multicover_of_fresh (F : Finset (Finset V)) (d q b m : ℕ)
    (hn : 0 < Fintype.card V) (hqd : 0 < q * d)
    (hfresh : ∀ (R s : Finset V), s ∈ F → (s ∩ R).card < d → Fintype.card V ≤ q * (s \ R).card)
    (hcount : F.card * d < (b + 1)^m) :
    ∃ R : Finset V, R.card ≤ m * (q * d * b) ∧ ∀ s ∈ F, d ≤ (s ∩ R).card := by
  let P := coverPotential F d
  have hstart : P ∅ = F.card * d := by simp [P, coverPotential, coverDeficit]
  obtain ⟨R, hR, hpot⟩ := cover_blocks Finset.card P (q * d) hqd
    (fun r => cover_step F d q hn r (hfresh r)) ∅ b m
  have hz : P R = 0 := by
    by_contra! h
    have hle : (b + 1)^m ≤ (b + 1)^m * P R := by
      simpa using Nat.mul_le_mul_left ((b + 1)^m) (show 1 ≤ P R by omega)
    omega
  refine ⟨R, by simpa using hR, fun s hs => ?_⟩
  have hdef : coverDeficit d R s ≤ P R := Finset.single_le_sum (fun i _ => Nat.zero_le _) hs
  rw [hz, coverDeficit] at hdef
  omega

/-- A reservoir of at most `n/a` vertices meets every set in a family of at
most `n^4` sets in at least `a^12` vertices, provided each set has size at
least `n / (10*a^2)` and `a^16 ≤ n ≤ a^17`. All divisions are in `ℕ`. -/
theorem exists_coreCover (F : Finset (Finset V)) (a : ℕ)
    (ha : 10^8 ≤ a) (hnlo : a^16 ≤ Fintype.card V) (hnhi : Fintype.card V ≤ a^17)
    (hF : F.card ≤ (Fintype.card V)^4)
    (hsize : ∀ s ∈ F, Fintype.card V / (10 * a^2) ≤ s.card) :
    ∃ R : Finset V, R.card ≤ Fintype.card V / a ∧ ∀ s ∈ F, a^12 ≤ (s ∩ R).card := by
  let n := Fintype.card V
  let b := a / 3200
  have ha0 : 0 < a := by omega
  have hn0 : 0 < n := (Nat.pow_pos ha0).trans_le hnlo
  have hden : 0 < 10 * a^2 := by positivity
  have h20 : 20 ≤ a^2 := (show 20 ≤ a by omega).trans (Nat.le_self_pow (by decide) a)
  have hlarge : 2 * a^12 ≤ n / (10 * a^2) := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    calc
      _ = 20 * a^14 := by ring
      _ ≤ a^2 * a^14 := Nat.mul_le_mul_right _ h20
      _ = a^16 := by ring
      _ ≤ n := hnlo
  have hfresh (R s : Finset V) (hs : s ∈ F) (h : (s ∩ R).card < a^12) :
      Fintype.card V ≤ (20 * a^2) * (s \ R).card := by
    have hs' := hlarge.trans (hsize s hs)
    have heq := Finset.card_sdiff_add_card_inter s R
    have hle : s.card + 1 ≤ 2 * (s \ R).card := by omega
    have hlt : n < (s.card + 1) * (10 * a^2) :=
      (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_of_le (hsize s hs))
    calc
      n ≤ (s.card + 1) * (10 * a^2) := hlt.le
      _ ≤ (2 * (s \ R).card) * (10 * a^2) := Nat.mul_le_mul_right _ hle
      _ = _ := by ring
  -- Each of 160 blocks saves more than a square-root factor in `a`.
  have hsquare : a < (b + 1)^2 := by
    have hp : a < (b + 1) * 3200 := by dsimp only [b]; omega
    have hq : 3200 ≤ b + 1 := by dsimp only [b]; omega
    calc
      a < (b + 1) * 3200 := hp
      _ ≤ (b + 1) * (b + 1) := Nat.mul_le_mul_left _ hq
      _ = _ := (pow_two _).symm
  have hcount : F.card * a^12 < (b + 1)^160 := by
    calc
      _ ≤ (a^17)^4 * a^12 := Nat.mul_le_mul_right _ (hF.trans (Nat.pow_le_pow_left hnhi 4))
      _ = a^80 := by ring
      _ < ((b + 1)^2)^80 := Nat.pow_lt_pow_left hsquare (by decide)
      _ = (b + 1)^160 := (pow_mul _ 2 80).symm
  obtain ⟨R, hR, hmeet⟩ := exists_multicover_of_fresh F (a^12) (20 * a^2) b 160 hn0
    (by positivity) hfresh hcount
  refine ⟨R, ?_, hmeet⟩
  calc
    R.card ≤ 160 * (20 * a^2 * a^12 * b) := hR
    _ = (3200 * b) * a^14 := by ring
    _ ≤ a * a^14 := Nat.mul_le_mul_right _ (show 3200 * b ≤ a by dsimp only [b]; omega)
    _ = a^15 := by ring
    _ ≤ n / a := (Nat.le_div_iff_mul_le ha0).mpr (by rw [← pow_succ]; exact hnlo)

end EG184
