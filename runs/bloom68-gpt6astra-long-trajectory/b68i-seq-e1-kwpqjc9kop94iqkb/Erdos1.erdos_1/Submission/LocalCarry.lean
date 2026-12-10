import Submission.LocalRecurrence
import Submission.LocalTables

/-! Uniform carry bounds, completion exclusion, and the exact short-charge property. -/

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Erdos1Disproof.Local

/-- The integer equations produced by monic elimination. -/
structure Carries (n : ℕ) (p q : ℕ → ℤ) (μ ν : ℤ) (c : ℕ → ℤ) : Prop where
  start : c 0 = -eps n * (2 * μ - ν)
  zero : c 1 = 0
  finish : c (n + 1) = ν
  step : ∀ i < n, p i - q i - 2 * q (i + 1) = 4 * c (i + 2) + c (i + 1) - c i
  last : p n - q n = 2 * μ + ν - c n

/-- A maximum principle supplies a coarse bound without real embeddings. -/
theorem carry_bound {n : ℕ} (hn : 1 ≤ n) {p q c : ℕ → ℤ} {μ ν : ℤ}
    (hp : ∀ i ≤ n, |p i| ≤ 1) (hq : ∀ i ≤ n, |q i| ≤ 1)
    (hc : Carries n p q μ ν c) :
    ∀ i, 1 ≤ i → i ≤ n + 1 → |c i| ≤ 6 := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (n + 1))
    (fun i => |c i|) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hj' := Finset.mem_Icc.mp hj
  have hm (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 1) : |c i| ≤ |c j| :=
    hmax i (Finset.mem_Icc.mpr ⟨hi, hi'⟩)
  have hcn := abs_le.mp (hm n hn (by omega))
  have hν : -|c j| ≤ ν ∧ ν ≤ |c j| := by
    simpa [hc.finish] using abs_le.mp (hm (n + 1) (by omega) le_rfl)
  have hpn := abs_le.mp (hp n le_rfl)
  have hqn := abs_le.mp (hq n le_rfl)
  have hl := hc.last
  have hs := hc.start
  have hzero := hc.zero
  have hstart : |c 0| ≤ 2 + 3 * |c j| := by
    rw [abs_le]
    rcases eps_cases n with he | he <;> rw [he] at hs <;> norm_num at hs <;> omega
  have hbound : |c j| ≤ 6 := by
    by_cases hj1 : j = 1
    · simp [hj1, hc.zero]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have hin : i < n := by omega
    have he := hc.step i hin
    have hp0 := abs_le.mp (hp i (by omega))
    have hq0 := abs_le.mp (hq i (by omega))
    have hq1 := abs_le.mp (hq (i + 1) (by omega))
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.zero_add] at *
      rw [hc.zero] at he
      have hb0 := abs_le.mp hstart
      rcases le_total 0 (c 2) with hh | hh
      · rw [abs_of_nonneg hh] at hb0 ⊢
        omega
      · rw [abs_of_nonpos hh] at hb0 ⊢
        omega
    · have hb0 := abs_le.mp (hm i (by omega) (by omega))
      have hb1 := abs_le.mp (hm (i + 1) (by omega) (by omega))
      rcases le_total 0 (c (i + 2)) with hh | hh
      · rw [abs_of_nonneg hh] at hb0 hb1 ⊢
        omega
      · rw [abs_of_nonpos hh] at hb0 hb1 ⊢
        omega
  intro i hi hi'
  exact (hm i hi hi').trans hbound

theorem residual_bound {n : ℕ} (hn : 1 ≤ n) {p q c : ℕ → ℤ} {μ ν : ℤ}
    (hp : ∀ i ≤ n, |p i| ≤ 1) (hq : ∀ i ≤ n, |q i| ≤ 1)
    (hc : Carries n p q μ ν c) : |2 * μ - ν| ≤ 20 := by
  have hh := carry_bound hn hp hq hc
  have ha := abs_le.mp (hh n hn (by omega))
  have hb := abs_le.mp (hh (n + 1) (by omega) le_rfl)
  have hp' := abs_le.mp (hp n le_rfl)
  have hq' := abs_le.mp (hq n le_rfl)
  have hf := hc.finish
  have hl := hc.last
  rw [abs_le]
  omega

lemma flipNext_mono {S T : Finset State} (h : S ⊆ T) : flipNext S ⊆ flipNext T := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨s, h hs, hx⟩

/-- After the transient prefix, the alternating invariant persists for any length. -/
theorem flip_path {N : ℕ} (hN : 6 ≤ N) (s : ℕ → State)
    (hstart : s 0 ∈ initial)
    (hstep : ∀ i < N, s (i + 1) ∈ flipNext {s i}) : s N ∈ D := by
  have hreach : ∀ i, i ≤ N → s i ∈ escape i := by
    intro i
    induction i with
    | zero => intro _; exact hstart
    | succ i ih =>
      intro hi
      exact flipNext_mono (Finset.singleton_subset_iff.mpr (ih (by omega)))
        (hstep i (by omega))
  have hsix : s 6 ∈ D := escape_six (hreach 6 hN)
  have htail : ∀ i, 6 ≤ i → i ≤ N → s i ∈ D := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact hsix
    | succ i hi ih =>
      intro hiN
      apply flipNext_D
      exact flipNext_mono (Finset.singleton_subset_iff.mpr (ih (by omega)))
        (hstep i (by omega))
  exact htail N hN le_rfl

/-- A positive completion residual is impossible. -/
theorem positive_residual_impossible {n : ℕ} (hn : 6 ≤ n)
    {p q c : ℕ → ℤ} {μ ν : ℤ}
    (hp : ∀ i ≤ n, |p i| ≤ 1) (hq : ∀ i ≤ n, |q i| ≤ 1)
    (hc : Carries n p q μ ν c) (hk : 0 < 2 * μ - ν) : False := by
  let σ : ℕ → ℤ := fun i => -eps n * eps i
  let s : ℕ → State := fun i => (σ i * c i, σ i * c (i + 1), σ i * q i)
  have hσ (i : ℕ) : |σ i| = 1 := by simp [σ, abs_mul]
  have hσs (i : ℕ) : σ (i + 1) = -σ i := by simp [σ]
  have hσn : σ n = -1 := by simp [σ, neg_mul]
  have hinit0 : σ 0 * c 0 = 2 * μ - ν := by
    rw [hc.start]
    dsimp [σ]
    calc
      (-eps n * 1) * (-eps n * (2 * μ - ν)) =
          (eps n * eps n) * (2 * μ - ν) := by ring
      _ = 2 * μ - ν := by rw [eps_sq, one_mul]
  have hstart : s 0 ∈ initial := by
    have hb := abs_le.mp (residual_bound (by omega) hp hq hc)
    change (σ 0 * c 0, σ 0 * c 1, σ 0 * q 0) ∈ initial
    rw [hinit0, hc.zero, mul_zero]
    apply Finset.mem_biUnion.mpr
    refine ⟨2 * μ - ν, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨σ 0 * q 0, (mem_digits _).mpr ?_, rfl⟩
    simpa [abs_mul, hσ] using hq 0 (by omega)
  have hsteps : ∀ i < n, s (i + 1) ∈ flipNext {s i} := by
    intro i hi
    have hp' : |σ i * p i| ≤ 1 := by simpa [abs_mul, hσ] using hp i (by omega)
    have hq' : |σ i * q (i + 1)| ≤ 1 := by
      simpa [abs_mul, hσ] using hq (i + 1) (by omega)
    have he : σ i * p i - σ i * q i - 2 * (σ i * q (i + 1)) =
        4 * (σ i * c (i + 2)) + σ i * c (i + 1) - σ i * c i := by
      calc
        _ = σ i * (p i - q i - 2 * q (i + 1)) := by ring
        _ = σ i * (4 * c (i + 2) + c (i + 1) - c i) := by rw [hc.step i hi]
        _ = _ := by ring
    have hm := mem_flipNext (S := {s i}) (by simp [s]) hp' hq' he
    simpa [s, hσs, neg_mul, Nat.add_assoc] using hm
  have hend := flip_path hn s hstart hsteps
  have ht : (-c n, -ν, -q n) ∈ D := by
    simpa [s, hσn, hc.finish] using hend
  exact terminal_D ht (hp n le_rfl) rfl hk hc.last

lemma Carries.neg {n : ℕ} {p q c : ℕ → ℤ} {μ ν : ℤ}
    (hc : Carries n p q μ ν c) :
    Carries n (fun i => -p i) (fun i => -q i) (-μ) (-ν) (fun i => -c i) where
  start := by rw [hc.start]; ring
  zero := by simp [hc.zero]
  finish := by rw [hc.finish]
  step := by intro i hi; linarith [hc.step i hi]
  last := by linarith [hc.last]

/-- Forward closure of the raw-zero state alphabet. -/
theorem zero_path_closed (N : ℕ) (p q c : ℕ → ℤ)
    (hstart : (c 0, c 1, q 0) ∈ ZStates)
    (hp : ∀ i < N, |p i| ≤ 1) (hq : ∀ i ≤ N, |q i| ≤ 1)
    (he : ∀ i < N, p i - q i - 2 * q (i + 1) =
      4 * c (i + 2) + c (i + 1) - c i) : (c N, c (N + 1), q N) ∈ ZStates := by
  have hr : ∀ i ≤ N, (c i, c (i + 1), q i) ∈ ZStates := by
    intro i
    induction i with
    | zero => intro _; exact hstart
    | succ i ih =>
      intro hi
      exact (zero_step (ih (by omega)) (hp i (by omega))
        (hq (i + 1) hi) (he i (by omega))).1
  exact hr N le_rfl

/-- The completion introduces no new short relations, for all sufficiently large blocks. -/
theorem completion_zero {n : ℕ} (hn : 6 ≤ n) {p q c : ℕ → ℤ} {μ ν : ℤ}
    (hp : ∀ i ≤ n, |p i| ≤ 1) (hq : ∀ i ≤ n, |q i| ≤ 1)
    (hc : Carries n p q μ ν c) : μ = 0 ∧ ν = 0 := by
  have hk : 2 * μ - ν = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have hp' : ∀ i ≤ n, |(-p i)| ≤ 1 := by simpa only [abs_neg] using hp
      have hq' : ∀ i ≤ n, |(-q i)| ≤ 1 := by simpa only [abs_neg] using hq
      exact positive_residual_impossible hn hp' hq' hc.neg (by omega)
    · exact positive_residual_impossible hn hp hq hc hpos
  have hc0 : c 0 = 0 := by rw [hc.start, hk, mul_zero]
  have hs : (c 0, c 1, q 0) ∈ ZStates := by
    rw [hc0, hc.zero]
    exact initial_zero_state _ (hq 0 (by omega))
  have ht := zero_path_closed n p q c hs (fun i hi => hp i (by omega)) hq hc.step
  have hb := abs_le.mp (zero_state_bound ht)
  have hf := hc.finish
  omega

/-- Backward charge potential for every accepted raw-zero path.
A zero starting state consumes only zero digits; any other starting state has
adjusted total charge exactly two in absolute value. -/
theorem zero_path_charge (N : ℕ) (p q c : ℕ → ℤ)
    (hstart : (c 0, c 1, q 0) ∈ ZStates)
    (hp : ∀ i < N, |p i| ≤ 1) (hq : ∀ i ≤ N, |q i| ≤ 1)
    (he : ∀ i < N, p i - q i - 2 * q (i + 1) =
      4 * c (i + 2) + c (i + 1) - c i)
    (hend : (c N, c (N + 1), q N) = (0, 0, 0)) :
    ((c 0, c 1, q 0) = (0, 0, 0) →
      (∑ i ∈ Finset.range N, (p i + q i)) = 0 ∧ ∀ i < N, p i = 0 ∧ q i = 0) ∧
    ((c 0, c 1, q 0) ≠ (0, 0, 0) →
      (∑ i ∈ Finset.range N, (p i + q i)) - c 0 = 2 ∨
      (∑ i ∈ Finset.range N, (p i + q i)) - c 0 = -2) := by
  induction N generalizing p q c with
  | zero =>
    constructor
    · intro _; simp
    · intro hh; exact (hh hend).elim
  | succ N ih =>
    have ht := zero_step hstart (hp 0 (by omega)) (hq 1 (by omega)) (he 0 (by omega))
    simp only [Nat.zero_add] at ht
    have htail := ih (fun i => p (i + 1)) (fun i => q (i + 1)) (fun i => c (i + 1))
      ht.1 (fun i hi => hp (i + 1) (by omega)) (fun i hi => hq (i + 1) (by omega))
      (fun i hi => he (i + 1) (by omega)) hend
    simp only [Nat.zero_add] at htail
    rw [Finset.sum_range_succ']
    constructor
    · intro hs
      obtain ⟨hp0, hq0, hs'⟩ := ht.2.1 hs
      obtain ⟨hz, hall⟩ := htail.1 hs'
      refine ⟨by omega, ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨hp0, hq0⟩
      | succ i => exact hall i (by omega)
    · intro hs
      by_cases hs' : (c 1, c 2, q 1) = (0, 0, 0)
      · have hz := (htail.1 hs').1
        have hx := (ht.2.2 hs).1 hs'
        omega
      · have hx := (ht.2.2 hs).2 hs'
        have hz := htail.2 hs'
        omega

/-- The short-charge statement needed by the parity-block interface. -/
theorem completed_charge {n : ℕ} (hn : 6 ≤ n) (p q : ℕ → ℤ) (μ ν : ℤ)
    (hp : ∀ i ≤ n, |p i| ≤ 1) (hq : ∀ i ≤ n, |q i| ≤ 1)
    (hqend : q (n + 1) = 0)
    (hraw : raw (n + 1) p q =
      (2 * μ) • (a n + eps n • a 0) + ν • (a (n + 1) - eps n • a 0)) :
    |∑ i ∈ Finset.range (n + 1), (p i + q i)| ≤ 2 ∧
      ((∑ i ∈ Finset.range (n + 1), (p i + q i)) = 0 →
        ∀ i ≤ n, p i = 0 ∧ q i = 0) := by
  obtain ⟨c, h0, h1, hf, he, hl⟩ := raw_carries n p q μ ν hqend hraw
  have hc : Carries n p q μ ν c := ⟨h0, h1, hf, he, hl⟩
  obtain ⟨rfl, rfl⟩ := completion_zero hn hp hq hc
  have hc0 : c 0 = 0 := by simpa using h0
  have hcn : c (n + 1) = 0 := hf
  let c' : ℕ → ℤ := fun i => if i = n + 2 then 0 else c i
  have hold (i : ℕ) (hi : i < n + 2) : c' i = c i := by simp [c', show i ≠ n + 2 by omega]
  have hnew : c' (n + 2) = 0 := by simp [c']
  have hs : (c' 0, c' 1, q 0) ∈ ZStates := by
    rw [hold 0 (by omega), hold 1 (by omega), hc0, h1]
    exact initial_zero_state _ (hq 0 (by omega))
  have he' : ∀ i < n + 1, p i - q i - 2 * q (i + 1) =
      4 * c' (i + 2) + c' (i + 1) - c' i := by
    intro i hi
    by_cases hin : i < n
    · rw [hold i (by omega), hold (i + 1) (by omega), hold (i + 2) (by omega)]
      exact he i hin
    · have hie : i = n := by omega
      subst i
      rw [hnew, hold n (by omega), hold (n + 1) (by omega), hcn, hqend]
      linarith
  have ht : (c' (n + 1), c' (n + 1 + 1), q (n + 1)) = (0, 0, 0) := by
    rw [hold (n + 1) (by omega), hcn, hnew, hqend]
  have hq' : ∀ i ≤ n + 1, |q i| ≤ 1 := by
    intro i hi
    by_cases hin : i ≤ n
    · exact hq i hin
    · have hie : i = n + 1 := by omega
      simp [hie, hqend]
  have hz := zero_path_charge (n + 1) p q c' hs (fun i hi => hp i (by omega)) hq' he' ht
  have hc'0 : c' 0 = 0 := by rw [hold 0 (by omega), hc0]
  by_cases hstart : (c' 0, c' 1, q 0) = (0, 0, 0)
  · obtain ⟨hcharge, hall⟩ := hz.1 hstart
    refine ⟨by simp [hcharge], ?_⟩
    intro _ i hi
    exact hall i (by omega)
  · have hcharge := hz.2 hstart
    rw [hc'0, sub_zero] at hcharge
    constructor
    · rcases hcharge with hh | hh <;> simp [hh]
    · intro hh
      omega

end Erdos1Disproof.Local
