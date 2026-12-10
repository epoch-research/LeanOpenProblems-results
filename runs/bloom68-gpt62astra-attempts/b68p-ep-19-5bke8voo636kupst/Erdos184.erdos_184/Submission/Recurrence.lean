import Submission.Cost

/-! # A linear bound for the halving recurrence

The objects can be arbitrary: their orders, not their labels, drive the induction.
`ReductionAt` counts children with multiplicity. Its subtraction of retired mass is in `ℝ`,
not truncated subtraction in `ℕ`. The constants and the large-order cutoff are uniform.
-/

open Filter

namespace EG.Recurrence

/-- The order-scale error in both the vertex budget and the fee. -/
noncomputable def logError (n : ℕ) : ℝ := (n : ℝ) / (Real.log n) ^ 2

/-- One step at order `n`. Empty lists and zero-order children are allowed. -/
def ReductionAt {α : Type*} (size : α → ℕ) (f : α → ℝ) (valid : α → Prop)
    (A B : ℝ) (n : ℕ) : Prop :=
  ∀ p, valid p → size p = n → ∃ (k : ℝ) (children : List α), 0 ≤ k ∧
    (∀ q ∈ children, valid q ∧ size q ≤ n / 2) ∧
    ((children.map size).sum : ℝ) ≤ (n : ℝ) - k + A * logError n ∧
    f p ≤ (children.map f).sum + B * (k + logError n)

/-- Density at log-order `x`, clipped on the left so that even leaves get at least `1/2`. -/
private noncomputable def density (d x : ℝ) : ℝ := 1 - d / max (2 * d) x

private theorem density_bounds {d : ℝ} (hd : 0 < d) (x : ℝ) :
    1 / 2 ≤ density d x ∧ density d x ≤ 1 := by
  have h := le_max_left (2 * d) x
  have hpos : 0 < max (2 * d) x := by linarith
  have hhalf : d / max (2 * d) x ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
  dsimp [density]
  constructor <;> linarith [div_nonneg hd.le hpos.le]

private theorem density_mono {d : ℝ} (hd : 0 < d) : Monotone (density d) := by
  intro x y hxy
  exact sub_le_sub_left (div_le_div_of_nonneg_left hd.le
    (lt_of_lt_of_le (by linarith) (le_max_left (2 * d) x)) (max_le_max_left _ hxy)) _

/-- Above the clip the gain in density on doubling is at least `d * log 2 / x²`. -/
private theorem density_gap {d x : ℝ} (hd : 0 < d) (hx : 2 * d ≤ x - Real.log 2) :
    d * Real.log 2 / x ^ 2 ≤ density d x - density d (x - Real.log 2) := by
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : 0 < x - Real.log 2 := by linarith
  have hx' : 0 < x := by linarith
  rw [density, density, max_eq_right (show 2 * d ≤ x by linarith), max_eq_right hx]
  calc
    _ ≤ d * Real.log 2 / (x * (x - Real.log 2)) :=
      div_le_div_of_nonneg_left (mul_nonneg hd.le hr.le) (mul_pos hx' hy)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hx'.le)
    _ = _ := by field_simp; ring

/-- The saved density pays for both the inflation and the error term. The child's
coefficient is already at least `B`, so the retired mass pays for its own fee. -/
private theorem close_step {A B C d x N k : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hA : d * Real.log 2 = |A| + 1) (hB : B ≤ C / 2) (hx : 2 * d ≤ x - Real.log 2)
    (hN : 0 ≤ N) (hk : 0 ≤ k) :
    C * density d (x - Real.log 2) * (N - k + A * (N / x ^ 2)) + B * (k + N / x ^ 2) ≤
      C * density d x * N := by
  let v := C * density d (x - Real.log 2)
  obtain ⟨hl, hu⟩ := density_bounds hd (x - Real.log 2)
  have hvlo : C / 2 ≤ v := by simpa [v, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl hC
  have hvhi : v ≤ C := by simpa [v] using mul_le_mul_of_nonneg_left hu hC
  have hv : 0 ≤ v := (div_nonneg hC (by norm_num)).trans hvlo
  have hvB := hB.trans hvlo
  have hcoef : v * A + B ≤ C * (d * Real.log 2) := by
    have hm := (mul_le_mul_of_nonneg_left (le_abs_self A) hv).trans
      (mul_le_mul_of_nonneg_right hvhi (abs_nonneg A))
    rw [hA]; linarith only [hm, hvB, hvhi]
  have hgap : (v * A + B) / x ^ 2 ≤ C * density d x - v := calc
    _ ≤ C * (d * Real.log 2) / x ^ 2 := div_le_div_of_nonneg_right hcoef (sq_nonneg _)
    _ = C * (d * Real.log 2 / x ^ 2) := by ring
    _ ≤ C * (density d x - density d (x - Real.log 2)) :=
      mul_le_mul_of_nonneg_left (density_gap hd hx) hC
    _ = _ := mul_sub ..
  calc
    _ = v * N + ((v * A + B) / x ^ 2) * N + (B - v) * k := by dsimp only [v]; ring
    _ ≤ v * N + (C * density d x - v) * N + 0 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hgap hN))
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvB) hk)
    _ = _ := by ring

private theorem sum_cost_le {α : Type*} {size : α → ℕ} {f : α → ℝ} {v : ℝ}
    (l : List α) (h : ∀ q ∈ l, f q ≤ v * size q) :
    (l.map f).sum ≤ v * ((l.map size).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.forall_mem_cons.mp h
    simpa [mul_add] using add_le_add hq (ih hl)

/-- It is enough to have some uniform linear coefficient on every bounded order range. -/
private theorem linear_of_reduction_aux {α : Type*} {size : α → ℕ} {f : α → ℝ} {valid : α → Prop}
    {A B : ℝ} (hlocal : ∀ T : ℕ, ∃ U : ℝ, 0 ≤ U ∧
      ∀ p, valid p → size p < T → f p ≤ U * size p)
    (hred : ∀ᶠ n : ℕ in atTop, ReductionAt size f valid A B n) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, valid p → f p ≤ C * size p := by
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := (|A| + 1) / Real.log 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdA : d * Real.log 2 = |A| + 1 := div_mul_cancel₀ _ hr.ne'
  have hlog : ∀ᶠ n : ℕ in atTop, 2 * d + Real.log 2 ≤ Real.log n :=
    (Real.tendsto_log_atTop.eventually_ge_atTop _).natCast_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hred.and hlog).and (eventually_gt_atTop 0))
  obtain ⟨U, hU, hbase⟩ := hlocal T
  let C := 2 * (U + |B| + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCU : U ≤ C / 2 := by dsimp [C]; linarith [abs_nonneg B]
  have hCB : B ≤ C / 2 := by dsimp [C]; linarith [le_abs_self B]
  have claim (n : ℕ) : ∀ p, valid p → size p = n → f p ≤ C * density d (Real.log n) * n := by
    induction n using Nat.strong_induction_on with | h n ih => _
    intro p hp hsize
    by_cases hn : T ≤ n
    · obtain ⟨⟨hstep, hx⟩, hnpos⟩ := hT n hn
      let x := Real.log n
      have hy : 2 * d ≤ x - Real.log 2 := by dsimp [x]; linarith only [hx]
      let v := C * density d (x - Real.log 2)
      have hv : 0 ≤ v := mul_nonneg hC.le ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans
        (density_bounds hd _).1)
      obtain ⟨k, l, hk, hl, hmass, hfee⟩ := hstep p hp hsize
      have hchild (q) (hq : q ∈ l) : f q ≤ v * size q := by
        obtain ⟨hqv, hqhalf⟩ := hl q hq
        have hm : Real.log (size q) ≤ x - Real.log 2 := by
          rcases Nat.eq_zero_or_pos (size q) with h0 | hpos
          · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hd, hy]
          · have hmul : size q * 2 ≤ n := by omega
            have hmreal : (size q : ℝ) * 2 ≤ n := by exact_mod_cast hmul
            have hh := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < size q)
              ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmreal)
            rwa [Real.log_div (by exact_mod_cast hnpos.ne') (by norm_num)] at hh
        apply (ih (size q) (by omega) q hqv rfl).trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (density_mono hd hm) hC.le) (Nat.cast_nonneg _)
      calc
        _ ≤ (l.map f).sum + B * (k + logError n) := hfee
        _ ≤ v * (n - k + A * logError n) + B * (k + logError n) :=
          add_le_add_left ((sum_cost_le l hchild).trans (mul_le_mul_of_nonneg_left hmass hv)) _
        _ ≤ _ := close_step hd hC.le hdA hCB hy (Nat.cast_nonneg _) hk
    · have hb := hbase p hp (hsize.trans_lt (lt_of_not_ge hn))
      rw [hsize] at hb
      apply hb.trans (mul_le_mul_of_nonneg_right (hCU.trans ?_) (Nat.cast_nonneg _))
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (density_bounds hd _).1 hC.le
  refine ⟨C, hC, fun p hp => (claim _ p hp rfl).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (density_bounds hd _).2 hC.le).trans_eq
    (mul_one _)) (Nat.cast_nonneg _)

/-- **Uniform linear recurrence.** A quadratic bound and an eventual `ReductionAt` give
one linear bound for all valid objects of all orders. Neither coefficient is required
to be positive, and no bound on the number of children is needed. -/
theorem linear_of_reduction {α : Type*} {size : α → ℕ} {f : α → ℝ} {valid : α → Prop}
    {A B : ℝ} (hbase : ∀ p, valid p → f p ≤ (size p : ℝ) ^ 2)
    (hred : ∀ᶠ n : ℕ in atTop, ReductionAt size f valid A B n) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, valid p → f p ≤ C * size p := by
  apply linear_of_reduction_aux ?_ hred
  intro T
  refine ⟨T, Nat.cast_nonneg _, fun p hp hs => (hbase p hp).trans ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le) (Nat.cast_nonneg _)

/-- Fixed-cutoff version: the quadratic bound need only hold *below the original
cutoff*, not on the possibly larger base range in the logarithmic induction.
A preliminary finite induction controls that intermediate range. -/
theorem linear_of_reduction_above {α : Type*} {size : α → ℕ} {f : α → ℝ} {valid : α → Prop}
    {A B : ℝ} {n₀ : ℕ} (h₀ : 0 < n₀)
    (hbase : ∀ p, valid p → size p < n₀ → f p ≤ (size p : ℝ) ^ 2)
    (hred : ∀ n ≥ n₀, ReductionAt size f valid A B n) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, valid p → f p ≤ C * size p := by
  apply linear_of_reduction_aux ?_ ((eventually_ge_atTop n₀).mono hred)
  intro T
  induction T with
  | zero => exact ⟨0, le_rfl, fun p _ hs => (Nat.not_lt_zero (size p) hs).elim⟩
  | succ n ih =>
    obtain ⟨U, hU, hsmall⟩ := ih
    let e := logError n
    let M := (n : ℝ) + |A| * e
    let V := max (max U (n : ℝ)) (U * M + |B| * (M + e))
    have hUV : U ≤ V := (le_max_left ..).trans (le_max_left ..)
    have hnV : (n : ℝ) ≤ V := (le_max_right ..).trans (le_max_left ..)
    refine ⟨V, hU.trans hUV, fun p hp hs => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | hn
    · exact (hsmall p hp hlt).trans (mul_le_mul_of_nonneg_right hUV (Nat.cast_nonneg _))
    by_cases hlow : n < n₀
    · apply (hbase p hp (hn.trans_lt hlow)).trans
      rw [sq, hn]; exact mul_le_mul_of_nonneg_right hnV (Nat.cast_nonneg _)
    have hnpos := h₀.trans_le (le_of_not_gt hlow)
    obtain ⟨k, l, hk, hl, hm, hf⟩ := hred n (le_of_not_gt hlow) p hp hn
    change ((l.map size).sum : ℝ) ≤ n - k + A * e at hm
    have he : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hA := mul_le_mul_of_nonneg_right (le_abs_self A) he
    have hmass : ((l.map size).sum : ℝ) ≤ M := by dsimp [M]; linarith only [hm, hk, hA]
    have hkM : k ≤ M := by
      dsimp [M]; linarith only [hm, hA, Nat.cast_nonneg (α := ℝ) (l.map size).sum]
    have hchildren : (l.map f).sum ≤ U * M := by
      apply (sum_cost_le l ?_).trans (mul_le_mul_of_nonneg_left hmass hU)
      intro q hq
      obtain ⟨hqv, hqhalf⟩ := hl q hq
      exact hsmall q hqv (by omega)
    have hfee : B * (k + e) ≤ |B| * (M + e) := mul_le_mul (le_abs_self B) (add_le_add_left hkM _)
      (add_nonneg hk he) (abs_nonneg B)
    have h' : f p ≤ V := (hf.trans (add_le_add hchildren hfee)).trans (le_max_right ..)
    rw [hn]
    exact h'.trans (le_mul_of_one_le_right (hU.trans hUV) (by exact_mod_cast hnpos : (1 : ℝ) ≤ n))

/-- Scalar version. No monotonicity or growth bound on `f` is needed: a finite
range of *positive* orders always has a uniform coefficient. Thus only the order-zero
case of the quadratic base bound is required. -/
theorem scalar_linear_of_reduction {f : ℕ → ℝ} {A B : ℝ} (hzero : f 0 ≤ 0)
    (hred : ∀ᶠ n : ℕ in atTop, ∃ (k : ℝ) (l : List ℕ), 0 ≤ k ∧
      (∀ m ∈ l, m ≤ n / 2) ∧ (l.sum : ℝ) ≤ (n : ℝ) - k + A * logError n ∧
      f n ≤ (l.map f).sum + B * (k + logError n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C * n := by
  have hr : ∀ᶠ n : ℕ in atTop, ReductionAt id f (fun _ => True) A B n := by
    filter_upwards [hred] with n ⟨k, l, hk, hl, hm, hf⟩
    intro p _ heq
    subst n
    exact ⟨k, l, hk, fun m h => ⟨trivial, hl m h⟩, by simpa using hm, hf⟩
  have hlocal (T : ℕ) : ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℕ, True → n < T → f n ≤ U * n := by
    let U := ∑ n ∈ Finset.range T, |f n|
    have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨U, hU, fun n _ hn => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using hzero
    · have hterm : |f n| ≤ U :=
        Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr hn)
      exact (le_abs_self _).trans (hterm.trans (le_mul_of_one_le_right hU (by exact_mod_cast hpos)))
  obtain ⟨C, hC, hb⟩ := linear_of_reduction_aux hlocal hr
  exact ⟨C, hC, fun n => hb n trivial⟩

/-- Supply a `ReductionAt` using a finite index set. Indices, not the images of the
children, are counted, so coincident orders or even repeated children are fine. -/
theorem ReductionAt.of_finset {α ι : Type*} {size : α → ℕ} {f : α → ℝ} {valid : α → Prop}
    {A B : ℝ} {n : ℕ} (h : ∀ p, valid p → size p = n →
      ∃ (k : ℝ) (I : Finset ι) (child : ι → α), 0 ≤ k ∧
        (∀ i ∈ I, valid (child i) ∧ size (child i) ≤ n / 2) ∧
        (((∑ i ∈ I, size (child i)) : ℕ) : ℝ) ≤ (n : ℝ) - k + A * logError n ∧
        f p ≤ (∑ i ∈ I, f (child i)) + B * (k + logError n)) :
    ReductionAt size f valid A B n := by
  intro p hp hn
  obtain ⟨k, I, child, hk, hc, hm, hf⟩ := h p hp hn
  refine ⟨k, I.toList.map child, hk, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact hc i (Finset.mem_toList.mp hi)
  · simpa only [List.map_map, Finset.sum_map_toList, Function.comp_def] using hm
  · simpa only [List.map_map, Finset.sum_map_toList, Function.comp_def] using hf

end EG.Recurrence

namespace EG

/-- The trivial quadratic bound, uniformly in the vertex labels (also for the empty support). -/
theorem cost_le_order_sq {S : Vert} {E : Edges} (h : On S E) : cost E ≤ S.card ^ 2 := by
  have hs : E ⊆ S.sym2 := fun e he => Finset.mem_sym2_iff.mpr (h e he).2
  apply (cost_le_card E).trans ((Finset.card_le_card hs).trans ?_)
  rw [Finset.sym2_eq_image, sq, ← Finset.card_product]
  exact Finset.card_image_le

/-- Graph form of the one-step hypothesis. Child supports may overlap, and need not
be subsets of the parent (e.g. a quotient may introduce fresh vertex labels). -/
def CostReductionAt (A B : ℝ) (n : ℕ) : Prop :=
  ∀ (S : Vert) (E : Edges), S.card = n → On S E →
    ∃ (k : ℝ) (D : List (Vert × Edges)), 0 ≤ k ∧
      (∀ Q ∈ D, On Q.1 Q.2 ∧ Q.1.card ≤ n / 2) ∧
      (((D.map (fun Q => Q.1.card)).sum : ℕ) : ℝ) ≤ (n : ℝ) - k + A * Recurrence.logError n ∧
      (cost E : ℝ) ≤ (((D.map (fun Q => cost Q.2)).sum : ℕ) : ℝ) + B * (k + Recurrence.logError n)

/-- Uniform reductions on sufficiently large supports imply the labelled graph cost bound.
No estimate on small graphs is a hypothesis. -/
theorem cost_linear_of_reduction {A B : ℝ} (hred : ∀ᶠ n : ℕ in atTop, CostReductionAt A B n) :
    ∃ C : ℝ, ∀ (S : Vert) (E : Edges), On S E → (cost E : ℝ) ≤ C * S.card := by
  let size (Q : Vert × Edges) := Q.1.card
  let f (Q : Vert × Edges) : ℝ := cost Q.2
  let valid (Q : Vert × Edges) := On Q.1 Q.2
  have hr : ∀ᶠ n : ℕ in atTop, Recurrence.ReductionAt size f valid A B n := by
    filter_upwards [hred] with n h
    rintro ⟨S, E⟩ hp hn
    obtain ⟨k, D, hk, hm, hs, hf⟩ := h S E hn hp
    exact ⟨k, D, hk, hm, hs, by simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def]
      using hf⟩
  have hb (Q : Vert × Edges) (hQ : valid Q) : f Q ≤ (size Q : ℝ) ^ 2 := by
    dsimp [f, size]
    exact_mod_cast cost_le_order_sq hQ
  obtain ⟨C, _, hC⟩ := Recurrence.linear_of_reduction hb hr
  exact ⟨C, fun S E hSE => hC (S, E) hSE⟩

/-- The two integer thresholds used for greedy removal and the bounded-circumference split. -/
noncomputable def sparseT (n : ℕ) : ℕ := ⌈(n : ℝ) / (Real.log n) ^ 8⌉₊

/-- The lower target for a full vertex block in the sparse split. -/
noncomputable def sparseL (n : ℕ) : ℕ := ⌈(n : ℝ) / (Real.log n) ^ 3⌉₊

/-- Numerical guarantees, in the same integer arithmetic as `EG.sparse_split` for the
child orders and duplicate occurrences. The cycle-count bound also holds before flooring. -/
structure SparseThresholds (n t L : ℕ) : Prop where
  t_pos : 0 < t
  L_pos : 0 < L
  child_order : 2 * L + t ≤ n / 2
  inflation : ∀ q : ℕ, q ≤ 2 * n → ((t * (q / L) : ℕ) : ℝ) ≤ 4 * (n : ℝ) / (Real.log n) ^ 5
  cycle_fee : ∀ e : ℕ, (e : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 12 →
    (e : ℝ) / t ≤ (n : ℝ) / (Real.log n) ^ 4

/-- A flexible version of the ceiling estimates, before choosing a numerical cutoff. -/
theorem sparse_thresholds_of_pow_le {n : ℕ} (hx3 : 3 ≤ Real.log n) (hx8 : (Real.log n) ^ 8 ≤ n) :
    SparseThresholds n (sparseT n) (sparseL n) := by
  let N : ℝ := n
  let x := Real.log N
  change 3 ≤ x at hx3
  change x ^ 8 ≤ N at hx8
  have hx : 0 < x := by linarith only [hx3]
  have hx38 : x ^ 3 ≤ x ^ 8 := pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide)
  have hN : 0 < N := (pow_pos hx 8).trans_le hx8
  have h12 : 12 ≤ x ^ 3 := calc
    (12 : ℝ) ≤ 3 ^ 3 := by norm_num
    _ ≤ x ^ 3 := by gcongr
  have htlo : N / x ^ 8 ≤ sparseT n := Nat.le_ceil _
  have hLlo : N / x ^ 3 ≤ sparseL n := Nat.le_ceil _
  have ceil_bound {z : ℝ} (hz : 1 ≤ z) : (⌈z⌉₊ : ℝ) ≤ 2 * z :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hz)).le.trans (by linarith)
  have hthi : (sparseT n : ℝ) ≤ 2 * (N / x ^ 8) := ceil_bound ((one_le_div₀ (pow_pos hx _)).mpr hx8)
  have hLhi : (sparseL n : ℝ) ≤ 2 * (N / x ^ 3) :=
    ceil_bound ((one_le_div₀ (pow_pos hx _)).mpr (hx38.trans hx8))
  have hLt : (sparseT n : ℝ) ≤ 2 * (N / x ^ 3) := hthi.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN.le (pow_pos hx _) hx38) (by norm_num))
  have hLpos : (0 : ℝ) < sparseL n := (div_pos hN (pow_pos hx _)).trans_le hLlo
  refine ⟨Nat.cast_pos.mp ((div_pos hN (pow_pos hx _)).trans_le htlo),
    Nat.cast_pos.mp hLpos, ?_, ?_, ?_⟩
  · have hhalf : (2 * (sparseL n : ℝ) + sparseT n) ≤ N / 2 := calc
      _ ≤ 6 * (N / x ^ 3) := by linarith only [hLhi, hLt]
      _ = 6 * N / x ^ 3 := by ring
      _ ≤ _ := (div_le_iff₀ (pow_pos hx _)).mpr (by linarith only [mul_le_mul_of_nonneg_left h12 hN.le])
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hdouble : (2 * (sparseL n : ℝ) + sparseT n) * 2 ≤ (n : ℝ) :=
      (le_div_iff₀ (by norm_num)).mp hhalf
    exact_mod_cast hdouble
  · intro q hq
    have hq' : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hq
    have hdiv : (q : ℝ) / sparseL n ≤ 2 * x ^ 3 := (div_le_iff₀ hLpos).mpr
      (by linarith only [hq', (div_le_iff₀ (pow_pos hx _)).mp hLlo])
    calc
      _ = (sparseT n : ℝ) * (↑(q / sparseL n) : ℝ) := Nat.cast_mul ..
      _ ≤ (2 * (N / x ^ 8)) * (2 * x ^ 3) := mul_le_mul hthi (Nat.cast_div_le.trans hdiv)
        (Nat.cast_nonneg _) (by positivity)
      _ = 4 * N / x ^ 5 := by field_simp; ring
  · intro e he
    calc
      _ ≤ (N ^ 2 / x ^ 12) / sparseT n := div_le_div_of_nonneg_right he (Nat.cast_nonneg _)
      _ ≤ (N ^ 2 / x ^ 12) / (N / x ^ 8) := div_le_div_of_nonneg_left (by positivity) (by positivity) htlo
      _ = N / x ^ 4 := by field_simp

/-- In particular the threshold estimates hold for `log n ≥ 9!`, well below the
cutoff in the research notes: `x^8 ≤ x^9/9! ≤ exp x` there. -/
theorem sparse_thresholds {n : ℕ} (hlog : 362880 ≤ Real.log n) :
    SparseThresholds n (sparseT n) (sparseL n) := by
  have hn : 0 < n := by
    by_contra! h
    norm_num [Nat.le_zero.mp h] at hlog
  have hx : 0 ≤ Real.log n := by linarith
  have h9 := Real.pow_div_factorial_le_exp (Real.log n) hx 9
  rw [Real.exp_log (Nat.cast_pos.mpr hn)] at h9
  norm_num [Nat.factorial] at h9
  apply sparse_thresholds_of_pow_le (by linarith)
  calc
    (Real.log n) ^ 8 ≤ (Real.log n) ^ 9 / 362880 := (le_div_iff₀ (by norm_num)).mpr (by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := h9

/-- Eventual form, convenient for combining uniform asymptotic estimates. -/
theorem eventually_sparse_thresholds :
    ∀ᶠ n : ℕ in atTop, SparseThresholds n (sparseT n) (sparseL n) :=
  ((Real.tendsto_log_atTop.eventually_ge_atTop 362880).natCast_atTop).mono fun _ => sparse_thresholds

end EG
