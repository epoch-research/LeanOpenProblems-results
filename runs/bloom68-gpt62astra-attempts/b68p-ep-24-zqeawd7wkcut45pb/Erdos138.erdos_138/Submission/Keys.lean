import FormalConjecturesUtil

/-!
# Fractional coordinates and fine keys

The cut for every coordinate is zero: we always take the representative in `[0,1)`.
The key records a uniform cell in each coordinate and a shell for the squared norm.
-/

namespace E138

open scoped BigOperators

/-- The unwrapped phase for coordinate `j` (the first denominator is `M`). -/
noncomputable def phase (M j n : ℕ) : ℝ := (n : ℝ) / (M : ℝ) ^ (j + 1)

/-- The representative of the phase in `[0,1)`. -/
noncomputable def y (M j n : ℕ) : ℝ := Int.fract (phase M j n)

/-- The coordinate cells of width `1/(4*k)` and the scaled squared-norm floor. -/
noncomputable def fineKey (M D k n : ℕ) : (Fin D → ℤ) × ℤ :=
  (fun j => ⌊(4 * (k : ℝ)) * y M j n⌋,
   ⌊2 * (M : ℝ) ^ 2 * ∑ j : Fin D, (y M j n) ^ 2⌋)

/-- The unwrapped phases along an arithmetic progression are affine. -/
theorem phase_ap (M j a d i : ℕ) :
    phase M j (a + i * d) = phase M j a + (i : ℝ) * phase M j d := by
  simp only [phase, Nat.cast_add, Nat.cast_mul]
  ring

private lemma integral_eq_zero {x : ℝ} (hint : ∃ z : ℤ, x = z) (hx : |x| < 1) : x = 0 := by
  obtain ⟨z, rfl⟩ := hint
  have hz : |z| < 1 := by exact_mod_cast hx
  simp [Int.abs_lt_one_iff.mp hz]

/-- Multiplying by `M` drops one denominator power, up to an integer digit. -/
private lemma y_mul_sub_integral {M : ℕ} (hM : (0 : ℝ) < M) (j n : ℕ) :
    ∃ z : ℤ, y M j n * M - Int.fract ((n : ℝ) / (M : ℝ) ^ j) = z := by
  have h : phase M j n * M = (n : ℝ) / (M : ℝ) ^ j := by
    rw [phase, pow_succ, ← div_div, div_mul_cancel₀ _ hM.ne']
  simpa only [y, h] using Int.fract_mul_natCast (phase M j n) M

/-- Two distinct sites below `M^D` have a coordinate gap of at least `1/M`. -/
theorem y_separates {M D n n' : ℕ} (hM : 2 ≤ M) (hn : n < M ^ D) (hn' : n' < M ^ D)
    (hne : n ≠ n') : ∃ j : Fin D, 1 / (M : ℝ) ≤ |y M j n - y M j n'| := by
  by_contra! hsmall
  have hM₀ : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have he (t : ℕ) (ht : t ≤ D) :
      Int.fract ((n : ℝ) / (M : ℝ) ^ t) = Int.fract ((n' : ℝ) / (M : ℝ) ^ t) := by
    induction t with
    | zero => simp
    | succ j ih =>
      have he := ih (Nat.le_of_succ_le ht)
      obtain ⟨u, hu⟩ := y_mul_sub_integral hM₀ j n
      obtain ⟨v, hv⟩ := y_mul_sub_integral hM₀ j n'
      have hint : ∃ z : ℤ, (y M j n - y M j n') * M = z := by
        refine ⟨u - v, ?_⟩
        rw [Int.cast_sub, ← hu, ← hv, he]
        ring
      have habs : |(y M j n - y M j n') * M| < 1 := by
        rw [abs_mul, abs_of_pos hM₀]
        exact (lt_div_iff₀ hM₀).mp (hsmall ⟨j, ht⟩)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (integral_eq_zero hint habs)).resolve_right hM₀.ne')
  have htop (m : ℕ) (hm : m < M ^ D) :
      Int.fract ((m : ℝ) / (M : ℝ) ^ D) = (m : ℝ) / (M : ℝ) ^ D := by
    apply Int.fract_eq_self.mpr
    exact ⟨by positivity, (div_lt_one (pow_pos hM₀ D)).mpr (by exact_mod_cast hm)⟩
  have h := he D le_rfl
  rw [htop n hn, htop n' hn', div_left_inj' (pow_pos hM₀ D).ne'] at h
  exact hne (by exact_mod_cast h)

/-- Even weighted by an index gap, two entries of the same scalar cell are close. -/
private lemma cell_weight_lt {k t : ℕ} {x b : ℝ} (ht : t ≤ k)
    (h : ⌊(4 * (k : ℝ)) * x⌋ = ⌊(4 * (k : ℝ)) * b⌋) :
    |(t : ℝ) * (x - b)| < 1 / 2 := by
  have hc := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (k : ℝ))] at hc
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t : ℝ) ≤ k) (abs_nonneg (x - b))
  linarith only [hc, hle]

/-- The affine relation on three phases holds on their representatives as well:
its defect is an integer, and the common cell makes it strictly smaller than one. -/
private lemma lift_affine_of_cells {k r s : ℕ} {x b z : ℝ} (hr : r ≤ k) (hs : s ≤ k)
    (h : (s : ℝ) * (x - b) + (r : ℝ) * (z - b) = 0)
    (hx : ⌊(4 * (k : ℝ)) * Int.fract x⌋ = ⌊(4 * (k : ℝ)) * Int.fract b⌋)
    (hz : ⌊(4 * (k : ℝ)) * Int.fract z⌋ = ⌊(4 * (k : ℝ)) * Int.fract b⌋) :
    (s : ℝ) * (Int.fract x - Int.fract b) + (r : ℝ) * (Int.fract z - Int.fract b) = 0 := by
  apply integral_eq_zero
  · refine ⟨(s : ℤ) * (⌊b⌋ - ⌊x⌋) + (r : ℤ) * (⌊b⌋ - ⌊z⌋), ?_⟩
    push_cast
    simp only [Int.fract]
    linear_combination h
  · exact (abs_add_le _ _).trans_lt (by linarith only [cell_weight_lt hs hx, cell_weight_lt hr hz])

/-- A separating coordinate alone pays for a unit of scaled squared distance. -/
private lemma scaled_sqDist_ge_one {D : ℕ} {c : ℝ} (hc : 0 < c) {X Y : Fin D → ℝ}
    (h : ∃ q, 1 / c ≤ |X q - Y q|) : 1 ≤ c ^ 2 * ∑ q, (X q - Y q) ^ 2 := by
  obtain ⟨q, hq⟩ := h
  calc
    1 ≤ ((X q - Y q) * c) ^ 2 := by
      rw [one_le_sq_iff_one_le_abs, abs_mul, abs_of_pos hc]
      exact (div_le_iff₀ hc).mp hq
    _ = c ^ 2 * (X q - Y q) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun t : Fin D => (X t - Y t) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q))
      (sq_nonneg _)

/-- At a weighted midpoint the chord excess of the squared norm is the weighted
sum of the squared distances to the endpoints. This precludes a common shell. -/
private lemma no_common_shell {D : ℕ} {r s C : ℝ} (hr : 0 < r) (hs : 0 < s)
    (X Y Z : Fin D → ℝ) (hline : ∀ q, s * (X q - Y q) + r * (Z q - Y q) = 0)
    (hX : 1 ≤ C * ∑ q, (X q - Y q) ^ 2) (hZ : 1 ≤ C * ∑ q, (Z q - Y q) ^ 2)
    (hfX : ⌊2 * C * ∑ q, X q ^ 2⌋ = ⌊2 * C * ∑ q, Y q ^ 2⌋)
    (hfZ : ⌊2 * C * ∑ q, Z q ^ 2⌋ = ⌊2 * C * ∑ q, Y q ^ 2⌋) : False := by
  let F (V : Fin D → ℝ) := 2 * C * ∑ q, V q ^ 2
  let G (V : Fin D → ℝ) := 2 * C * ∑ q, (V q - Y q) ^ 2
  have chord : s * (F X - F Y) + r * (F Z - F Y) = s * G X + r * G Z := by
    have he : (∑ q, (s * (X q ^ 2 - Y q ^ 2) + r * (Z q ^ 2 - Y q ^ 2))) =
        ∑ q, (s * (X q - Y q) ^ 2 + r * (Z q - Y q) ^ 2) := by
      apply Finset.sum_congr rfl
      intro q _
      linear_combination 2 * Y q * hline q
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at he
    dsimp only [F, G]
    linear_combination (2 * C) * he
  have hx : F X - F Y < 1 := (abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor hfX)).2
  have hz : F Z - F Y < 1 := (abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor hfZ)).2
  have upper := add_lt_add (mul_lt_mul_of_pos_left hx hs) (mul_lt_mul_of_pos_left hz hr)
  rw [chord] at upper
  have gx : 1 ≤ G X := by dsimp only [G]; linarith only [hX]
  have gz : 1 ≤ G Z := by dsimp only [G]; linarith only [hZ]
  exact upper.not_ge (add_le_add (mul_le_mul_of_nonneg_left gx hs.le)
    (mul_le_mul_of_nonneg_left gz hr.le))

/-- Three ordered indices of a positive-step progression cannot share a fine key. -/
private lemma no_fineKey_triple {M D k a d : ℕ} (hM : 2 ≤ M) (hd : 0 < d)
    (hend : a + (k - 1) * d < M ^ D) {i j l : Fin k} (hij : i < j) (hjl : j < l)
    (hX : fineKey M D k (a + i.val * d) = fineKey M D k (a + j.val * d))
    (hZ : fineKey M D k (a + l.val * d) = fineKey M D k (a + j.val * d)) : False := by
  let n (t : Fin k) := a + t.val * d
  let V (t : Fin k) (q : Fin D) := y M q (n t)
  have hsite (t : Fin k) : n t < M ^ D :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt t.isLt)) a).trans_lt hend
  have hmono : StrictMono n := fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hd) a
  let r := j.val - i.val
  let s := l.val - j.val
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjl)
  have hline (q : Fin D) :
      (s : ℝ) * (V i q - V j q) + (r : ℝ) * (V l q - V j q) = 0 := by
    refine lift_affine_of_cells (k := k) (x := phase M q (n i)) (b := phase M q (n j))
      (z := phase M q (n l)) ((Nat.sub_le _ _).trans j.isLt.le) ((Nat.sub_le _ _).trans l.isLt.le)
      ?_ (congrFun (congrArg Prod.fst hX) q) (congrFun (congrArg Prod.fst hZ) q)
    simp only [n, phase_ap, r, s, Nat.cast_sub (Fin.le_def.mp hij.le), Nat.cast_sub (Fin.le_def.mp hjl.le)]
    ring
  have hM₀ : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  apply no_common_shell (C := (M : ℝ) ^ 2) hr hs (V i) (V j) (V l) hline
  · exact scaled_sqDist_ge_one hM₀ (y_separates hM (hsite i) (hsite j) (hmono hij).ne)
  · exact scaled_sqDist_ge_one hM₀ (y_separates hM (hsite l) (hsite j) (hmono hjl).ne')
  · exact congrArg Prod.snd hX
  · exact congrArg Prod.snd hZ

/-- On a positive-step progression below `M^D`, every fine-key fiber has size at most two. -/
theorem fineKey_cap {M D k a d : ℕ} (hM : 2 ≤ M) (hd : 0 < d) (hend : a + (k - 1) * d < M ^ D)
    (key : (Fin D → ℤ) × ℤ) :
    ((Finset.univ : Finset (Fin k)).filter fun i => fineKey M D k (a + i.val * d) = key).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (Fin k)).filter fun i => fineKey M D k (a + i.val * d) = key
  change S.card ≤ 2
  by_contra! hc
  let t := S.orderEmbOfCardLe (show 3 ≤ S.card from hc)
  have ht (u : Fin 3) : fineKey M D k (a + (t u).val * d) = key :=
    (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem hc u)).2
  exact no_fineKey_triple hM hd hend (t.strictMono (by decide : (0 : Fin 3) < 1))
    (t.strictMono (by decide : (1 : Fin 3) < 2)) ((ht 0).trans (ht 1).symm) ((ht 2).trans (ht 1).symm)

/-- On an affine lift the shell trace is a quadratic floor trace. The common
natural coefficient bound can be used directly as a trace-counting parameter. -/
theorem fineKey_norm_quadratic {M D k a d : ℕ} (u v : Fin D → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j < 1) (hv : ∀ j, |v j| ≤ 1)
    (hline : ∀ (i : Fin k) (j : Fin D), y M j (a + i.val * d) = u j + (i.val : ℝ) * v j) :
    ∃ A B E : ℝ, |A| ≤ ((8 * D * M ^ 2 : ℕ) : ℝ) ∧ |B| ≤ ((8 * D * M ^ 2 : ℕ) : ℝ) ∧
      |E| ≤ ((8 * D * M ^ 2 : ℕ) : ℝ) ∧
      (fun i : Fin k => (fineKey M D k (a + i.val * d)).2) =
        fun i : Fin k => ⌊A + B * (i.val : ℝ) + E * (i.val : ℝ) ^ 2⌋ := by
  have hu' (j : Fin D) : |u j| ≤ 1 := by rw [abs_of_nonneg (hu j).1]; exact (hu j).2.le
  have bound (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 8) (p q : Fin D → ℝ)
      (hp : ∀ j, |p j| ≤ 1) (hq : ∀ j, |q j| ≤ 1) :
      |c * (M : ℝ) ^ 2 * ∑ j, p j * q j| ≤ ((8 * D * M ^ 2 : ℕ) : ℝ) := by
    have hsum : |∑ j, p j * q j| ≤ (D : ℝ) := calc
      _ ≤ ∑ j, |p j * q j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin D, (1 : ℝ) * 1 := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hp j) (hq j) (abs_nonneg _) zero_le_one
      _ = _ := by simp
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc (sq_nonneg _))]
    calc
      _ ≤ (8 * (M : ℝ) ^ 2) * D := mul_le_mul (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
        hsum (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  refine ⟨2 * (M : ℝ) ^ 2 * ∑ j, u j * u j, 4 * (M : ℝ) ^ 2 * ∑ j, u j * v j,
    2 * (M : ℝ) ^ 2 * ∑ j, v j * v j, bound 2 (by norm_num) (by norm_num) u u hu' hu',
    bound 4 (by norm_num) (by norm_num) u v hu' hv, bound 2 (by norm_num) (by norm_num) v v hv hv, ?_⟩
  funext i
  simp only [fineKey, hline, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply congrArg Int.floor
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The left endpoints of the `L` uniform half-open cells. -/
noncomputable def uniformGrid (L : ℕ) : Finset ℝ :=
  (Finset.Ico (0 : ℤ) L).image fun m : ℤ => (m : ℝ) / L

theorem uniformGrid_card_le (L : ℕ) : (uniformGrid L).card ≤ L := by
  calc
    _ ≤ (Finset.Ico (0 : ℤ) L).card := Finset.card_image_le
    _ = L := by simp [Int.card_Ico]

/-- A scalar cell floor is the number of grid cuts passed (including equality),
minus one for the cut at zero. The filtered grid is the uniform-grid `cutTag`. -/
theorem uniformGrid_floor {L : ℕ} (hL : 0 < L) (x : ℝ) :
    ⌊(L : ℝ) * Int.fract x⌋ = (((uniformGrid L).filter (· ≤ Int.fract x)).card : ℤ) - 1 := by
  classical
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let z := ⌊(L : ℝ) * Int.fract x⌋
  have hz₀ : 0 ≤ z := Int.floor_nonneg.mpr (mul_nonneg hL₀.le (Int.fract_nonneg _))
  have hzL : z < L := Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hL₀)
  have passed (m : ℤ) : (m : ℝ) / L ≤ Int.fract x ↔ m ≤ z := by
    rw [div_le_iff₀ hL₀, mul_comm, ← Int.le_floor]
  have cuts : (uniformGrid L).filter (· ≤ Int.fract x) =
      (Finset.Icc 0 z).image (fun m : ℤ => (m : ℝ) / L) := by
    ext c
    simp only [uniformGrid, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨m, ⟨hm, _⟩, rfl⟩, hcut⟩
      exact ⟨m, ⟨hm, (passed m).mp hcut⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hmz⟩, rfl⟩
      exact ⟨⟨m, ⟨hm, hmz.trans_lt hzL⟩, rfl⟩, (passed m).mpr hmz⟩
  have hinj : Function.Injective (fun m : ℤ => (m : ℝ) / L) :=
    fun _ _ h => Int.cast_injective ((div_left_inj' hL₀.ne').mp h)
  rw [cuts, Finset.card_image_of_injective _ hinj, Int.card_Icc]
  change z = _
  omega

/-- Decode a scalar fine-cell trace pointwise from the uniform grid tag trace of
the unwrapped affine phases. No generic-position or avoidance-of-cuts assumption. -/
theorem fineKey_coord_grid_trace {M D k a d : ℕ} (hk : 0 < k) (j : Fin D) :
    (fun i : Fin k => (fineKey M D k (a + i.val * d)).1 j) = fun i : Fin k =>
      (((uniformGrid (4 * k)).filter (· ≤ Int.fract (phase M j a + (i.val : ℝ) * phase M j d))).card : ℤ) - 1 := by
  funext i
  simpa only [fineKey, y, phase_ap, Nat.cast_mul, Nat.cast_ofNat] using
    uniformGrid_floor (L := 4 * k) (by positivity) (phase M j (a + i.val * d))

end E138
