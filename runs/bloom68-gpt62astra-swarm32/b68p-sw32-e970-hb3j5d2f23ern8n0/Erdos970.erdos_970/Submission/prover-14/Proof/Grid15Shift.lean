import Submission.Proof.Grid15Energy

/-!
# Recovering the rows of a shifted interval from sampled residues

`row` uses offsets in `Icc 1 M`, so `rowStart` is the first **positive** offset
in the cofactor class (it is `m`, not `0`, when `m ∣ x`). Arithmetic progression
indices in `gridAPCount` start at zero. All formulas allow negative `x` and
arbitrarily many full periods.

`Grid15.repr` reads a cofactor residue and the raw per-axis graphs accepted by
`Grid15Catalog`. On any consistent descriptor its precise integer value is
irrelevant: `repr_dvd_sub` recovers the shift modulo every **valid** cell's
step. `shiftScore_repr` transfers all trial scores; `shiftScore_repr_true`
recovers the box discrepancy only when evaluated at the actual label. The
last section gives a literal masked caller, including the weight hypotheses
used by the separate energy estimate.
-/

namespace Grid15

open Finset

/-- Count offsets whose shifted value is divisible by the modulus. -/
def row (m : ℕ) (x : ℤ) (M : ℕ) : ℕ :=
  ((Icc 1 M).filter fun n : ℕ => (m : ℤ) ∣ x + n).card

/-- For positive `m`, the least positive offset `b` for which `m ∣ x+b`. -/
def rowStart (m : ℕ) (x : ℤ) : ℕ := m - (x % (m : ℤ)).toNat

/-- Number of terms of the cofactor progression in the interval. -/
def rowLength (m : ℕ) (x : ℤ) (M : ℕ) : ℕ := (M + (x % (m : ℤ)).toNat) / m

private theorem residue_lt (x : ℤ) {m : ℕ} (hm : 0 < m) : (x % (m : ℤ)).toNat < m := by
  have h : 0 < (m : ℤ) := by exact_mod_cast hm
  exact (Int.toNat_lt (Int.emod_nonneg x h.ne')).2 (Int.emod_lt_of_pos x h)

private theorem dvd_row_iff (x : ℤ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (m : ℤ) ∣ x + n ↔ m ∣ (x % (m : ℤ)).toNat + n := by
  have h : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : x ≡ ((x % (m : ℤ)).toNat : ℤ) [ZMOD m] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x h)]
    exact (Int.mod_modEq x m).symm
  simpa only [← Nat.cast_add, Int.natCast_dvd_natCast] using (hx.add_right (n : ℤ)).dvd_iff

/-- Reindex the cofactor hits by `k ↦ b + m*k`, with any extra offset test. -/
private theorem card_row_filter (x : ℤ) (M : ℕ) {m : ℕ} (hm : 0 < m)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Icc 1 M).filter (fun n : ℕ => (m : ℤ) ∣ x + n ∧ P n)).card =
      ((range (rowLength m x M)).filter (fun k => P (rowStart m x + m*k))).card := by
  let r := (x % (m : ℤ)).toNat
  let b := rowStart m x
  have hr : r < m := residue_lt x hm
  have hb : b + r = m := Nat.sub_add_cancel hr.le
  have hbpos : 0 < b := Nat.sub_pos_of_lt hr
  have hlen (k : ℕ) : k < rowLength m x M ↔ b + m*k ≤ M := by
    change k < (M + r) / m ↔ _
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hm, Nat.succ_mul, Nat.mul_comm k m]
    omega
  symm
  apply card_bij (fun k _ => b + m*k)
  · intro k hk
    obtain ⟨hk, hP⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (hlen k).mp (mem_range.mp hk)⟩,
      (dvd_row_iff x _ hm).mpr ?_, hP⟩
    exact ⟨k+1, by change r + (b + m*k) = m*(k+1); rw [Nat.mul_succ]; omega⟩
  · intro k hk l hl heq
    exact Nat.mul_left_cancel hm (Nat.add_left_cancel heq)
  · intro n hn
    obtain ⟨hn, hd, hP⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    obtain ⟨q, hq⟩ := (dvd_row_iff x n hm).mp hd
    change r + n = m*q at hq
    cases q with
    | zero => simp only [Nat.mul_zero] at hq; omega
    | succ k =>
      rw [Nat.mul_succ] at hq
      have he : b + m*k = n := by omega
      refine ⟨k, mem_filter.mpr ⟨mem_range.mpr ((hlen k).mpr (he ▸ hn₂)), ?_⟩, he⟩
      exact he ▸ hP

/-- Exact quotient formula, for every interval length including zero. -/
theorem row_eq_rowLength (x : ℤ) (M : ℕ) {m : ℕ} (hm : 0 < m) :
    row m x M = rowLength m x M := by
  simpa [row] using card_row_filter x M hm (fun _ => True)

/-- A prospective target residue tests the **offset** of each cofactor hit. -/
theorem row_class_eq_gridAPCount (x : ℤ) (M : ℕ) {m s : ℕ} (hm : 0 < m) (a : ZMod s) :
    ((Icc 1 M).filter (fun n : ℕ => (m : ℤ) ∣ x + n ∧ (n : ZMod s) = a)).card =
      gridAPCount m (rowStart m x : ZMod s) (rowLength m x M) a := by
  simpa only [gridAPCount, Nat.cast_add, Nat.cast_mul] using
    card_row_filter x M hm fun n => (n : ZMod s) = a

/-- At the genuine label `-x`, adding a coprime target modulus gives precisely
this AP count. The result does not require the target to be prime. -/
theorem row_mul_eq_gridAPCount (x : ℤ) (M : ℕ) {s m : ℕ} (hm : 0 < m) (hc : s.Coprime m) :
    row (s*m) x M = gridAPCount m (rowStart m x : ZMod s) (rowLength m x M) (-(x : ZMod s)) := by
  rw [← row_class_eq_gridAPCount x M hm]
  apply congrArg Finset.card
  apply filter_congr
  intro n _
  have hs : (n : ZMod s) = -(x : ZMod s) ↔ (s : ℤ) ∣ x + n := by
    rw [eq_neg_iff_add_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,
      Int.cast_natCast, add_comm]
  rw [hs, Nat.cast_mul]
  exact ⟨fun h => ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩,
    fun h => hc.isCoprime.mul_dvd h.2 h.1⟩

/-- Uniform real discrepancy from the interval-length main term. -/
theorem row_abs_sub_le_one (x : ℤ) (M : ℕ) {m : ℕ} (hm : 0 < m) :
    |(row m x M : ℝ) - (M : ℝ)/m| ≤ 1 := by
  rw [row_eq_rowLength x M hm, abs_le]
  let r := (x % (m : ℤ)).toNat
  let e := (M + r) % m
  have hr : r < m := residue_lt x hm
  have he : e < m := Nat.mod_lt _ hm
  have h : (m : ℝ) * (rowLength m x M : ℝ) + (e : ℝ) = (M : ℝ) + r := by
    exact_mod_cast Nat.div_add_mod (M + r) m
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr' : (r : ℝ) ≤ m := by exact_mod_cast hr.le
  have he' : (e : ℝ) ≤ m := by exact_mod_cast he.le
  constructor
  · have h₁ : (M : ℝ)/m ≤ (rowLength m x M : ℝ) + 1 := (div_le_iff₀ hp).2
      (by nlinarith only [h, he', Nat.cast_nonneg (α := ℝ) r])
    linarith only [h₁]
  · have h₂ : (rowLength m x M : ℝ) - 1 ≤ (M : ℝ)/m := (le_div_iff₀ hp).2
      (by nlinarith only [h, hr', Nat.cast_nonneg (α := ℝ) e])
    linarith only [h₂]

/-- Cost of centering by the cofactor count, before applying any signed weight. -/
theorem row_center_abs_sub_le (x : ℤ) (M : ℕ) {m s : ℕ} (hm : 0 < m) :
    |(row m x M : ℝ) / s - (M : ℝ) / ((s : ℝ) * m)| ≤ 1 / (s : ℝ) := by
  rw [mul_comm (s : ℝ), ← div_div, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)]
  exact div_le_div_of_nonneg_right (row_abs_sub_le_one x M hm) (Nat.cast_nonneg s)

/-- The two progression parameters depend only on the shift modulo its step. -/
theorem rowStart_eq_of_dvd_sub {m : ℕ} {x y : ℤ} (h : (m : ℤ) ∣ x - y) :
    rowStart m x = rowStart m y := by
  simp only [rowStart, (Int.modEq_iff_dvd.mpr h).symm.eq]

theorem rowLength_eq_of_dvd_sub (M : ℕ) {m : ℕ} {x y : ℤ} (h : (m : ℤ) ∣ x - y) :
    rowLength m x M = rowLength m y M := by
  simp only [rowLength, (Int.modEq_iff_dvd.mpr h).symm.eq]

section Descriptor

variable {ι : Type*}

/-- The projection of the raw sampled `(modulus, residue)` graphs. -/
def residueAxes (D : ι → Finset (ℕ × ℕ)) (i : ι) : Finset ℕ := (D i).image Prod.fst

@[simp] theorem mem_residueAxes {D : ι → Finset (ℕ × ℕ)} {i : ι} {p : ℕ} :
    p ∈ residueAxes D i ↔ ∃ a, (p, a) ∈ D i := by
  constructor
  · intro hp
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_image.mp hp
    exact ⟨a, hqa⟩
  · rintro ⟨a, ha⟩
    exact mem_image.mpr ⟨(p, a), ha, rfl⟩

/-- A shift satisfies the tag residue and **only the stored congruences**. -/
def Stored (j u : ℕ) (D : ι → Finset (ℕ × ℕ)) (x : ℤ) : Prop :=
  ((x : ZMod j) = (u : ZMod j)) ∧
    ∀ i (q : ℕ × ℕ), q ∈ D i → (x : ZMod q.1) = (q.2 : ZMod q.1)

/-- A fixed decoder on descriptors: any simultaneous lift if there is one,
zero on inconsistent descriptors. No true shift or target residue is an input. -/
noncomputable def repr (j u : ℕ) (D : ι → Finset (ℕ × ℕ)) : ℤ := open Classical in
  if h : ∃ y, Stored j u D y then h.choose else 0

variable {j u : ℕ} {D : ι → Finset (ℕ × ℕ)} {x : ℤ}

/-- Canonical natural representatives can be read straight from an honest graph. -/
theorem stored_of_vals (hj : 0 < j) (hu : u = (x : ZMod j).val)
    (hD : ∀ i (q : ℕ × ℕ), q ∈ D i → 0 < q.1 ∧ q.2 = (x : ZMod q.1).val) :
    Stored j u D x := by
  let : NeZero j := ⟨hj.ne'⟩
  refine ⟨hu ▸ (ZMod.natCast_zmod_val _).symm, ?_⟩
  intro i q hq
  obtain ⟨hp, ha⟩ := hD i q hq
  let : NeZero q.1 := ⟨hp.ne'⟩
  rw [ha, ZMod.natCast_zmod_val]

/-- Existence of the *true* shift makes the descriptor consistent; no CRT
existence assertion about arbitrary lists with repeated moduli is needed. -/
theorem repr_stored (hx : Stored j u D x) : Stored j u D (Grid15.repr j u D) := by
  classical
  have h : ∃ y, Stored j u D y := ⟨x, hx⟩
  rw [Grid15.repr, dif_pos h]
  exact h.choose_spec

/-- Validity concerns the selected tuple, not the whole box. Other cells may
contain collisions, composites, or a prime dividing the cofactor. -/
def ValidTuple (j : ℕ) (t : ι → ℕ) : Prop :=
  Function.Injective t ∧ (∀ i, (t i).Prime) ∧ ∀ i, (t i).Coprime j

variable [Fintype ι]

/-- The cofactor step of a numerical tuple. -/
def shiftStep (j : ℕ) (t : ι → ℕ) : ℕ := j * ∏ i, t i

theorem ValidTuple.shiftStep_pos {t : ι → ℕ} (hv : ValidTuple j t) (hj : 0 < j) :
    0 < shiftStep j t := Nat.mul_pos hj (prod_pos fun i _ => (hv.2.1 i).pos)

variable [DecidableEq ι]

/-- On a valid sampled tuple, all the distinct prime factors and the disjoint
cofactor divide the difference. The other cells or axes need not be disjoint. -/
theorem repr_dvd_sub {t : ι → ℕ} (hx : Stored j u D x)
    (ht : t ∈ Fintype.piFinset (residueAxes D)) (hv : ValidTuple j t) :
    (shiftStep j t : ℤ) ∣ x - Grid15.repr j u D := by
  obtain ⟨hinj, hp, hc⟩ := hv
  have hy := repr_stored hx
  have hjd : (j : ℤ) ∣ x - Grid15.repr j u D :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ j).mp (hy.1.trans hx.1.symm)
  have htd (i : ι) : (t i : ℤ) ∣ x - Grid15.repr j u D := by
    obtain ⟨a, hpa⟩ := mem_residueAxes.mp (Fintype.mem_piFinset.mp ht i)
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (t i)).mp
      ((hy.2 i _ hpa).trans (hx.2 i _ hpa).symm)
  rw [shiftStep, Nat.cast_mul, Nat.cast_prod]
  refine (IsCoprime.prod_right (fun i _ => (hc i).symm.isCoprime)).mul_dvd hjd ?_
  exact Fintype.prod_dvd_of_coprime (fun i k hik =>
    ((Nat.coprime_primes (hp i) (hp k)).mpr (hinj.ne hik)).isCoprime) htd

/-- Literal `gridScore` over all sampled tuples, invalid cells included with
weight zero. A decoder evaluates this with `y := Grid15.repr j u D`. -/
noncomputable def shiftScore (G : ι → Finset ℕ) (j M s : ℕ) (w : (ι → ℕ) → ℝ)
    (y : ℤ) (a : ZMod s) : ℝ :=
  gridScore (I := ↥(Fintype.piFinset G)) s (fun t => shiftStep j t.val)
    (fun t => (rowStart (shiftStep j t.val) y : ZMod s))
    (fun t => rowLength (shiftStep j t.val) y M) (fun t => w t.val) a

/-- The finset-sum presentation used by the box sampler. -/
theorem shiftScore_eq_sum (G : ι → Finset ℕ) (j M s : ℕ) (w : (ι → ℕ) → ℝ)
    (y : ℤ) (a : ZMod s) :
    shiftScore G j M s w y a = ∑ t ∈ Fintype.piFinset G, w t *
      ((gridAPCount (shiftStep j t) (rowStart (shiftStep j t) y : ZMod s)
        (rowLength (shiftStep j t) y M) a : ℝ) - (rowLength (shiftStep j t) y M : ℝ)/s) := by
  rw [← sum_coe_sort (Fintype.piFinset G)]
  rfl

/-- **All** trial scores, not just the one tested at the genuine target class,
are determined by the stored residues. Nothing is required of zero-weight rows. -/
theorem shiftScore_repr (M s : ℕ) (w : (ι → ℕ) → ℝ) (a : ZMod s) (hx : Stored j u D x)
    (hw : ∀ t ∈ Fintype.piFinset (residueAxes D), w t ≠ 0 → ValidTuple j t) :
    shiftScore (residueAxes D) j M s w (Grid15.repr j u D) a =
      shiftScore (residueAxes D) j M s w x a := by
  rw [shiftScore_eq_sum, shiftScore_eq_sum]
  apply sum_congr rfl
  intro t ht
  by_cases h0 : w t = 0
  · simp only [h0, zero_mul]
  · have hd := repr_dvd_sub hx ht (hw t ht h0)
    rw [rowStart_eq_of_dvd_sub hd, rowLength_eq_of_dvd_sub M hd]

/-- The signed, centered row discrepancy on the sampled box is exactly the
representative-based score evaluated at `-x` (not at minus the representative). -/
theorem shiftScore_repr_true (M s : ℕ) (w : (ι → ℕ) → ℝ) (hj : 0 < j) (hx : Stored j u D x)
    (hw : ∀ t ∈ Fintype.piFinset (residueAxes D), w t ≠ 0 →
      ValidTuple j t ∧ s.Coprime (shiftStep j t)) :
    shiftScore (residueAxes D) j M s w (Grid15.repr j u D) (-(x : ZMod s)) =
      ∑ t ∈ Fintype.piFinset (residueAxes D), w t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ)/s) := by
  rw [shiftScore_repr M s w _ hx (fun t ht h0 => (hw t ht h0).1), shiftScore_eq_sum]
  apply sum_congr rfl
  intro t ht
  by_cases h0 : w t = 0
  · simp only [h0, zero_mul]
  · obtain ⟨hv, hc⟩ := hw t ht h0
    have hm := hv.shiftStep_pos hj
    rw [row_mul_eq_gridAPCount x M hm hc, row_eq_rowLength x M hm]

end Descriptor

section MaskedCaller

variable {ι : Type*} [Fintype ι]

/-- For a prime target, drop repeated/composite axis entries, primes dividing
`j`, and any cell on which the target divides the step. Leave the sign and
fractional magnitude of an arbitrary numerical weight unchanged elsewhere. -/
noncomputable def maskWeight (j s : ℕ) (V : ℕ → (ι → ℕ) → ℝ) (t : ι → ℕ) : ℝ :=
  open Classical in if ValidTuple j t ∧ s.Coprime (shiftStep j t) then V s t else 0

theorem maskWeight_support {j s : ℕ} {V : ℕ → (ι → ℕ) → ℝ} {t : ι → ℕ}
    (h : maskWeight j s V t ≠ 0) : ValidTuple j t ∧ s.Coprime (shiftStep j t) := by
  classical
  by_contra hbad
  exact h (if_neg hbad)

theorem maskWeight_abs_le_one (j s : ℕ) (V : ℕ → (ι → ℕ) → ℝ) (t : ι → ℕ)
    (hV : |V s t| ≤ 1) : |maskWeight j s V t| ≤ 1 := by
  classical
  unfold maskWeight
  split_ifs
  · exact hV
  · norm_num

theorem maskWeight_eq_zero_of_dvd {j s : ℕ} (hs : s.Prime) (V : ℕ → (ι → ℕ) → ℝ) {t : ι → ℕ}
    (hd : s ∣ shiftStep j t) : maskWeight j s V t = 0 := by
  classical simp [maskWeight, hs.coprime_iff_not_dvd, hd]

/-- Exact caller with a signed mask: the decoder reads only `j`, `u`, `D`,
`M` and the fixed numerical weights. On the right invalid rows contribute
zero, without any change of indexing from the sampled box. -/
theorem shiftScore_masked_true [DecidableEq ι] {j u : ℕ} {D : ι → Finset (ℕ × ℕ)} {x : ℤ}
    (M s : ℕ) (V : ℕ → (ι → ℕ) → ℝ) (hj : 0 < j) (hx : Stored j u D x) :
    shiftScore (residueAxes D) j M s (maskWeight j s V) (Grid15.repr j u D) (-(x : ZMod s)) =
      ∑ t ∈ Fintype.piFinset (residueAxes D), maskWeight j s V t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ)/s) :=
  shiftScore_repr_true M s _ hj hx fun _ _ h => maskWeight_support h

end MaskedCaller

end Grid15
