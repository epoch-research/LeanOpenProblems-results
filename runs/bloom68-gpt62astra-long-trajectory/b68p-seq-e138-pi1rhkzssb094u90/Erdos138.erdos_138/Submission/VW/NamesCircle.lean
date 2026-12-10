import Submission.VW.NamesLines

/-!
# Circular readout and winding tapes

Normalize both the start and the velocity modulo one. In the lift the integer
part then lies in `[0,k]`. Tests against the translated boundaries `j + θ`
recover the winding number (take `θ = 0`), then every cut on fractional parts.
The same comparisons handle hits exactly on a boundary.
-/

namespace VW

/-- A one-coordinate tape bound with `m` specified boundaries plus the origin. -/
def circleNameBound (k m : ℕ) : ℕ := 2 * (k*(k+1)*(m+1)+1)^2

namespace NameCount

noncomputable section

abbrev UnitPoint := {x : ℝ // 0 ≤ x ∧ x < 1}
abbrev PhasePair := UnitPoint × UnitPoint

def normal (a d : ℝ) : PhasePair :=
  (⟨Int.fract a, Int.fract_nonneg _, Int.fract_lt_one _⟩,
   ⟨Int.fract d, Int.fract_nonneg _, Int.fract_lt_one _⟩)

def sample {k : ℕ} (z : PhasePair) (t : Fin k) : ℝ := (z.1:ℝ) + (t.val:ℝ)*(z.2:ℝ)

theorem fract_normal {k : ℕ} (a d : ℝ) (t : Fin k) :
    Int.fract (a + (t.val:ℝ)*d) = Int.fract (sample (normal a d) t) := by
  have h : a + (t.val:ℝ)*d = sample (normal a d) t + ((⌊a⌋ + (t.val:ℤ)*⌊d⌋ : ℤ) : ℝ) := by
    simp only [sample, normal, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [h, Int.fract_add_intCast]

theorem sample_nonneg {k : ℕ} (z : PhasePair) (t : Fin k) : 0 ≤ sample z t :=
  add_nonneg z.1.property.1 (mul_nonneg (Nat.cast_nonneg _) z.2.property.1)

def wind (k : ℕ) (z : PhasePair) (t : Fin k) : ℕ := ⌊sample z t⌋₊

private lemma wind_lt {k : ℕ} (z : PhasePair) (t : Fin k) : wind k z t < k+1 := by
  apply (Nat.floor_lt (sample_nonneg z t)).mpr
  have hv := mul_le_mul_of_nonneg_left z.2.property.2.le (Nat.cast_nonneg (α := ℝ) t.val)
  have ht : (t.val : ℝ) ≤ k := by exact_mod_cast t.isLt.le
  have hu := z.1.property.2
  simp only [Nat.cast_add, Nat.cast_one, sample]
  linarith

private lemma fract_sample {k : ℕ} (z : PhasePair) (t : Fin k) :
    Int.fract (sample z t) = sample z t - (wind k z t : ℝ) := by
  simp only [Int.fract, wind, ← Int.natCast_floor_eq_floor (sample_nonneg z t), Int.cast_natCast]

private abbrev Test (k : ℕ) (I : Type*) := Fin k × Fin (k+1) × Option I

private def mask {I : Type*} [Fintype I] (k : ℕ) (θ : I → ℝ) (z : PhasePair) :
    Finset (Test k I) :=
  Finset.univ.filter (fun i ↦ (i.2.1.val:ℝ) + i.2.2.elim 0 θ ≤ sample z i.1)

private lemma mask_cover {I : Type*} [Fintype I] (k : ℕ) (θ : I → ℝ) :
    Cover (mask k θ) (circleNameBound k (Fintype.card I)) := by
  have hc := line_cover (fun i : Test k I ↦ (i.2.1.val:ℝ) + i.2.2.elim 0 θ)
    (fun i ↦ (i.1.val:ℝ))
  unfold mask sample
  simpa only [Test, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, circleNameBound,
    Nat.mul_assoc, sample, mask] using hc.pull (fun z : PhasePair ↦ ((z.1:ℝ),(z.2:ℝ)))

private lemma wind_le_of_mask_eq {I : Type*} [Fintype I] {k : ℕ} {θ : I → ℝ} {z z' : PhasePair}
    (h : mask k θ z = mask k θ z') (t : Fin k) : wind k z t ≤ wind k z' t := by
  let j : Fin (k+1) := ⟨wind k z t, wind_lt z t⟩
  have he : (j.val:ℝ) ≤ sample z t ↔ (j.val:ℝ) ≤ sample z' t := by
    simpa [mask] using Finset.ext_iff.mp h (t, j, none)
  exact Nat.le_floor (he.mp (Nat.floor_le (sample_nonneg z t)))

private lemma frac_iff_of_mask_eq {I : Type*} [Fintype I] {k : ℕ} {θ : I → ℝ} {z z' : PhasePair}
    (h : mask k θ z = mask k θ z') (t : Fin k) (i : I) :
    θ i ≤ Int.fract (sample z t) ↔ θ i ≤ Int.fract (sample z' t) := by
  let j : Fin (k+1) := ⟨wind k z t, wind_lt z t⟩
  have he : (wind k z t:ℝ) + θ i ≤ sample z t ↔ (wind k z t:ℝ) + θ i ≤ sample z' t := by
    simpa [mask, j] using Finset.ext_iff.mp h (t, j, some i)
  have hj := (wind_le_of_mask_eq h t).antisymm (wind_le_of_mask_eq h.symm t)
  simpa only [fract_sample, ← hj, le_sub_iff_add_le, add_comm (θ i)] using he

/-- Winding-number tapes for arbitrary normalized parameters, independent of
any uniform-grid resolution. -/
theorem wind_cover (k : ℕ) : Cover (wind k) (circleNameBound k 0) := by
  let θ : Fin 0 → ℝ := fun _ ↦ 0
  have hc : Cover (mask k θ) (circleNameBound k 0) := by simpa using mask_cover k θ
  apply hc.factor
  intro z z' h
  funext t
  exact (wind_le_of_mask_eq h t).antisymm (wind_le_of_mask_eq h.symm t)

private lemma bin_le_of_tests {q : ℕ} (hq : 0 < q) {x y : ℝ}
    (ht : ∀ j : Fin q, (j.val:ℝ)/q ≤ Int.fract x → (j.val:ℝ)/q ≤ Int.fract y) :
    bin q x ≤ bin q y := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₀ := mul_nonneg hq'.le (Int.fract_nonneg x)
  have hj : bin q x < q := (Nat.floor_lt h₀).mpr (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hq')
  let j : Fin q := ⟨bin q x,hj⟩
  have hlo : (j.val:ℝ)/q ≤ Int.fract x :=
    (div_le_iff₀ hq').mpr (by simpa only [j, bin, mul_comm] using Nat.floor_le h₀)
  apply Nat.le_floor
  simpa only [j, mul_comm] using (div_le_iff₀ hq').mp (ht j hlo)

def uniform (k q : ℕ) (z : PhasePair) (t : Fin k) := bin q (sample z t)

def readout (k q : ℕ) (B : Finset ℝ) (z : PhasePair) (t : Fin k) :=
  (uniform k q z t, cut B (sample z t))

/-- The uniform scaled bin and the arbitrary cuts are counted jointly in one
circle coordinate. No restrictions on the real cut points are needed. -/
theorem readout_cover (k q : ℕ) (B : Finset ℝ) (hq : 0 < q) :
    Cover (readout k q B) (circleNameBound k (q+B.card)) := by
  classical
  let θ : Fin q ⊕ ↥B → ℝ := Sum.elim (fun j ↦ (j.val:ℝ)/q) Subtype.val
  have hc : Cover (mask k θ) (circleNameBound k (q+B.card)) := by simpa using mask_cover k θ
  apply hc.factor
  intro z z' h
  funext t
  apply Prod.ext
  · exact (bin_le_of_tests hq (fun j ↦ (frac_iff_of_mask_eq h t (Sum.inl j)).mp)).antisymm
      (bin_le_of_tests hq (fun j ↦ (frac_iff_of_mask_eq h t (Sum.inl j)).mpr))
  · change cut B _ = cut B _
    ext b
    by_cases hb : b ∈ B
    · simpa [cut,hb,θ] using frac_iff_of_mask_eq h t (Sum.inr ⟨b,hb⟩)
    · simp [cut,hb]

theorem uniform_cover (k q : ℕ) (hq : 0 < q) : Cover (uniform k q) (circleNameBound k q) := by
  have hc := readout_cover k q ∅ hq
  simp only [Finset.card_empty, Nat.add_zero] at hc
  exact hc.factor fun _ _ H ↦ funext (fun t ↦ congrArg Prod.fst (congrFun H t))

end

end NameCount
end VW
