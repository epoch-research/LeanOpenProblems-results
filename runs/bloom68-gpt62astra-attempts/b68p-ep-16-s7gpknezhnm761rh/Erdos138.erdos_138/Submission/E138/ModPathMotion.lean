import Submission.E138.ModPathPeriod

/-! # Coarse returns and original-time rectification

A coarse collision bounds the difference of the two canonical representatives;
we lift that *gap* increment and multiply it by `K / h`. The resulting vector
lifts `K*d`, not `h*K*d`. No division modulo a period is needed. -/

namespace E138.ModPath

/-- One common multiplier for all short gaps. -/
def rectifier (k : ℕ) : ℕ := k.sqrt.factorial

theorem rectifier_pos (k : ℕ) : 0 < rectifier k := Nat.factorial_pos _

theorem dvd_rectifier {h k : ℕ} (hh : 0 < h) (hk : h ≤ k.sqrt) : h ∣ rectifier k :=
  Nat.dvd_factorial hh hk

theorem coprime_rectifier {q k : ℕ} (hp : q.Prime) (hg : k.sqrt < q) :
    q.Coprime (rectifier k) := hp.coprime_factorial_of_lt hg

theorem isUnit_rectifier {q k : ℕ} (hp : q.Prime) (hg : k.sqrt < q) :
    IsUnit (rectifier k : ZMod q) :=
  (ZMod.isUnit_iff_coprime ..).mpr (coprime_rectifier hp hg).symm

/-- The one coarse site address. Periods need not be prime for the motion lemmas. -/
noncomputable def coarseCell {m : ℕ} (q : Fin m → ℕ) (M : ℕ) (y : ℤ) : Fin m → ℤ :=
  fun j => ⌊(M:ℝ) * Int.fract ((y:ℝ) / q j)⌋

/-- Pull back the *same* site map to a k-term AP. -/
noncomputable def coarseWord {m : ℕ} (q : Fin m → ℕ) (k M : ℕ) (x d : ℤ) : Fin k → Fin m → ℤ :=
  fun i => coarseCell q M (x + (i.val:ℤ)*d)

theorem floor_mul_fract {M : ℕ} (hM : 0 < M) (t : ℝ) :
    ⌊(M:ℝ)*Int.fract t⌋ = ⌊(M:ℝ)*t⌋ % (M:ℤ) := by
  have he : (M:ℝ)*t = (M:ℝ)*Int.fract t + ((⌊t⌋ * (M:ℤ) : ℤ):ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [he, Int.floor_add_intCast, Int.add_mul_emod_self_right]
  symm
  apply Int.emod_eq_of_lt (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)))
  apply Int.floor_lt.mpr
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one t) (show 0 < (M:ℝ) by exact_mod_cast hM)

/-- Exact bridge to the input of the coarse counting/mask theorems. -/
theorem coarseWord_eq_cellWord {m k M : ℕ} (q : Fin m → ℕ) (hM : 0 < M) (x d : ℤ) :
    coarseWord q k M x d = cellWord k M (fun j => (M:ℝ)*x / q j) (fun j => (M:ℝ)*d / q j) := by
  funext i j
  unfold coarseWord coarseCell cellWord
  rw [floor_mul_fract hM]
  push_cast
  congr 2
  ring

/-- The scaled difference is strictly less than one cell width. In particular
this also handles ties on a bin wall in the half-open convention. -/
theorem residue_sub_lt_of_coarseCell_eq {m M : ℕ} {q : Fin m → ℕ} {x y : ℤ}
    (hq : ∀ j, 0 < q j) (heq : coarseCell q M x = coarseCell q M y) (j : Fin m) :
    (M:ℤ) * |y % (q j:ℤ) - x % (q j:ℤ)| < (q j:ℤ) := by
  have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun heq.symm j)
  change |(M:ℝ)*Int.fract ((y:ℝ)/q j) - M*Int.fract ((x:ℝ)/q j)| < 1 at h
  rw [Int.fract_div_intCast_eq_div_intCast_mod, Int.fract_div_intCast_eq_div_intCast_mod,
      ← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),
      abs_of_nonneg (Nat.cast_nonneg (q j) : (0:ℝ) ≤ q j), ← mul_div_assoc,
      div_lt_one (by exact_mod_cast hq j)] at h
  exact_mod_cast h

/-- `e` is a signed lift in the original (unit-slot) time variable. -/
def IsLift {m : ℕ} (q : Fin m → ℕ) (v : ℤ) (e : Fin m → ℤ) : Prop :=
  ∀ j, e j ≡ v [ZMOD (q j:ℤ)]

/-- Coordinatewise bound for the normalized signed speed. -/
def SpeedLE {m : ℕ} (q : Fin m → ℕ) (e : Fin m → ℤ) (δ : ℝ) : Prop :=
  ∀ j, |(e j : ℝ)| / (q j : ℝ) ≤ δ

theorem SpeedLE.mono {m : ℕ} {q : Fin m → ℕ} {e : Fin m → ℤ} {δ δ' : ℝ}
    (h : SpeedLE q e δ) (hle : δ ≤ δ') : SpeedLE q e δ' := fun j => (h j).trans hle

/-- A collision at gap `h ∣ K` rectifies to speed at most `(K/h)/M` on
*every* unit time step. The quotient in the bound is an exact natural quotient. -/
theorem exists_lift_of_gap {m M K h : ℕ} {q : Fin m → ℕ} {x d : ℤ}
    (hq : ∀ j, 0 < q j) (hM : 0 < M) (hh : 0 < h) (hdiv : h ∣ K)
    (heq : coarseCell q M x = coarseCell q M (x+(h:ℤ)*d)) :
    ∃ e : Fin m → ℤ, IsLift q ((K:ℤ)*d) e ∧ SpeedLE q e (((K/h : ℕ):ℝ) / M) := by
  obtain ⟨c, rfl⟩ := hdiv
  rw [Nat.mul_div_cancel_left c hh]
  let r (j : Fin m) := (x+(h:ℤ)*d) % (q j:ℤ) - x % (q j:ℤ)
  refine ⟨fun j => (c:ℤ)*r j, fun j => ?_, fun j => ?_⟩
  · have hr : r j ≡ (h:ℤ)*d [ZMOD (q j:ℤ)] := by
      simpa [r] using (Int.mod_modEq (x+(h:ℤ)*d) (q j:ℤ)).sub (Int.mod_modEq x (q j:ℤ))
    convert hr.mul_left c using 1; push_cast; ring
  · have hr : (M:ℤ)*|r j| < (q j:ℤ) := residue_sub_lt_of_coarseCell_eq hq heq j
    have hr' : (M:ℝ)*|(r j:ℝ)| ≤ (q j:ℝ) := by exact_mod_cast hr.le
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
    apply (div_le_div_iff₀ (show 0 < (q j:ℝ) by exact_mod_cast hq j)
      (show 0 < (M:ℝ) by exact_mod_cast hM)).mpr
    calc _ = (c:ℝ)*((M:ℝ)*|(r j:ℝ)|) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg c)

/-- Short repeat at any pair of slots, as exposed by `Common.NoShort`. -/
theorem exists_lift_of_not_noShort {m k M : ℕ} {q : Fin m → ℕ} {x d : ℤ}
    (hq : ∀ j, 0 < q j) (hM : 0 < M)
    (hret : ¬ NoShort k.sqrt (coarseWord q k M x d)) :
    ∃ e : Fin m → ℤ, IsLift q ((rectifier k:ℤ)*d) e ∧ SpeedLE q e ((rectifier k:ℝ)/M) := by
  unfold NoShort at hret
  push Not at hret
  obtain ⟨i, l, hil, hgap, he⟩ := hret
  let h := l.val - i.val
  have hh : 0 < h := Nat.sub_pos_of_lt hil
  have he' : coarseCell q M (x+i.val*d) = coarseCell q M (x+i.val*d+(h:ℤ)*d) := by
    have ht : (l.val:ℤ) = (i.val:ℤ)+(h:ℤ) := by dsimp [h]; omega
    change coarseCell q M (x+i.val*d) = coarseCell q M (x+l.val*d) at he
    simpa only [ht, add_mul, add_assoc] using he
  obtain ⟨e, hc, hs⟩ := exists_lift_of_gap hq hM hh (dvd_rectifier (k := k) hh (by dsimp [h]; omega)) he'
  exact ⟨e, hc, hs.mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.div_le_self (rectifier k) h)
    (Nat.cast_nonneg M))⟩

/-- Replacing the actual time-one increment by *any* congruent signed lift is
valid at all times (including negative integer times). -/
theorem digit_ap {q : ℕ} {K x d e : ℤ} (he : e ≡ K*d [ZMOD (q:ℤ)]) (i : ℤ) :
    digit q K (x+i*d) = (digit q K x + i*e) % (q:ℤ) := by
  change (K*(x+i*d)) % _ = _
  rw [show K*(x+i*d) = K*x+i*(K*d) by ring]
  exact ((Int.mod_modEq (K*x) (q:ℤ)).add (he.mul_left i)).symm

end E138.ModPath
