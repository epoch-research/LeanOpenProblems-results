import Submission.QuadData
import Submission.Fibers
import Submission.SketchCount

/-! # Finite digit rows and squared radii on a progression -/

namespace E138

/-- The residues of the `r` digits, least significant first. -/
abbrev RowType (k r : ℕ) := Fin r → Fin (4 * k + 1)

def rowAt (k r b x : ℕ) : RowType k r :=
  fun i => Fin.ofNat _ (x / b ^ i.val % b)

theorem rowAt_val (k r b x : ℕ) (i : Fin r) :
    (rowAt k r b x i).val = x / b ^ i.val % b % (4 * k + 1) := rfl

/-- Squared radius of the actual digits, not their residues modulo `4*k+1`. -/
def radAt (r b x : ℕ) : Fin (r * b ^ 2 + 1) :=
  Fin.ofNat _ (∑ i : Fin r, (x / b ^ i.val % b) ^ 2)

/-- The radius fits in its `Fin` type without reduction for a digit base. -/
theorem radAt_val {r b x : ℕ} (hb : 2 ≤ b) :
    (radAt r b x).val = ∑ i : Fin r, (x / b ^ i.val % b) ^ 2 := by
  apply Nat.mod_eq_of_lt
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _i : Fin r, b ^ 2 := Finset.sum_le_sum fun i _ =>
      Nat.pow_le_pow_left (Nat.mod_lt (x / b ^ i.val) (by omega : 0 < b)).le 2
    _ = r * b ^ 2 := by simp

/-- The sketch cover with each natural-valued word read as a word of finite rows. -/
noncomputable def rowSet (k r : ℕ) : Finset (Fin k → RowType k r) :=
  (E138Sketch.wordCover k r (4 * k + 1)).image
    (fun u t i => Fin.ofNat (4 * k + 1) (u t i))

theorem rowSet_card_le (k r : ℕ) : (rowSet k r).card ≤ (k + 2) ^ (9 * r) := calc
  _ ≤ (E138Sketch.wordCover k r (4 * k + 1)).card := Finset.card_image_le
  _ ≤ _ := E138Sketch.wordCover_card_le_poly (by nlinarith)

theorem rowAt_mem_rowSet {k r b : ℕ} (a d : ℕ) (hdiv : 4 * k + 1 ∣ b) :
    (fun t : Fin k => rowAt k r b (a + t.val * d)) ∈ rowSet k r := by
  refine Finset.mem_image.mpr ⟨_, E138Sketch.digitWord_mem_wordCover a d (Nat.succ_pos _) hdiv, ?_⟩
  funext t i
  exact Fin.ext (Nat.mod_mod _ _)

/-- On every repeated digit row, the true radius is quadratic in the local index.
The leading coefficient is common to all these rows and lies in `[1, r*b^2]`. -/
theorem exists_quadRows {k r b a d : ℕ} (hk : 2 ≤ k) (hr : 0 < r) (hb : 2 ≤ b)
    (hdiv : 4 * k + 1 ∣ b) (hd : 0 < d) (htop : a + (k - 1) * d < b ^ r) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ r * b ^ 2 ∧
      QuadRows (w := fun t : Fin k => rowAt k r b (a + t.val * d))
        (q := fun t => radAt r b (a + t.val * d)) H := by
  let A : E138Fibers.AP k r := {
    a := a
    d := d
    b := b
    P := (4 * k + 1 : ℕ)
    ha := fun _ => Int.natCast_nonneg _
    hd := by exact_mod_cast hd
    hb := by exact_mod_cast hb
    hP := by omega
    dvd_base := Int.natCast_dvd_natCast.mpr hdiv
    top := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one, Nat.cast_pow] using (Int.ofNat_lt.mpr htop) }
  let w (t : Fin k) := rowAt k r b (a + t.val * d)
  let q (t : Fin k) := radAt r b (a + t.val * d)
  change ∃ H : ℕ, 1 ≤ H ∧ H ≤ r * b ^ 2 ∧ QuadRows w q H
  -- The integer geometry uses exactly the same digits, residues, and squared radii.
  have hy (t : Fin k) (i : Fin r) :
      A.y t i = (((a + t.val * d) / b ^ i.val % b : ℕ) : ℤ) := by
    change ((a : ℤ) + (t.val : ℤ) * d) / (b : ℤ) ^ i.val % b = _
    simp only [Int.natCast_emod, Int.natCast_ediv, Nat.cast_pow, Nat.cast_add, Nat.cast_mul]
  let intRow (z : RowType k r) (i : Fin r) : ℤ := (z i).val
  have hinj : Function.Injective intRow := by
    intro z z' he
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun he i))
  have hF (t : Fin k) : A.F t = intRow (w t) := by
    funext i
    exact congrArg (· % A.P) (hy t i)
  have hQ (t : Fin k) : ((q t).val : ℤ) = A.Q t := by
    simp only [q, radAt_val hb, E138Fibers.AP.Q, hy, Nat.cast_sum, Nat.cast_pow]
  have hfiber (z : RowType k r) : fiber w z = A.fiber (intRow z) := by
    ext t
    rw [mem_fiber, A.mem_fiber, hF, hinj.eq_iff]
  let mkRow (z : RowType k r) (hz : 2 ≤ freq w z) : E138Fibers.Row A :=
    ⟨intRow z, by simpa only [freq, hfiber z] using hz⟩
  by_cases hrep : ∃ z, 2 ≤ freq w z
  · obtain ⟨z₀, h₀⟩ := hrep
    let S := mkRow z₀ h₀
    have hH : (S.C.toNat : ℤ) = S.C := Int.toNat_of_nonneg S.first.C_pos.le
    refine ⟨S.C.toNat, Int.toNat_le_toNat S.first.C_bounds.1, ?_, ?_⟩
    · exact_mod_cast (hH.trans_le S.first.C_bounds.2 : (S.C.toNat : ℤ) ≤ (r : ℤ) * (b : ℤ) ^ 2)
    · intro z hz
      let R := mkRow z hz
      refine ⟨A.Q R.t0, R.linear, ?_⟩
      -- Both local indices enumerate the same finset in increasing order.
      change ∀ j : Fin (fiber w z).card, ((q ((fiber w z).orderEmbOfFin rfl j)).val : ℤ) =
        (S.C.toNat : ℤ) * (j.val : ℤ) ^ 2 + R.linear * j.val + A.Q R.t0
      rw [hfiber z]
      intro j
      rw [hQ, hH, ← R.C_eq S]
      exact R.Q_eq j
  · refine ⟨1, le_rfl, Nat.mul_pos hr (pow_pos (by omega : 0 < b) 2), ?_⟩
    exact fun z hz => (hrep ⟨z, hz⟩).elim

end E138
