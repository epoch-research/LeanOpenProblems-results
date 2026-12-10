import Submission.Proof.Amp29
import Submission.Proof.Dyad27

/-! # Amplitudes and scalar payment on an actual occupied rectangle

Use the *same* pair-of-pairs witnessing `active` to pay the frozen factors and
both varying banks.  No bound on the entire ambient tag palette is required.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Cell4
open Finset HostFreeze29 Dyad27 Volume27 Amp29 Real
noncomputable section

/-- The first varying coordinate is the first-arm tag in high mode, its cofactor in low mode. -/
def ampLeftBank (C : Palette) (D : Arm) (R : ℕ) (b : Rect) (large : Bool) : Finset ℕ :=
  let z := shell b
  if large then tagBank C D z.j z.K else restBank C D z.j z.K (z.X R)

/-- The other varying coordinate is a cofactor: first arm in high mode, second arm in low mode. -/
def ampRightBank (C : Palette) (D D' : Arm) (R : ℕ) (b : Rect) (large : Bool) : Finset ℕ :=
  let z := shell b
  if large then restBank C D z.j z.K (z.X R) else restBank C D' z.k z.K (z.X R)

variable {C : Palette} {D D' : Arm} {R : ℕ} {b : Rect} {large : Bool} {d c ε Y : ℝ}
local notation "zᵦ" => shell b
local notation "φ₂" => ((Nat.totient (Shell.j zᵦ) : ℝ) * (Nat.totient (Shell.k zᵦ) : ℝ))

/-- Exact finite maxima (with Amp29's sentinel 1), at the actual four frozen address slots.
Both unary coefficients and both opened-index totients are included; there is no factor 2
outside the logarithmic power, even in the high mode. -/
theorem amp_price (u : Aux d c ε Y) (hR : (R : ℝ) ≤ Y^d)
    (hb : b ∈ active C D D' R zᵦ large)
    (he : (zᵦ).E ∈ offBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R))
    (he' : (zᵦ).E' ∈ offBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R)) :
    |shellPref zᵦ * axisPref b large| * bankB (ampLeftBank C D R b large) *
      bankB (ampRightBank C D D' R b large) ≤ (log Y)^ε / (φ₂) := by
  obtain ⟨x, hx, ea⟩ := active_witness hb
  obtain ⟨hl, hr⟩ := mem_product.mp hx
  have kl := Amp29.keys_iff.mpr ⟨he, hl⟩
  have kr := Amp29.keys_iff.mpr ⟨he', hr⟩
  obtain ⟨hK,hX⟩ := span_from_R (R := R) kl hR
  have h := (u.occupied (g := (zᵦ).g) (r := (zᵦ).r) hK hX kl kr).2
  cases large with
  | true =>
    have ef : b.a 5 = x.2.1 := congrArg (fun w : Rect ↦ w.a 5) ea.symm
    have et : b.a 6 = x.2.2 := congrArg (fun w : Rect ↦ w.a 6) ea.symm
    simpa only [ampLeftBank, ampRightBank, shellPref, axisPref, if_true, ef, et,
      High.Pref, High.A, High.B, frozenPref_eq, Shell.X, Shell.K] using h.2
  | false =>
    have ep : b.a 4 = x.1.1 := congrArg (fun w : Rect ↦ w.a 4) ea.symm
    have ef : b.a 5 = x.2.1 := congrArg (fun w : Rect ↦ w.a 5) ea.symm
    simpa only [ampLeftBank, ampRightBank, shellPref, axisPref, Bool.false_eq_true, if_false, ep, ef,
      Low.Pref, Low.B, frozenPref_eq, Shell.X, Shell.K] using h.1

/-- Literal one-log choice for both branches.  The witnesses are exactly `bankB` of the two
finite banks displayed in the conclusion. -/
theorem amps (u : Aux d c 1 Y) (hR : (R : ℝ) ≤ Y^d)
    (hb : b ∈ active C D D' R zᵦ large)
    (he : (zᵦ).E ∈ offBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R))
    (he' : (zᵦ).E' ∈ offBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R)) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ (∀ m ∈ ampLeftBank C D R b large, |weight m| ≤ U) ∧
      (∀ n ∈ ampRightBank C D D' R b large, |weight n| ≤ V) ∧
      |shellPref zᵦ * axisPref b large| * U * V ≤ log Y / (φ₂) := by
  refine ⟨bankB _, bankB _, zero_le_one.trans (bankB_one _), zero_le_one.trans (bankB_one _),
    fun _ h ↦ bankB_mem h, fun _ h ↦ bankB_mem h, ?_⟩
  simpa only [Real.rpow_one] using amp_price u hR hb he he'

/-- High: the varying first-arm tag and first-arm cofactor, for `high_sheet`. -/
theorem high_amp (u : Aux d c 1 Y) (hR : (R : ℝ) ≤ Y^d)
    (hb : b ∈ active C D D' R zᵦ true)
    (he : (zᵦ).E ∈ offBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R))
    (he' : (zᵦ).E' ∈ offBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R)) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ (∀ m ∈ tagBank C D (zᵦ).j (zᵦ).K, |weight m| ≤ U) ∧
      (∀ n ∈ restBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R), |weight n| ≤ V) ∧
      |shellPref zᵦ * axisPref b true| * U * V ≤ log Y / (φ₂) :=
  amps u hR hb he he'

/-- Low: the two different arms' cofactor banks, for `low_sheet`. -/
theorem low_amp (u : Aux d c 1 Y) (hR : (R : ℝ) ≤ Y^d)
    (hb : b ∈ active C D D' R zᵦ false)
    (he : (zᵦ).E ∈ offBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R))
    (he' : (zᵦ).E' ∈ offBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R)) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      (∀ m ∈ restBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R), |weight m| ≤ U) ∧
      (∀ n ∈ restBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R), |weight n| ≤ V) ∧
      |shellPref zᵦ * axisPref b false| * U * V ≤ log Y / (φ₂) :=
  amps u hR hb he he'

variable {mode : Shell → Bool} {F : ℕ → ℝ} {U V fee : ℝ}

/-- Multiply the actual cell estimate by its actual signed prefactor, at the selected
orientation. No division by a possibly vanishing prefactor or weight bound. -/
theorem bill_of_cell (hm : mode zᵦ = large) (hlog : 0 ≤ log Y) (hfee : 0 ≤ fee)
    (hp : |shellPref zᵦ * axisPref b large| * U * V ≤ log Y / (φ₂))
    (hc : |cell C D D' R b large (test C zᵦ F)| ≤ U * V * b.M * b.N * fee) :
    |bill C D D' R mode F b| ≤ (log Y * fee) * b.vol := by
  have hd : log Y / (φ₂) ≤ log Y := by
    rw [← Nat.cast_mul]
    rcases Nat.eq_zero_or_pos ((zᵦ).j.totient * (zᵦ).k.totient) with hz | hz
    · simpa only [hz, Nat.cast_zero, div_zero] using hlog
    · exact div_le_self hlog (Nat.one_le_cast.mpr hz)
  rw [bill, hm, abs_mul, Rect.vol, Nat.cast_mul]
  calc
    _ ≤ |shellPref zᵦ * axisPref b large| * (U * V * b.M * b.N * fee) :=
      mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = (|shellPref zᵦ * axisPref b large| * U * V) * ((b.M:ℝ) * b.N * fee) := by ring
    _ ≤ log Y * ((b.M:ℝ) * b.N * fee) := mul_le_mul_of_nonneg_right (hp.trans hd) (by positivity)
    _ = _ := by ring

end
end Erdos970.Cell4
