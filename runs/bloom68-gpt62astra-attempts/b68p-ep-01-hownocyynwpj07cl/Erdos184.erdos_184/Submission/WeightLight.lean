import Submission.WeightPotential

/-! A light cycle forces a dense deletion. The factor six in the weight is
chosen to match the factor six in `DenseStep`. -/
namespace EG184.Weight
open Finset

/-- The least `k` with `u ≤ k^80` is in the window required by `DenseStep`. -/
private lemma root_window {K u : ℕ} (hu : (K+4)^80 < u) :
    ∃ k : ℕ, K ≤ k ∧ k^40 ≤ u ∧ u ≤ k^80 := by
  have ex : ∃ n : ℕ, u ≤ n^80 := ⟨u,Nat.le_self_pow (by decide) u⟩
  let k := Nat.find ex
  have hup : u ≤ k^80 := Nat.find_spec ex
  have hk : K+4 < k := lt_of_not_ge fun hn =>
    hu.not_ge (hup.trans (Nat.pow_le_pow_left hn 80))
  have hp : (k-1)^80 < u := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have hsq : k ≤ (k-1)^2 := calc
    _ ≤ 2*(k-1) := by omega
    _ ≤ (k-1)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨k,by omega,?_,hup⟩
  calc
    _ ≤ ((k-1)^2)^40 := Nat.pow_le_pow_left hsq 40
    _ = (k-1)^80 := (pow_mul _ 2 40).symm
    _ ≤ u := hp.le

/-- For vertices whose neighborhoods lie in `U`, one has `d ≤ u`. Thus the
extra factor `d^(1/80)` in the reciprocal weight is at most `k`. -/
private lemma bad_weight {d u k : ℕ} (hd : 0 < d) (hdu : d ≤ u) (huk : u ≤ k^80)
    (hbad : k*d < u) : (6 : ℝ)/u ≤ term d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hroot : (d : ℝ) ^ (1/80 : ℝ) ≤ k := calc
    _ ≤ ((k : ℝ) ^ (80 : ℕ)) ^ (1/80 : ℝ) :=
      Real.rpow_le_rpow hd'.le (by exact_mod_cast hdu.trans huk) (by norm_num)
    _ = k := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  unfold term exponent
  apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hd' _)
  rw [Real.rpow_add hd',Real.rpow_one]
  calc
    _ ≤ (d : ℝ)*k := mul_le_mul_of_nonneg_left hroot hd'.le
    _ ≤ u := by exact_mod_cast ((Nat.mul_comm k d) ▸ hbad.le : d*k ≤ u)

/-- Each rejected vertex costs at least `6/u`, so the rejected set has size
strictly less than `u/6`. At least half of `R` therefore passes the test. -/
lemma dense_of_light {K C : ℕ} (step : DenseStep K C) {E : Edges} {R U : Finset ℕ}
    (hRU : R ⊆ U) (hsize : U.card ≤ 3*R.card) (hnear : ∀ v ∈ R, nb E v ⊆ U)
    (hlarge : (K+4)^80 < U.card) (hpos : ∀ v ∈ R, 0 < deg E v)
    (hlight : charge E R < 1) (hloop : ∀ v : ℕ, s(v,v) ∉ E) :
    ∃ (I : Finset ℕ) (D : Edges), I.Nonempty ∧ I ⊆ R ∧ D ⊆ E ∧
      (∀ x ∈ I, ∀ y, s(x,y) ∈ E → s(x,y) ∈ D) ∧ Sol D (C*I.card) := by
  classical
  obtain ⟨k,hK,hku,huk⟩ := root_window hlarge
  let T := R.filter (fun v => U.card ≤ k*deg E v)
  let B := R \ T
  have hTR : T ⊆ R := filter_subset ..
  have hB (v) (hv : v ∈ B) : (6 : ℝ)/U.card ≤ term (deg E v) := by
    obtain ⟨hvR,hn⟩ := mem_sdiff.mp hv
    apply bad_weight (hpos v hvR) (card_le_card (hnear v hvR)) huk
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hvR,h⟩)
  have hw : (B.card : ℝ) * (6 / U.card) < 1 := calc
    _ = ∑ _v ∈ B, (6 : ℝ) / U.card := by simp
    _ ≤ charge E B := sum_le_sum hB
    _ ≤ charge E R := charge_mono E sdiff_subset
    _ < 1 := hlight
  have hu : 0 < U.card := by omega
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hu), one_mul] at hw
  have hb : B.card * 6 < U.card := by exact_mod_cast hw
  have hparts : B.card + T.card = R.card := card_sdiff_add_card_eq_card hTR
  have hT : U.card ≤ 6*T.card := by omega
  obtain ⟨I,D,hI,hIT,hD,hexh,hsol⟩ := step E U T k hK hku (hTR.trans hRU) hT
    (fun v hv => hnear v (hTR hv)) (fun _ hv => (mem_filter.mp hv).2) hloop
  exact ⟨I,D,hI,hIT.trans hTR,hD,hexh,hsol⟩

end EG184.Weight
