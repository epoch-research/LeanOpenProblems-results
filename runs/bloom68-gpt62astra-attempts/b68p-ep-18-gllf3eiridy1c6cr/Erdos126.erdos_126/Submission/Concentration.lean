import Submission.Gap

/-! # A common prime-power bound from the product of normalized gaps -/

namespace Erdos126Aux

private theorem abs_eq_natAbs_div_den (q : ℚ) :
    |q| = (q.num.natAbs : ℚ) / q.den := by
  simp only [Rat.abs_def, Rat.divInt_eq_div, Int.cast_natCast]

/-- A divisor common to the reduced numerators is coprime to every denominator,
so none of its powers from the individual factors are lost in the product. -/
private theorem pow_card_dvd_prod_num {ι : Type*} (s : Finset ι) (f : ι → ℚ) (d : ℕ)
    (h : ∀ i ∈ s, d ∣ (f i).num.natAbs) :
    d ^ s.card ∣ (∏ i ∈ s, f i).num.natAbs := by
  let P := ∏ i ∈ s, f i
  let N := ∏ i ∈ s, (f i).num.natAbs
  let D := ∏ i ∈ s, (f i).den
  have hcop : d.Coprime D := Nat.Coprime.prod_right fun i hi ↦
    (f i).reduced.coprime_dvd_left (h i hi)
  have hdvd : d ^ s.card ∣ N := by
    simpa only [Finset.prod_const] using
      Finset.prod_dvd_prod_of_dvd (fun _ : ι ↦ d) (fun i ↦ (f i).num.natAbs) h
  have heq : (P.num.natAbs : ℚ) / P.den = (N : ℚ) / D := by
    rw [← abs_eq_natAbs_div_den]
    simp only [P, N, D, Finset.abs_prod, abs_eq_natAbs_div_den, Nat.cast_prod,
      Finset.prod_div_distrib]
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (f i).den_nz
  have hcross : P.num.natAbs * D = N * P.den := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr P.den_nz)
      (Nat.cast_ne_zero.mpr hD)).mp heq
  apply (hcop.pow_left s.card).dvd_of_dvd_mul_right
  change _ ∣ P.num.natAbs * D
  rw [hcross]
  exact dvd_mul_of_dvd_left hdvd _

/-- A common prime power in all the off-diagonal gap numerators forces `Q` to grow
with the number of points. -/
theorem gap_ball_pow_bound (B : Finset ℕ) (hpos : ∀ b ∈ B, 0 < b) (Q p k : ℕ)
    (hp : p.Prime) (hQpos : 0 < Q)
    (hprod : (∏ z ∈ B.offDiag, gap z.1 z.2).den ∣ Q ^ B.card)
    (hnum : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → p ^ k ∣ (gap b c).num.natAbs) :
    (p ^ k) ^ (B.card - 1) ≤ Q := by
  by_cases hcard : B.card = 0
  · simpa [hcard] using (show 1 ≤ Q from hQpos)
  let f := fun z : ℕ × ℕ ↦ gap z.1 z.2
  let P := ∏ z ∈ B.offDiag, f z
  have hgap (z : ℕ × ℕ) (hz : z ∈ B.offDiag) : f z ≠ 0 ∧ |f z| ≤ 1 := by
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
    have ha' : (0 : ℚ) < z.1 := by exact_mod_cast hpos _ ha
    have hb' : (0 : ℚ) < z.2 := by exact_mod_cast hpos _ hb
    have hsum := add_pos ha' hb'
    dsimp only [f, gap]
    refine ⟨div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) hsum.ne', ?_⟩
    rw [abs_div, abs_of_pos hsum, div_le_one hsum, abs_le]
    constructor <;> linarith
  have hPn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz ↦ (hgap z hz).1
  have hnumPos : 0 < P.num.natAbs :=
    Int.natAbs_pos.mpr fun h ↦ hPn (Rat.zero_of_num_zero h)
  have habs : |P| ≤ 1 := by
    dsimp only [P]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) fun z hz ↦ (hgap z hz).2
  have hsize : P.num.natAbs ≤ P.den := by
    rw [abs_eq_natAbs_div_den, div_le_one (by exact_mod_cast P.den_pos)] at habs
    exact_mod_cast habs
  have hdvd : (p ^ k) ^ B.offDiag.card ∣ P.num.natAbs := by
    apply pow_card_dvd_prod_num
    intro z hz
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
    exact hnum _ ha _ hb hab
  apply (pow_le_pow_iff_left₀ (pow_pos (pow_pos hp.pos k) _).le hQpos.le hcard).mp
  calc
    ((p ^ k) ^ (B.card - 1)) ^ B.card = (p ^ k) ^ B.offDiag.card := by
      rw [← pow_mul, Nat.sub_mul, one_mul, Finset.offDiag_card]
    _ ≤ P.num.natAbs := Nat.le_of_dvd hnumPos hdvd
    _ ≤ P.den := hsize
    _ ≤ Q ^ B.card := Nat.le_of_dvd (pow_pos hQpos _) hprod

end Erdos126Aux
