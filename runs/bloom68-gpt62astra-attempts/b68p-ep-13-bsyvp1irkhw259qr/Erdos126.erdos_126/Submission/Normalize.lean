import Submission.Base

/-! # Normalization of a supported set of naturals -/

namespace Erdos126

/-- A bound for positive sets with no common prime divisor costs at most one
extra element for an arbitrary supported set. -/
theorem normalize_bound {A S : Finset ℕ} {C : ℕ} (hsupp : Supported A S) (hC : 2 ≤ C)
    (hnorm : ∀ B : Finset ℕ, (∀ x ∈ B, 0 < x) →
      (∀ p : ℕ, p.Prime → ∃ x ∈ B, ¬ p ∣ x) → Supported B S → B.card ≤ C) :
    A.card ≤ 1 + C := by
  let T := A.erase 0
  have herase : A.card - 1 ≤ T.card := Finset.pred_card_le_card_erase
  suffices h : T.card ≤ C by omega
  obtain he | ⟨a, ha⟩ := T.eq_empty_or_nonempty
  · rw [he, Finset.card_empty]
    exact (Nat.zero_le 2).trans hC
  have hpos (x : ℕ) (hx : x ∈ T) : 0 < x :=
    Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hx)
  let d := T.gcd id
  have hdpos : 0 < d := Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨a, ha, (hpos a ha).ne'⟩)
  have hdvd (x : ℕ) (hx : x ∈ T) : d ∣ x := Finset.gcd_dvd (f := id) hx
  let q := fun x : ℕ => x / d
  let B := T.image q
  have hscale (x : ℕ) (hx : x ∈ T) : q x * d = x := Nat.div_mul_cancel (hdvd x hx)
  have hcard : B.card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    calc
      x = q x * d := (hscale x hx).symm
      _ = q y * d := congrArg (· * d) hxy
      _ = y := hscale y hy
  rw [← hcard]
  apply hnorm B
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.div_pos (Nat.le_of_dvd (hpos u hu) (hdvd u hu)) hdpos
  · intro p hp
    by_contra! h
    have hcommon : p ∣ T.gcd q :=
      Finset.dvd_gcd fun u hu => h (q u) (Finset.mem_image_of_mem q hu)
    have hg : T.gcd q = 1 := Finset.gcd_div_id_eq_one ha (hpos a ha).ne'
    exact hp.not_dvd_one (hg ▸ hcommon)
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have huv : u ≠ v := fun h => hxy (congrArg q h)
    have hsum : q u + q v ∣ u + v := ⟨d, by rw [add_mul, hscale u hu, hscale v hv]⟩
    exact (Nat.primeFactors_mono hsum (add_pos (hpos u hu) (hpos v hv)).ne').trans
      (hsupp u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv)

end Erdos126
