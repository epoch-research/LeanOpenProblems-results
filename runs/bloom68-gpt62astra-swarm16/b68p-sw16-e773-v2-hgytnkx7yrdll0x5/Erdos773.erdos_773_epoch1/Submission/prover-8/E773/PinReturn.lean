import Submission.E773.PinBasic

/-!
# A short rational approximation from dense signed returns

At every scale `s` with `8*K*s ≤ X`, two original indices differ by `j*s` for some
`1 ≤ j ≤ 8*K`: pigeonhole the translates of `S` by `i*s`. Start with `s = 1`, giving
a short denominator `q` and a signed error `δ = q*b - a` of size at most `2*z`.
If the approximation is not already fine enough and `δ ≠ 0`, choose `d` so that
`2*z < d*|δ| ≤ 4*z`. The translates at scale `s = q*d` then give a return `j*d*δ`.
Its magnitude is too large to be within `2*z` of zero but too small to be within
`2*z` of any nonzero integer. The same argument allows a common affine offset.
-/

namespace E773.Pin
open Finset

/-- Every admissible spacing yields a near-return on a short positive multiple of it. -/
private theorem dilated_gap {S : Finset ℤ} {X K s : ℕ} {b w z : ℝ}
    (hX : 0 < X) (hbox : S ⊆ Icc (-(X : ℤ)) X) (hd : X ≤ K*S.card)
    (hspan : (8*K)*s ≤ X) (hhit : ∀ x ∈ S, Near ((x:ℝ)*b + w) z) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 8*K ∧ Near ((j:ℝ)*s*b) (2*z) := by
  classical
  let U := range (8*K) ×ˢ S
  let T : Finset ℤ := Icc (-(2*(X:ℤ))) X
  let f : ℕ × ℤ → ℤ := fun p ↦ p.2 - ((p.1*s : ℕ) : ℤ)
  have hT : T.card ≤ 3*X+1 := by
    rw [show T = Icc (-(2*(X:ℤ))) X from rfl, Int.card_Icc, Int.toNat_le]
    omega
  have hTU : T.card < U.card := calc
    _ ≤ 3*X+1 := hT
    _ < 8*X := by omega
    _ ≤ 8*(K*S.card) := Nat.mul_le_mul_left 8 hd
    _ = _ := by simp [U, mul_assoc]
  have hmap : Set.MapsTo f U T := by
    rintro ⟨i,x⟩ hix
    obtain ⟨hi, hx⟩ := mem_product.mp hix
    have his : i*s ≤ X := (Nat.mul_le_mul_right s (mem_range.mp hi).le).trans hspan
    obtain ⟨hxl, hxr⟩ := mem_Icc.mp (hbox hx)
    change x - ((i*s : ℕ) : ℤ) ∈ Icc (-(2*(X:ℤ))) X
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨⟨i,x⟩, hix, ⟨j,y⟩, hjy, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hTU hmap
  obtain ⟨hi, hx⟩ := mem_product.mp hix
  obtain ⟨hj, hy⟩ := mem_product.mp hjy
  change x - ((i*s : ℕ) : ℤ) = y - ((j*s : ℕ) : ℤ) at he
  have hij : i ≠ j := by
    rintro rfl
    exact hne (Prod.ext rfl (sub_left_inj.mp he))
  have ordered {i j : ℕ} {x y : ℤ} (hij : i < j) (hj : j < 8*K) (hx : x ∈ S) (hy : y ∈ S)
      (he : x - ((i*s : ℕ) : ℤ) = y - ((j*s : ℕ) : ℤ)) :
      ∃ k : ℕ, 0 < k ∧ k ≤ 8*K ∧ Near ((k:ℝ)*s*b) (2*z) := by
    refine ⟨j-i, by omega, by omega, ?_⟩
    have hxy : y-x = ((j-i : ℕ) : ℤ)*(s:ℤ) := by
      rw [Nat.cast_sub hij.le]; push_cast at he; linear_combination -he
    have hxy' : (y:ℝ)-x = ((j-i : ℕ) : ℝ)*(s:ℝ) := by exact_mod_cast hxy
    have hh := (hhit y hy).sub (hhit x hx)
    rwa [show (y:ℝ)*b + w - ((x:ℝ)*b + w) = ((j-i : ℕ) : ℝ)*s*b by rw [← hxy']; ring,
      ← two_mul] at hh
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h (mem_range.mp hj) hx hy he
  · exact ordered h (mem_range.mp hi) hy hx he.symm

/-- The only integer which can witness this return is zero. -/
private lemma near_origin {v r : ℝ} (hv : Near v r) (hs : |v| + r < 1) : |v| ≤ r := by
  obtain ⟨n, hn⟩ := hv
  have h : |(n:ℝ)| < 1 := calc
    _ = |v - (v - n)| := by rw [sub_sub_cancel]
    _ ≤ |v| + |v-n| := abs_sub ..
    _ ≤ |v| + r := add_le_add le_rfl hn
    _ < 1 := hs
  have hi : |n| < (1 : ℤ) := by exact_mod_cast h
  simpa [Int.abs_lt_one_iff.mp hi] using hn

/-- Coupling the returns at `1` and at a suitable multiple of the first denominator
upgrades a short return to an approximation on the full scale `X`. -/
private theorem pin_of_dilated_gaps {X L : ℕ} {b z : ℝ} (hLX : L ≤ X) (hz : 0 ≤ z)
    (hsmall : (4*(L:ℝ)+2)*z < 1)
    (hgap : ∀ s : ℕ, L*s ≤ X → ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ Near ((j:ℝ)*s*b) (2*z)) :
    ∃ q : ℕ, ∃ a : ℤ, 0 < q ∧ q ≤ L ∧ |b - (a:ℝ)/q| * X ≤ 4*(L:ℝ)*z := by
  obtain ⟨q, hq, hqL, a, ha⟩ := hgap 1 (by simpa using hLX)
  let δ : ℝ := q*b - a
  have hδ : |δ| ≤ 2*z := by simpa [δ] using ha
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hscale : |b - (a:ℝ)/q| * (q:ℝ) = |δ| := calc
    _ = |(b - (a:ℝ)/q)*q| := by rw [abs_mul, Nat.abs_cast]
    _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hq'.ne', mul_comm b]
  refine ⟨q, a, hq, hqL, ?_⟩
  by_contra! hbad
  have hbad' : 4*(L:ℝ)*z*q < (X:ℝ)*|δ| := calc
    _ < (|b - (a:ℝ)/q| * X) * q := mul_lt_mul_of_pos_right hbad hq'
    _ = _ := by rw [← hscale]; ring
  have hpos : 0 < |δ| := by
    by_contra! h
    rw [le_antisymm h (abs_nonneg _), mul_zero] at hbad'
    exact (not_lt_of_ge (by positivity)) hbad'
  let d : ℕ := ⌊2*z/|δ|⌋₊ + 1
  have hdlo : 2*z < (d:ℝ)*|δ| := (div_lt_iff₀ hpos).mp (by
    simpa [d] using Nat.lt_floor_add_one (2*z/|δ|))
  have hdhi : (d:ℝ)*|δ| ≤ 4*z := by
    have hf := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity : 0 ≤ 2*z/|δ|))
    dsimp only [d]; push_cast; rw [add_mul, one_mul]; linarith only [hf, hδ]
  have hroom : L*(q*d) ≤ X := by
    have h := calc
      ((L:ℝ)*(q*d))*|δ| = ((d:ℝ)*|δ|) * (L*q) := by ring
      _ ≤ (4*z)*((L:ℝ)*q) := mul_le_mul_of_nonneg_right hdhi (by positivity)
      _ = 4*(L:ℝ)*z*q := by ring
      _ ≤ (X:ℝ)*|δ| := hbad'.le
    exact_mod_cast le_of_mul_le_mul_right h hpos
  obtain ⟨j, hj, hjL, n, hn⟩ := hgap (q*d) hroom
  let v : ℝ := (j:ℝ)*d*δ
  have hnear : Near v (2*z) := by
    refine ⟨n - (j:ℤ)*d*a, ?_⟩
    calc
      _ = |(j:ℝ)*(q*d : ℕ)*b - n| := by dsimp only [v, δ]; push_cast; congr 1; ring
      _ ≤ _ := hn
  have hv : |v| = (j:ℝ)*((d:ℝ)*|δ|) := by simp only [v, abs_mul, Nat.abs_cast, mul_assoc]
  have hvbig : 2*z < |v| := by
    rw [hv]
    exact hdlo.trans_le (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj))
  have hvsmall : |v| + 2*z < 1 := calc
    _ ≤ (L:ℝ)*(4*z) + 2*z := by
      rw [hv]; gcongr
    _ = (4*(L:ℝ)+2)*z := by ring
    _ < 1 := hsmall
  exact (not_lt_of_ge (near_origin hnear hvsmall)) hvbig

/-- Signed affine linear returns. Both the denominator and the loss in the scaled
error are linear in inverse density. No upper bound on the real slope or offset,
separation, or sign assumption on the indices is required. -/
theorem linear_return_of_dense {S : Finset ℤ} {X K : ℕ} {b w z : ℝ}
    (hK : 1 ≤ K) (hX : 8*K ≤ X) (hbox : S ⊆ Icc (-(X:ℤ)) X) (hd : X ≤ K*S.card)
    (hz : 0 ≤ z) (hsmall : (32*(K:ℝ)+2)*z < 1) (hhit : ∀ x ∈ S, Near ((x:ℝ)*b + w) z) :
    ∃ q : ℕ, ∃ a : ℤ, 0 < q ∧ q ≤ 8*K ∧ |b - (a:ℝ)/q| * X ≤ 32*(K:ℝ)*z := by
  have hL : 4*((8*K : ℕ) : ℝ) = 32*(K:ℝ) := by push_cast; ring
  obtain ⟨q, a, hq, hqL, ha⟩ := pin_of_dilated_gaps hX hz (by rwa [hL])
    (fun s hs ↦ dilated_gap (by omega) hbox hd hs hhit)
  exact ⟨q, a, hq, hqL, hL ▸ ha⟩

/-- Concrete `ReturnAt` on any dense subset of the signed integer box. The caller
can use `D = 32*K` or take any larger budget. -/
theorem returnAt_of_dense {S : Finset ℤ} {X K D : ℕ}
    (hK : 1 ≤ K) (hX : 8*K ≤ X) (hD : 32*K ≤ D)
    (hbox : S ⊆ Icc (-(X:ℤ)) X) (hd : X ≤ K*S.card) : ReturnAt S X D := by
  intro b z hz hzD hhit
  have hD' : 32*(K:ℝ) ≤ D := by exact_mod_cast hD
  have hD₂ : (2:ℝ) ≤ D := by exact_mod_cast (by omega : 2 ≤ D)
  have hs : (32*(K:ℝ)+2)*z < 1 := calc
    _ ≤ ((D:ℝ)+D)*z := mul_le_mul_of_nonneg_right (add_le_add hD' hD₂) hz
    _ = 2*(z*D) := by ring
    _ < 1 := by linarith only [hzD]
  obtain ⟨q, a, hq, hqK, ha⟩ := linear_return_of_dense (w := 0) hK hX hbox hd hz hs
    (by simpa using hhit)
  exact ⟨q, a, hq, by omega, ha.trans (mul_le_mul_of_nonneg_right hD' hz)⟩

/-- A power-budget form with fixed absolute constants `C = C₀ = 4`. -/
theorem returnAt_of_dense_pow {S : Finset ℤ} {X K : ℕ}
    (hK : 2 ≤ K) (hbox : S ⊆ Icc (-(X:ℤ)) X) (hd : X ≤ K*S.card) (hX : K^4 ≤ X) :
    ReturnAt S X ((4*K)^4) := by
  have h₃ : 8 ≤ K^3 := by simpa using Nat.pow_le_pow_left hK 3
  have hspan : 8*K ≤ X := (Nat.mul_le_mul_right K h₃).trans hX
  have hD : 32*K ≤ (4*K)^4 := calc
    _ ≤ 4^4*K := Nat.mul_le_mul_right K (by decide)
    _ ≤ 4^4*K^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 4 ≠ 0) K)
    _ = _ := (mul_pow ..).symm
  exact returnAt_of_dense (by omega) hspan hD hbox hd

end E773.Pin
