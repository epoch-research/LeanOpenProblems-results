import Submission.E773.PinBasic

/-!
# A common affine ray on original columns

Double count the edges to retain many columns with rich row neighborhoods. On each such
neighborhood the pinned row phase turns the edge incidences into returns for
`q * ξ h - γ * h` with radius `z = q*u + 2*N*er`. The numerator obtained from
`ReturnAt` need not be bounded. Its Euclidean residue modulo `q*k` and a bin for the
*signed* approximation error suffice to specify an intercept modulo one.
-/

namespace E773.Pin
open Finset

/-- The rows of `E` incident to the original column `h`. -/
def colNeighbors (E : Finset ℤ) (C : ℤ → Finset ℤ) (h : ℤ) : Finset ℤ :=
  E.filter fun x ↦ h ∈ C x

/-- At least `N/(2K)` distinct columns have at least `E.card/(10K)` neighbors.
The multiplicative form of the bounds avoids any loss from integer division. -/
theorem many_rich_columns {E : Finset ℤ} {C : ℤ → Finset ℤ} {N K : ℕ}
    (hE : E.Nonempty) (hN : 0 < N)
    (hbox : ∀ x ∈ E, C x ⊆ Icc (-(2 * N : ℤ)) (2 * N))
    (hsize : ∀ x ∈ E, N ≤ (C x).card * K) :
    ∃ H : Finset ℤ, H ⊆ E.biUnion C ∧ N ≤ (2*K)*H.card ∧
      ∀ h ∈ H, E.card ≤ (10*K)*(colNeighbors E C h).card := by
  classical
  let V := E.biUnion C
  let d (h : ℤ) := (colNeighbors E C h).card
  let H := V.filter fun h ↦ E.card ≤ (10*K)*d h
  have hHV : H ⊆ V := filter_subset ..
  have hVbox : V ⊆ Icc (-(2 * N : ℤ)) (2 * N) := by
    intro h hh
    obtain ⟨x, hx, hC⟩ := mem_biUnion.mp hh
    exact hbox x hx hC
  have hV : V.card ≤ 5*N := calc
    _ ≤ _ := card_le_card hVbox
    _ ≤ _ := by rw [Int.card_Icc, Int.toNat_le]; omega
  have hcount : (∑ x ∈ E, (C x).card) = ∑ h ∈ V, d h := calc
    _ = ∑ x ∈ E, (V.filter fun h ↦ h ∈ C x).card := by
      refine sum_congr rfl fun x hx ↦ ?_
      rw [filter_mem_eq_inter, inter_eq_right.mpr (fun h hh ↦ mem_biUnion.mpr ⟨x, hx, hh⟩)]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x h ↦ h ∈ C x)
  have hlow : N*E.card ≤ K*(∑ h ∈ V, d h) := calc
    _ = ∑ _x ∈ E, N := by simp [mul_comm]
    _ ≤ ∑ x ∈ E, (C x).card * K := sum_le_sum hsize
    _ = _ := by rw [← sum_mul, hcount, mul_comm]
  -- Charge at most `E.card` per poor column after scaling the degrees by `10*K`.
  have hpoor : (∑ h ∈ V \ H, (10*K)*d h) ≤ (5*N)*E.card := calc
    _ ≤ (V \ H).card * E.card := by
      apply sum_le_card_nsmul
      intro h hh
      obtain ⟨hv, hm⟩ := mem_sdiff.mp hh
      exact le_of_lt (lt_of_not_ge (fun hd ↦ hm (mem_filter.mpr ⟨hv, hd⟩)))
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hV)
  have hrich : (∑ h ∈ H, (10*K)*d h) ≤ H.card * ((10*K)*E.card) := by
    apply sum_le_card_nsmul
    intro h _
    exact Nat.mul_le_mul_left _ (card_filter_le ..)
  have hboth : (10*N)*E.card ≤ ((10*K)*H.card + 5*N)*E.card := calc
    _ = 10*(N*E.card) := by ring
    _ ≤ 10*(K*(∑ h ∈ V, d h)) := Nat.mul_le_mul_left 10 hlow
    _ = ∑ h ∈ V, (10*K)*d h := by rw [← mul_sum]; ring
    _ = _ + _ := (sum_sdiff hHV).symm
    _ ≤ (5*N)*E.card + H.card*((10*K)*E.card) := add_le_add hpoor hrich
    _ = _ := by ring
  have hc := Nat.le_of_mul_le_mul_right hboth (card_pos.mpr hE)
  refine ⟨H, hHV, ?_, fun _ hh ↦ (mem_filter.mp hh).2⟩
  simp only [Nat.mul_assoc] at hc ⊢
  omega

/-- On one column the row pin and edge incidences give the small returns needed by
`ReturnAt`. Both edge and row integer witnesses are retained under integer scaling. -/
private theorem column_rational {E : Finset ℤ} {C : ℤ → Finset ℤ} {θ ξ : ℤ → ℝ}
    {N q X D : ℕ} {u γ er : ℝ} {h : ℤ} (hh : h ∈ E.biUnion C)
    (hbox : ∀ x ∈ E, C x ⊆ Icc (-(2 * N : ℤ)) (2 * N))
    (hedge : ∀ x ∈ E, ∀ h ∈ C x, Near ((x:ℝ)*ξ h - h*θ x) u)
    (hrow : RowNear θ q γ er E) (hret : ReturnAt (colNeighbors E C h) X D)
    (hu : 0 ≤ u) (her : 0 ≤ er) (hsmall : ((q:ℝ)*u + 2*N*er)*D ≤ 1/16) :
    ∃ k : ℕ, ∃ a : ℤ, 0 < k ∧ k ≤ D ∧
      |(q:ℝ)*ξ h - γ*h - (a:ℝ)/k| * X ≤ D*((q:ℝ)*u + 2*N*er) := by
  obtain ⟨x₀, hx₀, hh₀⟩ := mem_biUnion.mp hh
  have hb : |(h:ℝ)| ≤ 2*N := by
    exact_mod_cast (abs_le.mpr (mem_Icc.mp (hbox x₀ hx₀ hh₀)))
  apply hret _ _ (by positivity) hsmall
  intro x hx
  obtain ⟨hxE, hxC⟩ := mem_filter.mp hx
  obtain ⟨m, hm⟩ := hedge x hxE h hxC
  obtain ⟨n, hn⟩ := hrow x hxE
  refine ⟨(q:ℤ)*m + h*n, ?_⟩
  calc
    _ = |(q:ℝ)*(x*ξ h - h*θ x - m) + (h:ℝ)*(q*θ x - x*γ - n)| := by
      push_cast; congr 1; ring
    _ ≤ |(q:ℝ)*(x*ξ h - h*θ x - m)| + |(h:ℝ)*(q*θ x - x*γ - n)| := abs_add_le ..
    _ ≤ _ := by
      simp only [abs_mul, Nat.abs_cast]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q))
        (mul_le_mul hb hn (abs_nonneg _) (by positivity))

/-- A denominator, a bounded numerator residue, and a signed residual bin. -/
private def rayCodes (q D J : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  Icc 1 D ×ˢ Ico (0:ℤ) (q*D : ℕ) ×ˢ Icc (-(J:ℤ)) J

private noncomputable def intercept (q : ℕ) (ρ : ℝ) (c : ℕ × ℤ × ℤ) : ℝ :=
  ((c.2.1:ℝ)/c.1 + c.2.2*ρ)/q

private theorem card_rayCodes (q D J : ℕ) : (rayCodes q D J).card = q*D^2*(2*J+1) := by
  have hr : (Ico (0:ℤ) (q*D : ℕ)).card = q*D := by
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  have hj : (Icc (-(J:ℤ)) J).card = 2*J+1 := by rw [Int.card_Icc]; omega
  rw [rayCodes, card_product, card_product, Nat.card_Icc, hr, hj, Nat.add_sub_cancel]
  ring

/-- After removing the Euclidean quotient of `a` by `q*k`, an integer bin for the
signed error of `q*y` determines `y` modulo one to precision `ρ`. -/
private theorem exists_ray_code {q D J k : ℕ} {a : ℤ} {ρ y : ℝ}
    (hq : 0 < q) (hρ : 0 < ρ) (hk : 0 < k) (hkD : k ≤ D)
    (ha : |(q:ℝ)*y - (a:ℝ)/k| ≤ J*ρ) :
    ∃ c ∈ rayCodes q D J, Near (y - intercept q ρ c) ρ := by
  let e := (q:ℝ)*y - (a:ℝ)/k
  let j : ℤ := ⌊e/ρ⌋
  let m : ℤ := (q*k : ℕ)
  let r := a % m
  let t := a / m
  have hm : 0 < m := by dsimp [m]; positivity
  have hmD : m ≤ (q*D : ℕ) := by
    dsimp only [m]; exact_mod_cast Nat.mul_le_mul_left q hkD
  have hr : r ∈ Ico (0:ℤ) (q*D : ℕ) :=
    mem_Ico.mpr ⟨Int.emod_nonneg a hm.ne', (Int.emod_lt_of_pos a hm).trans_le hmD⟩
  have heJ : |e/ρ| ≤ (J:ℝ) := by rwa [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
  have hj : j ∈ Icc (-(J:ℤ)) J := by
    obtain ⟨hl, hu⟩ := abs_le.mp heJ
    exact mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hl),
      Int.floor_le_iff.mpr (by push_cast; linarith)⟩
  have he₁ : (j:ℝ)*ρ ≤ e := (le_div_iff₀ hρ).mp (Int.floor_le _)
  have he₂ : e < ((j:ℝ)+1)*ρ := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one _)
  have hround : |e - j*ρ| ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr he₁)]
    linarith only [he₂]
  -- No bounds on `t` or `a`: the quotient `t` is the integer witness for `Near`.
  have hsplit : (a:ℝ) = (r:ℝ) + (q:ℝ)*k*(t:ℝ) := by
    exact_mod_cast (show a = r + (q:ℤ)*k*t by
      simpa only [r, t, m, Nat.cast_mul] using (Int.emod_add_mul_ediv a m).symm)
  have hq₀ : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hk₀ : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨(k, r, j), mk_mem_product (mem_Icc.mpr ⟨hk, hkD⟩) (mk_mem_product hr hj), t, ?_⟩
  calc
    _ = |(e - j*ρ)/q| := by
      congr 1
      change y - ((r:ℝ)/k + j*ρ)/q - (t:ℝ) = ((q:ℝ)*y - (a:ℝ)/k - j*ρ)/q
      rw [hsplit]
      field_simp [hq₀, hk₀]
      ring
    _ ≤ ρ := by
      rw [abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr hq)).trans hround

/-- **Column pinning at a prescribed resolution.** Put `z = q*u + 2*N*er`. One may use
any integer budget `J` with `D*z ≤ X*ρ*J`. The returned distinct columns are original
columns, not differences or auxiliary indices. The return hypothesis is local to rich
column neighborhoods; for instance, if `X ≤ A*E.card` their absolute inverse density
is at most `10*K*A`. No box hypothesis on the *rows* is needed once `ReturnAt` is given.
-/
theorem affine_ray_of_rowNear {E : Finset ℤ} {C : ℤ → Finset ℤ} {θ ξ : ℤ → ℝ}
    {N K q X D J : ℕ} {u γ er ρ : ℝ}
    (hE : E.Nonempty) (hN : 0 < N) (hX : 0 < X) (hq : 0 < q) (hρ : 0 < ρ)
    (hbox : ∀ x ∈ E, C x ⊆ Icc (-(2 * N : ℤ)) (2 * N))
    (hsize : ∀ x ∈ E, N ≤ (C x).card * K)
    (hedge : ∀ x ∈ E, ∀ h ∈ C x, Near ((x:ℝ)*ξ h - h*θ x) u)
    (hrow : RowNear θ q γ er E)
    (hret : ∀ h ∈ E.biUnion C, E.card ≤ (10*K)*(colNeighbors E C h).card →
      ReturnAt (colNeighbors E C h) X D)
    (hu : 0 ≤ u) (her : 0 ≤ er) (hsmall : ((q:ℝ)*u + 2*N*er)*D ≤ 1/16)
    (hbudget : D*((q:ℝ)*u + 2*N*er) ≤ X*ρ*J) :
    ∃ (b : ℝ) (H' : Finset ℤ), H' ⊆ E.biUnion C ∧
      N ≤ (2*K)*(q*D^2)*(2*J+1)*H'.card ∧ ∀ h ∈ H', Near (ξ h - (γ/q*(h:ℝ)+b)) ρ := by
  classical
  obtain ⟨R, hRV, hR, hdense⟩ := many_rich_columns hE hN hbox hsize
  let P := rayCodes q D J
  let hits (c : ℕ × ℤ × ℤ) := R.filter fun h ↦ Near (ξ h - (γ/q*h + intercept q ρ c)) ρ
  have hcover : R ⊆ P.biUnion hits := by
    intro h hh
    have hhV := hRV hh
    obtain ⟨k, a, hk, hkD, ha⟩ := column_rational hhV hbox hedge hrow
      (hret h hhV (hdense h hh)) hu her hsmall
    have hy : (q:ℝ)*(ξ h - γ/q*h) = q*ξ h - γ*h := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    have hb : |(q:ℝ)*(ξ h - γ/q*h) - (a:ℝ)/k| ≤ J*ρ := by
      rw [hy]
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < X by exact_mod_cast hX)
      exact (ha.trans hbudget).trans_eq (by ring)
    obtain ⟨c, hc, hnear⟩ := exists_ray_code hq hρ hk hkD hb
    exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hh, by rwa [← sub_sub]⟩⟩
  have hne : R.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hN.trans_le hR))
  obtain ⟨c₀, hc₀, _⟩ := biUnion_nonempty.mp (hne.mono hcover)
  obtain ⟨c, _, hmax⟩ := P.exists_max_image (fun c ↦ (hits c).card) ⟨c₀, hc₀⟩
  have hcard := (card_le_card hcover).trans (card_biUnion_le_card_mul P hits _ hmax)
  rw [show P = rayCodes q D J from rfl, card_rayCodes] at hcard
  refine ⟨intercept q ρ c, hits c, (filter_subset ..).trans hRV, ?_, fun _ hh ↦ (mem_filter.mp hh).2⟩
  exact (hR.trans (Nat.mul_le_mul_left (2*K) hcard)).trans_eq (by ring)

/-- Automatic resolution budget, without an integer-bin parameter. With
`T = D * (q*u + 2*N*er) / (X*ρ)` the loss is at most `2*K*q*D^2*(3 + 2*T)`.
In particular the dependence on the relative resolution is linear. -/
theorem affine_ray_of_rowNear_poly {E : Finset ℤ} {C : ℤ → Finset ℤ} {θ ξ : ℤ → ℝ}
    {N K q X D : ℕ} {u γ er ρ : ℝ}
    (hE : E.Nonempty) (hN : 0 < N) (hX : 0 < X) (hq : 0 < q) (hρ : 0 < ρ)
    (hbox : ∀ x ∈ E, C x ⊆ Icc (-(2 * N : ℤ)) (2 * N))
    (hsize : ∀ x ∈ E, N ≤ (C x).card * K)
    (hedge : ∀ x ∈ E, ∀ h ∈ C x, Near ((x:ℝ)*ξ h - h*θ x) u)
    (hrow : RowNear θ q γ er E)
    (hret : ∀ h ∈ E.biUnion C, E.card ≤ (10*K)*(colNeighbors E C h).card →
      ReturnAt (colNeighbors E C h) X D)
    (hu : 0 ≤ u) (her : 0 ≤ er) (hsmall : ((q:ℝ)*u + 2*N*er)*D ≤ 1/16) :
    ∃ (b : ℝ) (H' : Finset ℤ), H' ⊆ E.biUnion C ∧
      (N:ℝ) ≤ (2*(K:ℝ))*(q*(D:ℝ)^2)*(3 + 2*(D*((q:ℝ)*u + 2*N*er)/(X*ρ)))*H'.card ∧
      ∀ h ∈ H', Near (ξ h - (γ/q*(h:ℝ)+b)) ρ := by
  let z := (q:ℝ)*u + 2*N*er
  let T := D*z/(X*ρ)
  let J := ⌈T⌉₊
  have hden : 0 < (X:ℝ)*ρ := mul_pos (by exact_mod_cast hX) hρ
  have hT : 0 ≤ T := by dsimp only [T, z]; positivity
  have hbudget : D*z ≤ X*ρ*J := by
    rw [mul_comm ((X:ℝ)*ρ)]
    exact (div_le_iff₀ hden).mp (Nat.le_ceil T)
  obtain ⟨b, H', hsub, hcard, hnear⟩ := affine_ray_of_rowNear hE hN hX hq hρ hbox hsize
    hedge hrow hret hu her hsmall hbudget
  refine ⟨b, H', hsub, ?_, hnear⟩
  have hj : 2*(J:ℝ)+1 ≤ 3+2*T := by
    dsimp only [J]; linarith only [Nat.ceil_lt_add_one hT]
  calc
    (N:ℝ) ≤ (2*(K:ℝ))*(q*(D:ℝ)^2)*(2*(J:ℝ)+1)*H'.card := by exact_mod_cast hcard
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity))
      (Nat.cast_nonneg H'.card)

/-- Discharge the relative rich-neighborhood return hypothesis from a uniform absolute
density theorem on an ambient box `B` (for example `Icc (-(X:ℤ)) X`). -/
theorem colNeighbors_returnAt_of_density {E B : Finset ℤ} {C : ℤ → Finset ℤ} {K A X D : ℕ}
    (hEB : E ⊆ B) (hd : X ≤ A*E.card)
    (huniform : ∀ S : Finset ℤ, S ⊆ B → X ≤ (10*K*A)*S.card → ReturnAt S X D) :
    ∀ h ∈ E.biUnion C, E.card ≤ (10*K)*(colNeighbors E C h).card →
      ReturnAt (colNeighbors E C h) X D := by
  intro h _ hh
  apply huniform (colNeighbors E C h) ((filter_subset ..).trans hEB)
  exact (hd.trans (Nat.mul_le_mul_left A hh)).trans_eq (by ring)

end E773.Pin
