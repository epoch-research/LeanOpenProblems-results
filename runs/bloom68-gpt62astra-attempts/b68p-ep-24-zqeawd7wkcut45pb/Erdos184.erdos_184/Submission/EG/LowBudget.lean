import Submission.EG.One

/-! # Low-contact compression at one core

Count the contacts from the low side. With `m` equal to this edge count,
`z = s/r^50` satisfies `m ≤ z²`, so rounding `z` up gives a single degree
cap controlling both the pairing load and the number of private proxies.
-/

namespace EG
namespace LowBudget

private theorem contact_count {L B : VSet} {F : Edges} {d : ℝ} (ac : Across L B F)
    (low : ∀ x ∈ L, ((nbr F x B).card : ℝ) ≤ d) : (F.card : ℝ) ≤ L.card * d := by
  have sub : F ⊆ Cores.between F L B := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => exact fun he => Cores.mem_between_mk.mpr ⟨he, ac he⟩
  calc
    (F.card : ℝ) ≤ (cross F L B : ℝ) := Nat.cast_le.mpr
      ((Finset.card_le_card sub).trans (Cores.card_between_le ..))
    _ = ∑ x ∈ L, ((nbr F x B).card : ℝ) := by rw [cross, Nat.cast_sum]
    _ ≤ ∑ _x ∈ L, d := Finset.sum_le_sum low
    _ = _ := by simp

private noncomputable def q (s : ℕ) (r : ℝ) (i : ℕ) : ℝ := s / r^i

private theorem q_anti (s : ℕ) {r : ℝ} (hr : 1 ≤ r) : Antitone (q s r) :=
  fun _ _ hij => div_le_div_of_nonneg_left (Nat.cast_nonneg s) (pow_pos (by linarith) _)
    (pow_le_pow_right₀ hr hij)

/-- One extra power in the denominator absorbs any coefficient at most `r`. -/
private theorem absorb (s : ℕ) {r k : ℝ} (hr : 1 ≤ r) (hk : k ≤ r) {i j : ℕ} (hij : i < j) :
    k * q s r j ≤ q s r i := by
  have hr0 : 0 < r := by linarith
  calc
    k * q s r j ≤ r * q s r j := mul_le_mul_of_nonneg_right hk (div_nonneg (Nat.cast_nonneg s) (pow_nonneg hr0.le _))
    _ ≤ r * q s r (i+1) := mul_le_mul_of_nonneg_left (q_anti s hr hij) hr0.le
    _ = q s r i := by rw [mul_comm, q, pow_succ, ← div_div, div_mul_cancel₀ _ hr0.ne', q]

private theorem one_le_q50 {r : ℝ} {s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ (s : ℝ)^(1/1000 : ℝ)) :
    1 ≤ q s r 50 := by
  have hr0 : 0 < r := by linarith
  have cap : r^1000 ≤ (s : ℝ) := calc
    r^1000 ≤ ((s : ℝ)^(1/1000 : ℝ))^1000 := pow_le_pow_left₀ hr0.le hrs _
    _ = _ := by simpa only [one_div, Nat.cast_ofNat] using
                  (Real.rpow_inv_natCast_pow (n := 1000) (Nat.cast_nonneg s) (by decide))
  exact (one_le_div₀ (pow_pos hr0 _)).mpr ((pow_le_pow_right₀ hr (by decide : 50 ≤ 1000)).trans cap)

private theorem ceil_load {z : ℝ} {m : ℕ} (hz : 1 ≤ z) (hm : (m : ℝ) ≤ z^2) :
    let D := ⌈z⌉₊
    0 < D ∧ z ≤ (D : ℝ) ∧ (D : ℝ) ≤ 2*z ∧ (m : ℝ)/D ≤ z := by
  have hz0 : 0 ≤ z := by linarith
  have lo := Nat.le_ceil z
  have pos : (0 : ℝ) < ⌈z⌉₊ := by linarith
  refine ⟨Nat.cast_pos.mp pos, lo, ?_, (div_le_iff₀ pos).mpr (hm.trans ?_)⟩
  · linarith only [Nat.ceil_lt_add_one hz0, hz]
  · simpa only [pow_two] using mul_le_mul_of_nonneg_left lo hz0

/-- At either routing rate the hot-vertex term costs at most `256*s/r^98`. -/
private theorem hot_bound {s m ℓ : ℕ} {r g : ℝ} (hr : 0 < r) (hg0 : 0 < g)
    (hg : 3*((s : ℝ)/r)/4 ≤ g) (hm : (m : ℝ) ≤ (s : ℝ)^2/r^100) (hlen : (ℓ : ℝ) ≤ 11*r) :
    2*(m : ℝ)*ℓ/(g/8) ≤ 256 * q s r 98 := by
  have hq : 0 ≤ q s r 98 := div_nonneg (Nat.cast_nonneg s) (pow_nonneg hr.le _)
  apply (div_le_iff₀ (by positivity : 0 < g/8)).mpr
  calc
    2*(m : ℝ)*ℓ ≤ 2*((s : ℝ)^2/r^100)*(11*r) := by gcongr
    _ = 22 * (q s r 98 * ((s : ℝ)/r)) := by unfold q; field_simp; ring
    _ ≤ 24 * (q s r 98 * ((s : ℝ)/r)) := by gcongr; norm_num
    _ = (256 * q s r 98) * ((3*((s : ℝ)/r)/4)/8) := by ring
    _ ≤ _ := by gcongr

private theorem parameters {s m : ℕ} {r : ℝ} (hr : 1024 ≤ r) (hrs : r ≤ (s : ℝ)^(1/1000 : ℝ))
    (hm : (m : ℝ) ≤ (s : ℝ)^2/r^100) :
    ∃ D ℓ : ℕ, 0 < D ∧ (s : ℝ)/r^100 ≤ D ∧
      Route.Budget ((s : ℝ)/r) s m D D 0 ℓ ∧ Route.Budget (3*((s : ℝ)/r)/4) s m D 1 (m/D) ℓ ∧
      (m : ℝ)/D + 1 ≤ 200*s/r^3 ∧ 10*((D : ℝ)+D+(m : ℝ)/D+1) ≤ 200*s/r^3 := by
  let z := q s r 50
  let h := (s : ℝ)/r
  let D := ⌈z⌉₊
  let ℓ := ⌈10*r⌉₊
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have oneZ : 1 ≤ z := one_le_q50 hr1 hrs
  have z0 : 0 ≤ z := by linarith only [oneZ]
  have mZ : (m : ℝ) ≤ z^2 := by
    dsimp only [z, q]; rw [div_pow, ← pow_mul]; exact hm
  obtain ⟨d0, dlo, dhi, per⟩ : 0 < D ∧ z ≤ (D : ℝ) ∧ (D : ℝ) ≤ 2*z ∧ (m : ℝ)/D ≤ z :=
    ceil_load oneZ mZ
  have lenlo : 10*r ≤ (ℓ : ℝ) := Nat.le_ceil _
  have lenhi : (ℓ : ℝ) ≤ 11*r := by
    linarith only [hr1, Nat.ceil_lt_add_one (show 0 ≤ 10*r by positivity)]
  -- Measure the bans in units of `s/r^49`: this pays even for a packet of `D` long paths.
  have z49 : z ≤ q s r 49 := q_anti s hr1 (by decide : 49 ≤ 50)
  have rz : r*z ≤ q s r 49 := absorb s hr1 le_rfl (by decide : 49 < 50)
  have room : 1024 * q s r 49 ≤ h := (absorb s hr1 hr (by decide : 1 < 49)).trans_eq (by simp [q, h])
  have hpos : 0 < h := by linarith only [oneZ, z49, room]
  have route (g : ℝ) (b k : ℕ) (hg : 3*h/4 ≤ g) (hb : (b : ℝ) ≤ 2*z) (hk : (k : ℝ) ≤ z) :
      Route.Budget g s m D b k ℓ := by
    have hg0 : 0 < g := by linarith only [hg, hpos]
    have hot := (hot_bound hr0 hg0 hg hm lenhi).trans
      (absorb s hr1 (show 256 ≤ r by linarith only [hr]) (by decide : 49 < 98))
    have paths : (b : ℝ)*(ℓ+1) ≤ 24 * q s r 49 := calc
      _ ≤ (2*z)*(12*r) := mul_le_mul hb (by linarith only [lenhi, hr1]) (by positivity) (by positivity)
      _ = 24*(r*z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rz (by norm_num)
    refine ⟨hg0, (le_trans ?_ lenlo), ?_, ?_⟩
    · apply (div_le_iff₀ hg0).mpr
      have sh : h*r = s := div_mul_cancel₀ _ hr0.ne'
      linarith only [mul_le_mul_of_nonneg_right hg hr0.le, sh, (Nat.cast_nonneg s : 0 ≤ (s : ℝ))]
    · linarith only [hg, room, oneZ, z49, dhi]
    · linarith only [hg, room, oneZ, z49, hot, hk, hb, paths]
  have pair := route h D 0 (by linarith only [hpos]) dhi (by simpa only [Nat.cast_zero] using z0)
  have proxy := route (3*h/4) 1 (m/D) le_rfl (by rw [Nat.cast_one]; linarith only [oneZ])
    (Nat.cast_div_le.trans per)
  have low : (s : ℝ)/r^100 ≤ z := q_anti s hr1 (by decide : 50 ≤ 100)
  have z3 : z ≤ q s r 3 := q_anti s hr1 (by decide : 3 ≤ 50)
  refine ⟨D, ℓ, d0, low.trans dlo, pair, proxy, ?_, ?_⟩ <;>
    rw [show 200*(s : ℝ)/r^3 = 200 * q s r 3 from mul_div_assoc ..] <;>
    linarith only [oneZ, z3, dhi, per]

end LowBudget

/-- The raw single-core simulation suffices at every low-contact scale `r ≥ 1024`,
with both the proxy order and the lifting bill bounded by `200*s/r^3`. -/
theorem coreCompress_of_compression (w : HasCompression) : CoreCompress 1024 200 := by
  intro s r hr hrs B L E F hd hLs hBs onE expE ac low
  have hr0 : 0 < r := by linarith
  have hm : (F.card : ℝ) ≤ (s : ℝ)^2/r^100 := calc
    (F.card : ℝ) ≤ L.card * ((s : ℝ)/r^100) := LowBudget.contact_count ac low
    _ ≤ (s : ℝ)*((s : ℝ)/r^100) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLs) (by positivity)
    _ = _ := by ring
  obtain ⟨D, ℓ, d0, dlo, pair, proxy, proxies, fee⟩ := LowBudget.parameters hr hrs hm
  obtain ⟨P, J, sub, crossing, edges, order, lift⟩ :=
    w B L E F ((s : ℝ)/r) s F.card D D ℓ hd hBs onE expE ac le_rfl d0
      (fun x hx => Nat.cast_le.mp ((low x hx).trans dlo)) pair proxy
  refine ⟨P, J, sub, crossing, edges, order.trans proxies, ?_⟩
  intro T W ht onW b cov
  obtain ⟨U, hU, left, M, atoms, ledger, count⟩ := lift T W ht onW b cov
  refine ⟨U, hU, ?_, M, atoms, ledger, count.trans (add_le_add le_rfl fee)⟩
  simpa only [div_div, mul_comm r (2 : ℝ)] using left

theorem exists_coreCompress_of_compression (w : HasCompression) :
    ∃ rMin c : ℝ, 0 < rMin ∧ 0 ≤ c ∧ CoreCompress rMin c :=
  ⟨1024, 200, by norm_num, by norm_num, coreCompress_of_compression w⟩

end EG
