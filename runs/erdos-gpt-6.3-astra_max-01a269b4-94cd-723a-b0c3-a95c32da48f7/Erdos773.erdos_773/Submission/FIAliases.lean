import Submission.FIInterfaces

/-! # From alias moments on multiples to the three averaged tails -/
noncomputable section
open Finset Filter
namespace E773.FI

private theorem alias_nonneg {n m T : ℕ} {f : Fn} : 0 ≤ aliasTail n f m T := by
  unfold aliasTail corr
  positivity

private theorem alias_off {n m T : ℕ} {f : Fn} {h : ℤ}
    (hf : Supported n f) (hh : h ∉ bs (2*n)) : aliasTail n (diff f h) m T = 0 := by
  have hz : diff f h = 0 := by
    funext x
    by_cases hx : x ∈ bs n
    · have hx' : x+h ∉ bs n := by
        intro hy
        apply hh
        rw [mem_bs_bounds] at hx hy ⊢
        omega
      simp [diff, hf _ hx']
    · simp [diff, hf _ hx]
  simp [hz, aliasTail, corr, ft]

/-- Keep the first coordinate and inject the shifts into the multiples of `|u|`.
Only nonzero summands need to land in the difference interval. -/
private theorem enlarge {n T : ℕ} {f : Fn} {P : Finset ZZ} {S : Finset (ZZ × ℤ)}
    {u : ZZ → ℤ} (m : ZZ → ℕ) (hf : Supported n f)
    (hS : ∀ s ∈ S, s.1 ∈ P) (hu : ∀ p ∈ P, 0 < (u p).natAbs) :
    (∑ s ∈ S, aliasTail n (diff f (u s.1 * (2*s.2))) (m s.1) T) ≤
      ∑ p ∈ P, ∑ h ∈ (bs (2*n)).filter (fun h => ((u p).natAbs : ℤ) ∣ h),
        aliasTail n (diff f h) (m p) T := by
  let φ : ZZ × ℤ → ZZ × ℤ := fun s => (s.1, u s.1 * (2*s.2))
  let W : ZZ × ℤ → ℝ := fun s => aliasTail n (diff f s.2) (m s.1) T
  let J := (P ×ˢ bs (2*n)).filter (fun s => ((u s.1).natAbs : ℤ) ∣ s.2)
  have hi : Set.InjOn φ ↑S := by
    rintro ⟨p,t⟩ hp ⟨q,v⟩ _ he
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have h : u p ≠ 0 := Int.natAbs_pos.mp (hu p (hS _ hp))
    have ht : t = v := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (mul_left_cancel₀ h he)
    rw [ht]
  have hsub : (S.image φ).filter (fun s => W s ≠ 0) ⊆ J := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hS s hs, ?_⟩, Int.natAbs_dvd.mpr (dvd_mul_right ..)⟩
    by_contra ho
    exact hn (alias_off hf ho)
  calc
    _ = ∑ x ∈ S.image φ, W x := (sum_image (f := W) hi).symm
    _ = ∑ x ∈ (S.image φ).filter (fun s => W s ≠ 0), W x := (sum_filter_ne_zero _).symm
    _ ≤ ∑ x ∈ J, W x := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => alias_nonneg
    _ = _ := by simp only [J, W, sum_filter, sum_product]

/-- Data for one coefficient and the product of the other two. -/
private def AliasSlot (r K : ℕ) (p : ZZ) (u : ℤ) (m : ℕ) : Prop :=
  r^2 ≤ K*u.natAbs ∧ u.natAbs*m = scaleLen p ∧
  0 < u.natAbs ∧ 0 < m ∧ u.natAbs*m ≤ r^7 ∧ u.natAbs.gcd m ≤ 4*K^4

private theorem alias_slots (h : GoodSizes) {r K : ℕ} {p : ZZ}
    (hr : 1024 ≤ r) (hp : Good r K p) :
    AliasSlot r K p (pyU p) (m1 p) ∧ AliasSlot r K p (pyV p) (m2 p) ∧
      AliasSlot r K p (pyW p) (m3 p) := by
  obtain ⟨_, hu, hv, hw, hU, hV, hW, hl, huv, huw, hvw, _⟩ := h r K p hr hp
  have slot {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
      (hs : r^2 ≤ K*x.natAbs) (hxy : x.gcd y ≤ 2*K^2) (hxz : x.gcd z ≤ 2*K^2)
      (he : x.natAbs * (y.natAbs*z.natAbs) = scaleLen p) :
      AliasSlot r K p x (y.natAbs*z.natAbs) := by
    have hx₀ := Int.natAbs_pos.mpr hx
    refine ⟨hs, he, hx₀, Nat.mul_pos (Int.natAbs_pos.mpr hy) (Int.natAbs_pos.mpr hz),
      he.trans_le hl, ?_⟩
    calc
      _ ≤ x.gcd y * x.gcd z := Nat.le_of_dvd
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx₀) (Nat.gcd_pos_of_pos_left _ hx₀))
        (gcd_mul_dvd_mul_gcd x.natAbs y.natAbs z.natAbs)
      _ ≤ 2*K^2 * (2*K^2) := Nat.mul_le_mul hxy hxz
      _ = _ := by ring
  exact ⟨slot hu hv hw hU huv huw (by unfold scaleLen; ac_rfl),
    slot hv hu hw hV (by rwa [Int.gcd_comm]) hvw (by unfold scaleLen; ac_rfl),
    slot hw hu hv hW (by rwa [Int.gcd_comm]) (by rwa [Int.gcd_comm]) (by unfold scaleLen; ac_rfl)⟩

/-- Pay `K` to replace the lower bound `Q` by the weight in `AliasSum`.
After division by `N`, the remaining loss multiplies the tiny ratio `B/Q`. -/
private theorem aliases_of [Scale] {u : ZZ → ℤ} {m : ZZ → ℕ} (h2 : GoodCount) (h3 : AliasSum)
    (hs : ∀ r K p, 1024 ≤ r → Good r K p → AliasSlot r K p (u p) (m p)) : Aliases u m := by
  rintro f ⟨hf, A, hA, ha⟩ T K hT hK S hS
  obtain ⟨B, hB, hb⟩ := h2 T K hT hK
  have hl : Mild (vn K * 10000000 * (4 * vn K ^ 4) * val A ^ 8) :=
    ((hK.mul (mild_num 10000000)).mul ((mild_num 4).mul (hK.pow 4))).mul (hA.pow 8)
  apply (hl.mul_tiny hB).mono
  · exact div_nonneg (val_nonneg fun i => sum_nonneg fun _ _ => alias_nonneg) nH_pos.le
  to_ev
  filter_upwards [R_atTop 1024, N_pos, Q_pos, hf, ha, hb, hS] with i hr hn hq hf' ha' hb' hS'
  let P := (shell (R i)).filter (fun p => Good (R i) (K i) p)
  have hP (p : ZZ) (hp : p ∈ P) := hs _ _ p hr (mem_filter.mp hp).2
  have hSP : ∀ s ∈ S i, s.1 ∈ P := fun s hs' =>
    mem_filter.mpr ⟨(hS' s hs').1.1, (hS' s hs').1⟩
  have hd : (R i ^ 7)^5 ≤ N i := by
    rw [N, Q, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by have := D_big; omega)
  have hm := h3 (N i) (R i ^ 7) (T i) (4 * K i ^ 4) P (fun p => (u p).natAbs) m
    (A i) (B i) (f i) hn (pow_pos (by omega) _) hd ((norm_nonneg _).trans (ha' 0))
    hb'.1 hf' ha' (fun p hp => (hP p hp).2.2) (by
      intro q hq' ht
      refine le_trans ?_ (hb'.2 q hq' ht)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p hp
      obtain ⟨hp, hdiv⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2,
        (hP p hp).2.1 ▸ hdiv⟩)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hm
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hq),
    mul_comm _ (Q i : ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left (enlarge (T := T i) (u := u) m hf' hSP
    (fun p hp => (hP p hp).2.2.1)) (Nat.cast_nonneg (Q i))) ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (K i))).trans_eq (by ring))
  rw [mul_sum P, mul_sum P]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc (K i : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hP p hp).1)
    (sum_nonneg fun _ _ => alias_nonneg)

/-- The high-denominator alias contribution is tiny for each shifted input. -/
theorem aliases [Scale] (h1 : GoodSizes) (h2 : GoodCount) (h3 : AliasSum) :
    Aliases pyU m1 ∧ Aliases pyV m2 ∧ Aliases pyW m3 :=
  ⟨aliases_of h2 h3 fun _ _ _ hr hp => (alias_slots h1 hr hp).1,
   aliases_of h2 h3 fun _ _ _ hr hp => (alias_slots h1 hr hp).2.1,
   aliases_of h2 h3 fun _ _ _ hr hp => (alias_slots h1 hr hp).2.2⟩

end E773.FI
