import Submission.DivisorSums

/-!
# Counting small divisors by residue classes

For a fixed divisor `d`, count the admissible arguments by their quotient by `d`
and their residue, which must be a root modulo `d`.
-/

noncomputable section

open Filter Finset Polynomial Real

namespace Erdos975

def hits (f : ℤ[X]) (Y : ℕ → ℕ) (N d : ℕ) : Finset ℕ :=
  {n ∈ Iic N | d ∈ (polyVal f n).divisors ∧ d ≤ Y n}

private lemma smallSum_swap (f : ℤ[X]) (Y : ℕ → ℕ) (N M : ℕ) (hM : ∀ n ≤ N, Y n ≤ M) :
    smallSum f Y N = ∑ d ∈ Icc 1 M, (#(hits f Y N d) : ℝ) := by
  unfold smallSum hits
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hs : {d ∈ (polyVal f n).divisors | d ≤ Y n} =
      {d ∈ Icc 1 M | d ∈ (polyVal f n).divisors ∧ d ≤ Y n} := by
    ext d
    simp only [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1, h.2.trans (hM n (mem_Iic.mp hn))⟩, h⟩,
      And.right⟩
  rw [smallDiv, hs, sum_boole]

private abbrev ResidueRoots (f : ℤ[X]) (d : ℕ) :=
  {x : ZMod d // (f.map (Int.castRingHom (ZMod d))).eval x = 0}

/-- Nonzero `polyVal` means the integer value is positive, so reduction commutes
with evaluating `f` and taking the natural-number value. -/
lemma mem_divisors_polyVal (f : ℤ[X]) (n d : ℕ) :
    d ∈ (polyVal f n).divisors ↔ 1 ≤ f.eval (n : ℤ) ∧
      (f.map (Int.castRingHom (ZMod d))).eval (n : ZMod d) = 0 := by
  rw [Nat.mem_divisors, and_comm, polyVal, ← Nat.pos_iff_ne_zero, Nat.floor_pos,
    eval_natCast_map]
  apply and_congr_right
  intro h
  change d ∣ ⌊f.eval (n : ℤ)⌋₊ ↔ (↑(f.eval (n : ℤ)) : ZMod d) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Nat.floor_int,
    Int.toNat_of_nonneg (by omega)]

private lemma hits_upper (f : ℤ[X]) (Y : ℕ → ℕ) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    #(hits f Y N d) ≤ (N / d + 1) * rho f d := by
  have : NeZero d := ⟨hd.ne'⟩
  let encode : hits f Y N d → Fin (N / d + 1) × ResidueRoots f d := fun n =>
    have hn := mem_filter.mp n.property
    (⟨n.1 / d, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Iic.mp hn.1))⟩,
      ⟨n.1, ((mem_divisors_polyVal f n.1 d).mp hn.2.1).2⟩)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, rho, if_neg hd.ne',
    ← Nat.card_fin (N / d + 1), ← Nat.card_prod]
  apply Nat.card_le_card_of_injective encode
  intro n m h
  have hq : n.1 / d = m.1 / d := congrArg Fin.val (congrArg Prod.fst h)
  have hr : (n.1 : ZMod d) = (m.1 : ZMod d) := congrArg Subtype.val (congrArg Prod.snd h)
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  apply Subtype.ext
  exact (Nat.mod_add_div n.1 d).symm.trans (by rw [hr, hq, Nat.mod_add_div])

/-- Every complete block with quotient at least `C` contributes all the roots. -/
private lemma hits_lower (f : ℤ[X]) (N C : ℕ) (hC : 2 ≤ C)
    (hpos : ∀ n : ℕ, C ≤ n → 1 ≤ f.eval (n : ℤ)) {d : ℕ} (hd : 0 < d) :
    (N / d - C) * rho f d ≤ #(hits f (fun n => n / 2) N d) := by
  have : NeZero d := ⟨hd.ne'⟩
  let lift : Fin (N / d - C) × ResidueRoots f d → ℕ := fun x =>
    (x.1.val + C) * d + x.2.val.val
  have hres (x) : (lift x : ZMod d) = x.2.val := by
    simp only [lift, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have hmem (x) : lift x ∈ hits f (fun n => n / 2) N d := by
    have hk : (x.1.val + C + 1) * d ≤ N :=
      (Nat.le_div_iff_mul_le hd).mp (Nat.lt_sub_iff_add_lt.mp x.1.isLt)
    have hCd : C * d ≤ lift x :=
      (Nat.mul_le_mul_right d (Nat.le_add_left C x.1.val)).trans (Nat.le_add_right _ _)
    have hCn := (Nat.le_mul_of_pos_right C hd).trans hCd
    refine mem_filter.mpr ⟨mem_Iic.mpr ?_, (mem_divisors_polyVal f _ d).mpr
      ⟨hpos _ hCn, ?_⟩, ?_⟩
    · rw [Nat.add_one_mul] at hk
      exact (Nat.add_le_add_left x.2.val.val_lt.le _).trans hk
    · rw [hres]
      exact x.2.property
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right d hC).trans hCd
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, rho, if_neg hd.ne',
    ← Nat.card_fin (N / d - C), ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun x => ⟨lift x, hmem x⟩)
  intro x y h
  have hxy : lift x = lift y := congrArg Subtype.val h
  have hr : x.2.val = y.2.val := by rw [← hres x, hxy, hres]
  dsimp only [lift] at hxy
  rw [hr] at hxy
  have hq := mul_right_cancel₀ hd.ne' (Nat.add_right_cancel hxy)
  exact Prod.ext (Fin.ext (Nat.add_right_cancel hq)) (Subtype.ext hr)

/-- A uniform upper cutoff bounds the small-divisor sum by the expected root
contribution and at most one extra occurrence per root. -/
theorem smallSum_upper (f : ℤ[X]) (Y : ℕ → ℕ) (N M : ℕ) (hM : ∀ n ≤ N, Y n ≤ M) :
    smallSum f Y N ≤ (N : ℝ) * logRoots f M + totalRoots f M := by
  rw [smallSum_swap f Y N M hM, logRoots, totalRoots, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have h := hits_upper f Y N (d := d) (mem_Icc.mp hd).1
  calc
    (#(hits f Y N d) : ℝ) ≤ (↑(N / d) + 1) * (rho f d : ℝ) := by exact_mod_cast h
    _ ≤ ((N : ℝ) / d + 1) * rho f d :=
      mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (Nat.cast_nonneg _)
    _ = _ := by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]

/-- A uniform lower bound when every modulus up to `M` is counted at least on
all the blocks where `d ≤ n/2`. -/
theorem smallSum_lower_cut (f : ℤ[X]) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ C : ℝ, ∀ N M : ℕ, ∀ Y : ℕ → ℕ, (∀ n ≤ N, Y n ≤ M) →
      (∀ n ≤ N, min (n / 2) M ≤ Y n) →
      (N : ℝ) * logRoots f M - C * totalRoots f M ≤ smallSum f Y N := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 hpos
  let C := A.toNat + 2
  have hC : 2 ≤ C := by omega
  have hf : ∀ n : ℕ, C ≤ n → 1 ≤ f.eval (n : ℤ) := fun n hn => hA _ (by omega)
  refine ⟨(C : ℝ) + 1, fun N M Y hM hY => ?_⟩
  rw [smallSum_swap f Y N M hM,
    logRoots, totalRoots, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  have hsub : hits f (fun n => n/2) N d ⊆ hits f Y N d := by
    intro n hn
    obtain ⟨hn,hm,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,hm,(le_min he (mem_Icc.mp hd).2).trans (hY n (mem_Iic.mp hn))⟩
  have h := (hits_lower f N C hC hf (d := d) (mem_Icc.mp hd).1).trans (card_le_card hsub)
  calc
    _ = ((N : ℝ) / d - (C + 1 : ℝ)) * rho f d := by
      rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ ((N / d - C : ℕ) : ℝ) * rho f d := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hfloor := Nat.lt_floor_add_one ((N : ℝ) / d)
      rw [Nat.floor_div_natCast, Nat.floor_natCast] at hfloor
      rw [sub_le_iff_le_add, ← add_assoc]
      apply hfloor.le.trans
      exact add_le_add_left (by exact_mod_cast (le_tsub_add : N / d ≤ N / d - C + C)) 1
    _ ≤ _ := by exact_mod_cast h

/-- For the cutoff `n / 2`, only a bounded number of initial blocks and the
last incomplete block need to be discarded for each modulus. -/
theorem smallSum_lower (f : ℤ[X]) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ C : ℝ, ∀ N : ℕ, (N : ℝ) * logRoots f N - C * totalRoots f N ≤
      smallSum f (fun n => n / 2) N := by
  obtain ⟨C,hC⟩ := smallSum_lower_cut f hpos
  exact ⟨C, fun N => hC N N _ (fun n hn => (Nat.div_le_self n 2).trans hn)
    (fun _ _ => min_le_left ..)⟩

/-- For arbitrary nonnegative weights, an upper bound twice the complete-block
main term is valid up to modulus `N`. -/
theorem weighted_small_bound (f : ℤ[X]) (N : ℕ) (W : ℕ → ℝ) (hW : ∀ d, 0 ≤ W d) :
    (∑ n ∈ Iic N, ∑ d ∈ (polyVal f n).divisors with d ≤ N, W d) ≤
      2 * N * ∑ d ∈ Icc 1 N, W d * ((rho f d : ℝ) / d) := by
  have hswap : (∑ n ∈ Iic N, ∑ d ∈ (polyVal f n).divisors with d ≤ N, W d) =
      ∑ d ∈ Icc 1 N, ∑ _ ∈ hits f (fun _ => N) N d, W d := by
    unfold hits
    simp_rw [sum_filter (s := Iic N)]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1, h.2⟩, h⟩, And.right⟩
  rw [hswap, mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
  have h := hits_upper f (fun _ => N) N (d := d) hd₁
  have h' : (1 : ℝ) ≤ (N : ℝ) / d :=
    (one_le_div (Nat.cast_pos.mpr hd₁)).mpr (Nat.cast_le.mpr hd₂)
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((↑(N / d) + 1) * (rho f d : ℝ)) * W d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hW d)
    _ ≤ (((N : ℝ) / d + N / d) * (rho f d : ℝ)) * W d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add Nat.cast_div_le h')
        (Nat.cast_nonneg _)) (hW d)
    _ = _ := by ring

end Erdos975
