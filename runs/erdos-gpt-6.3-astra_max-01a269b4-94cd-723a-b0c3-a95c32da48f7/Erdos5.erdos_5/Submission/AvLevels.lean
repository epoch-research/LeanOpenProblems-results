import Submission.Density

/-!
# Dyadic levels for the averaged sieve

The load on the primes above `w` grows like the reciprocal of the weight of
its level. Splitting pairs of levels into two triangles then gives geometric
bounds on both double sums.
-/

open Real Finset
noncomputable section

namespace Erdos5.Av

def zone (w z : ℕ) (i : ℕ) := Sift.small (z^(2^i)) \ Sift.small w

def load (w z : ℕ) (i : ℕ) : ℝ := ∏ p ∈ zone w z i, (1 + 1/(p:ℝ))

def coin {l : ℕ} (i : Fin l) : ℝ := 1 / (2:ℝ)^i.val

def lin (w z l : ℕ) : ℝ := ∑ i : Fin l, coin i * load w z i.val

def quad (w z l : ℕ) : ℝ := ∑ i : Fin l, ∑ j : Fin l,
  coin i * coin j * load w z (min i.val j.val)

def cost (w z l : ℕ) : ℝ := ∑ i : Fin l, ∑ j : Fin l,
  coin i * coin j * load w z (min i.val j.val) * (2:ℝ)^(min i.val j.val)

-- The telescoping product used in the density estimate, now applied to a zone.
private lemma prod_quadratic (t : ℕ) (ht : 1 ≤ t) :
    ∏ p ∈ Icc 2 t, (1 - (1 : ℝ) / p ^ 2) = ((t : ℝ)+1)/(2*t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.cast_add_one]
    have ht' : 0 < (t : ℝ) := by positivity
    field_simp
    ring

private lemma quadratic_bounds {t : ℕ} (ht : 1 < t) {S : Finset ℕ} (hs : S ⊆ Icc 2 t) :
    1/2 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p ^ 2) ∧ ∏ p ∈ S, (1 - (1 : ℝ) / p ^ 2) ≤ 1 := by
  have hpos (p : ℕ) (hp : p ∈ Icc 2 t) : 0 ≤ 1 - (1 : ℝ) / p ^ 2 := by
    have hu : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (by have := (mem_Icc.mp hp).1; omega)
    exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity))
  constructor
  · refine le_trans ?_ (prod_le_prod_of_subset_of_le_one hs hpos
      (fun _ _ _ => sub_le_self _ (by positivity)))
    rw [prod_quadratic _ ht.le, le_div_iff₀ (by positivity : 0 < 2*(t : ℝ))]
    linarith
  · exact prod_le_one (fun p hp => hpos p (hs hp)) (fun _ _ => sub_le_self _ (by positivity))

theorem load_bounds {w z : ℕ} (hw : 2 ≤ w) (hz : w ≤ z) (i : ℕ) :
    Sift.den w * log z * (2:ℝ)^i / 2 ≤ load w z i ∧
    load w z i ≤ 56 * Sift.den w * log z * (2:ℝ)^i := by
  let t := z^(2^i)
  have hwt : w ≤ t := hz.trans (Nat.le_self_pow (by positivity) z)
  have ht : 1 < t := hw.trans hwt
  have hsub : Sift.small w ⊆ Sift.small t := fun p hp => Sift.mem_small.mpr
    ⟨(Sift.mem_small.mp hp).1, (Sift.mem_small.mp hp).2.trans hwt⟩
  have hs : zone w z i ⊆ Icc 2 t := by
    intro p hp
    obtain ⟨hp', hpt⟩ := Sift.mem_small.mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hp'.two_le, hpt⟩
  have heq : load w z i * Sift.den t =
      (∏ p ∈ zone w z i, (1 - (1:ℝ)/p^2)) * Sift.den w := by
    have hd : Sift.den t = (∏ p ∈ zone w z i, (1 - 1/(p:ℝ))) * Sift.den w :=
      (prod_sdiff hsub).symm
    rw [hd, ← mul_assoc, load, ← prod_mul_distrib]
    exact congrArg (· * Sift.den w) (prod_congr rfl fun p _ => by ring)
  obtain ⟨hlo, hhi⟩ := quadratic_bounds ht hs
  obtain ⟨h₁, h₂⟩ := Sift.den_log ht
  have hlog : log t = (2:ℝ)^i * log z := by
    rw [show t = z^(2^i) from rfl, Nat.cast_pow, log_pow]
    push_cast
    rfl
  rw [hlog] at h₁ h₂
  have hd := (Sift.den_pos w).le
  constructor
  · apply le_of_mul_le_mul_right _ (Sift.den_pos t)
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right h₂ hd, mul_le_mul_of_nonneg_right hlo hd]
  · apply le_of_mul_le_mul_right _ (Sift.den_pos t)
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right h₁ hd, mul_le_mul_of_nonneg_right hhi hd]

private lemma coin_nonneg {l : ℕ} (i : Fin l) : 0 ≤ coin i := by
  unfold coin
  positivity

-- Reindex the tail by distance from its starting level.
private lemma coin_tail (l n : ℕ) :
    ∑ j : Fin l with n ≤ j.val, coin j ≤ 1 / (2:ℝ)^n * 2 := by
  let s := univ.filter fun j : Fin l => n ≤ j.val
  let d (j : Fin l) := j.val - n
  have hinj : Set.InjOn d s := by
    intro i hi j hj he
    have hi' : n ≤ i.val := (mem_filter.mp hi).2
    have hj' : n ≤ j.val := (mem_filter.mp hj).2
    apply Fin.ext
    unfold d at he
    omega
  have hg : ∑ k ∈ s.image d, ((1:ℝ)/2)^k ≤ 2 := by
    have hs : s.image d ⊆ range l := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt)
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
    rw [geom_sum_eq (by norm_num), div_eq_mul_inv]
    norm_num
    linarith only [show 0 ≤ ((1:ℝ)/2)^l by positivity]
  rw [sum_image hinj] at hg
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun j hj => ?_)
  have h : n ≤ j.val := (mem_filter.mp hj).2
  unfold d
  rw [coin, ← one_div_pow, ← one_div_pow, ← pow_add, Nat.add_sub_of_le h]

/-- By symmetry, the two triangles are bounded by twice the upper triangle.
Along each row of that triangle the dependence on `j` is geometric. -/
private lemma sum_levels_le {l : ℕ} (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : Fin l, ∑ j : Fin l, coin i * coin j * f (min i.val j.val)) ≤
      4 * ∑ i : Fin l, coin i * coin i * f i.val := by
  let g (i j : Fin l) := if i.val ≤ j.val then coin i * coin j * f i.val else 0
  have hg (i j : Fin l) : 0 ≤ g i j := by
    unfold g
    split
    · exact mul_nonneg (mul_nonneg (coin_nonneg i) (coin_nonneg j)) (hf _)
    · exact le_rfl
  have hpair (i j : Fin l) : coin i * coin j * f (min i.val j.val) ≤ g i j + g j i := by
    rcases le_total i.val j.val with h|h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg (by unfold g; rw [if_pos h]) (hg j i)
    · rw [min_eq_right h, mul_comm (coin i), add_comm]
      exact le_add_of_le_of_nonneg (by unfold g; rw [if_pos h]) (hg i j)
  have htri : ∑ i, ∑ j, g i j ≤ 2 * ∑ i : Fin l, coin i * coin i * f i.val := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ = (coin i * f i.val) * ∑ j : Fin l with i.val ≤ j.val, coin j := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        unfold g
        split <;> ring
      _ ≤ (coin i * f i.val) * (coin i * 2) :=
        mul_le_mul_of_nonneg_left (coin_tail l i.val) (mul_nonneg (coin_nonneg i) (hf _))
      _ = _ := by ring
  calc
    _ ≤ ∑ i, ∑ j, (g i j + g j i) := sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g i j) := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => g j i)]
    _ ≤ _ := by linarith only [htri]

theorem level_bounds {w z l : ℕ} (hw : 2 ≤ w) (hz : w ≤ z) (hl : 1 ≤ l) :
    (l:ℝ) * Sift.den w * log z / 2 ≤ lin w z l ∧
    Sift.den w * log z / 2 ≤ quad w z l ∧ quad w z l ≤ 500 * Sift.den w * log z ∧
    cost w z l ≤ 500 * l * Sift.den w * log z := by
  have hload (i : ℕ) : 0 ≤ load w z i := prod_nonneg fun _ _ => by positivity
  have hd : 0 ≤ Sift.den w * log z := mul_nonneg (Sift.den_pos w).le (log_natCast_nonneg _)
  have h (i : Fin l) : Sift.den w * log z / 2 ≤ coin i * load w z i.val ∧
      coin i * load w z i.val ≤ 56 * Sift.den w * log z := by
    obtain ⟨h₁, h₂⟩ := load_bounds hw hz i.val
    constructor
    · convert! mul_le_mul_of_nonneg_left h₁ (coin_nonneg i) using 1
      unfold coin
      field_simp
    · convert! mul_le_mul_of_nonneg_left h₂ (coin_nonneg i) using 1
      unfold coin
      field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = ∑ _i : Fin l, Sift.den w * log z / 2 := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => (h i).1
  · let k : Fin l := ⟨0, hl⟩
    have hp (i j : Fin l) : 0 ≤ coin i * coin j * load w z (min i.val j.val) :=
      mul_nonneg (mul_nonneg (coin_nonneg i) (coin_nonneg j)) (hload _)
    calc
      _ ≤ coin k * coin k * load w z (min k.val k.val) := by
        simpa [coin, k] using (load_bounds hw hz 0).1
      _ ≤ ∑ j : Fin l, coin k * coin j * load w z (min k.val j.val) :=
        single_le_sum (fun j _ => hp k j) (mem_univ k)
      _ ≤ quad w z l := single_le_sum (fun i _ => sum_nonneg (fun j _ => hp i j)) (mem_univ k)
  · have hc : ∑ i : Fin l, coin i ≤ 2 := by simpa using coin_tail l 0
    calc
      _ ≤ 4 * ∑ i : Fin l, coin i * coin i * load w z i.val := sum_levels_le _ hload
      _ ≤ 4 * ∑ i : Fin l, coin i * (56 * Sift.den w * log z) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h i).2 (coin_nonneg i)
      _ ≤ _ := by
        rw [← sum_mul]
        linarith only [mul_le_mul_of_nonneg_right hc hd, hd]
  · calc
      _ ≤ 4 * ∑ i : Fin l, coin i * coin i * (load w z i.val * (2:ℝ)^i.val) := by
        simpa only [cost, ← mul_assoc] using
          sum_levels_le (l := l) (fun k => load w z k * (2:ℝ)^k)
            (fun k => mul_nonneg (hload k) (by positivity))
      _ ≤ 4 * ∑ _i : Fin l, 56 * Sift.den w * log z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
        convert! (h i).2 using 1
        unfold coin
        field_simp
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith only [mul_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) hd]

end Erdos5.Av
