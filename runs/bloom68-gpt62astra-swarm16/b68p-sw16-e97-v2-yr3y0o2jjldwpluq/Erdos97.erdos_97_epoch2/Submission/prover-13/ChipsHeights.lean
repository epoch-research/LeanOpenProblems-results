import FormalConjecturesUtil

/-! # Separated labels for the middle two layers of the subset lattice

The largest differing digit dominates both the coordinate and the height. -/

namespace E97Heights

noncomputable section

abbrev X (s : Finset (Fin 13)) : ℝ := ∑ i ∈ s, (10:ℝ)^i.val
abbrev H (s : Finset (Fin 13)) : ℝ := ∑ i ∈ s, (100:ℝ)^i.val

private theorem prefixX (k : Fin 13) : 5 * X (Finset.Iio k) ≤ (10:ℝ)^k.val := by
  have h : ∀ k : Fin 13, 5 * (∑ i ∈ Finset.Iio k, (10:ℕ)^i.val) ≤ 10^k.val := by decide
  unfold X
  exact_mod_cast h k

private theorem prefixH (k : Fin 13) : 50 * H (Finset.Iio k) ≤ (100:ℝ)^k.val := by
  have h : ∀ k : Fin 13, 50 * (∑ i ∈ Finset.Iio k, (100:ℕ)^i.val) ≤ 100^k.val := by decide
  unfold H
  exact_mod_cast h k

private theorem prefixH' (k : Fin 13) : 50 * H (Finset.Iic k) ≤ 51 * (100:ℝ)^k.val := by
  have h : ∀ k : Fin 13, 50 * (∑ i ∈ Finset.Iic k, (100:ℕ)^i.val) ≤ 51 * 100^k.val := by decide
  unfold H
  exact_mod_cast h k

private theorem monoX {s t : Finset (Fin 13)} (h : s ⊆ t) : X s ≤ X t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

private theorem monoH {s t : Finset (Fin 13)} (h : s ⊆ t) : H s ≤ H t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

private theorem split {s t : Finset (Fin 13)} (k : Fin 13) (ks : k ∈ s \ t)
    (h1 : s \ t ⊆ Finset.Iic k) (h2 : t \ s ⊆ Finset.Iio k) :
    X t < X s ∧ H t < H s ∧ |H s - H t| < 2*(X s - X t)^2 := by
  have xlo : (10:ℝ)^k.val ≤ X (s \ t) := Finset.single_le_sum (f := fun i : Fin 13 => (10:ℝ)^i.val) (by intros; positivity) ks
  have zlo : (100:ℝ)^k.val ≤ H (s \ t) := Finset.single_le_sum (f := fun i : Fin 13 => (100:ℝ)^i.val) (by intros; positivity) ks
  have xhi := (monoX h2)
  have zhi := (monoH h2)
  have pX := prefixX k
  have pH := prefixH k
  have qH := prefixH' k
  have qlo := monoH h1
  have hxy : X (s \ t) - X (t \ s) = X s - X t := Finset.sum_sdiff_sub_sum_sdiff
  have hzz : H (s \ t) - H (t \ s) = H s - H t := Finset.sum_sdiff_sub_sum_sdiff
  have hnn : 0 ≤ H (t \ s) := Finset.sum_nonneg (by intros; positivity)
  have xpos : 0 < (10:ℝ)^k.val := by positivity
  have zpos : 0 < (100:ℝ)^k.val := by positivity
  have xt : (4/5:ℝ) * 10^k.val ≤ X s - X t := by linarith
  have zt : 0 < H s - H t := by linarith
  have xxt := pow_le_pow_left₀ (show 0 ≤ (4/5:ℝ)*10^k.val by positivity) xt 2
  have eqsq : (100:ℝ)^k.val = ((10:ℝ)^k.val)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_of_pos zt]; rw [eqsq] at qH zpos
  nlinarith only [hzz, qH, qlo, xxt, hnn, zpos]

private theorem main_pair {s t : Finset (Fin 13)} (hst : s ≠ t) :
    X s ≠ X t ∧ H s ≠ H t ∧ |H s - H t| < 2*(X s - X t)^2 := by
  let D := (s \ t) ∪ (t \ s)
  have hd : D.Nonempty := by
    by_contra! h
    apply hst; ext j
    have hj : j ∉ D := by simp [h]
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hj
    tauto
  let k := D.max' hd
  have hle : ∀ j ∈ D, j ≤ k := fun j hj => D.le_max' j hj
  have hk : k ∈ s \ t ∨ k ∈ t \ s := Finset.mem_union.mp (D.max'_mem hd)
  have h₁ : s \ t ⊆ Finset.Iic k := fun j hj => Finset.mem_Iic.mpr (hle j (Finset.mem_union_left _ hj))
  have h₂ : t \ s ⊆ Finset.Iic k := fun j hj => Finset.mem_Iic.mpr (hle j (Finset.mem_union_right _ hj))
  rcases hk with hk|hk
  · have ha := split k hk h₁ (fun j hj => Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.mem_Iic.mp (h₂ hj)) (by
        rintro rfl; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hj).1)))
    exact ⟨ha.1.ne', ha.2.1.ne', ha.2.2⟩
  · have ha := split k hk h₂ (fun j hj => Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.mem_Iic.mp (h₁ hj)) (by
        rintro rfl; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hj).1)))
    exact ⟨ha.1.ne, ha.2.1.ne, by rw [abs_sub_comm, ← neg_sub (X t), neg_sq]; exact ha.2.2⟩

theorem X_injective : Function.Injective X := fun _ _ e => by_contra fun h => (main_pair h).1 e

theorem H_injective : Function.Injective H := fun _ _ e => by_contra fun h => (main_pair h).2.1 e

theorem gap {s t : Finset (Fin 13)} (hst : s ≠ t) : |H s - H t| < 2*(X s - X t)^2 :=
  (main_pair hst).2.2

theorem H_pos {s : Finset (Fin 13)} (hs : s.Nonempty) : 0 < H s :=
  Finset.sum_pos (by intros; positivity) hs

theorem X_erase {s : Finset (Fin 13)} {i : Fin 13} (hi : i ∈ s) :
    X s - X (s.erase i) = (10:ℝ)^i.val := by
  linarith [s.sum_erase_add (fun j => (10:ℝ)^j.val) hi]

theorem H_erase {s : Finset (Fin 13)} {i : Fin 13} (hi : i ∈ s) :
    H s - H (s.erase i) = ((10:ℝ)^i.val)^2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num only [show (10:ℝ)^2=100 by norm_num]
  linarith [s.sum_erase_add (fun j => (100:ℝ)^j.val) hi]

end
end E97Heights
