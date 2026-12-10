import FormalConjecturesUtil

/-! # The integer-grid upper bound on the minimum number of distinct distances -/

open scoped EuclideanGeometry

namespace Erdos1083

private def gridEmb (d k : ℕ) : (Fin d → Fin (k+1)) ↪ ℝ^d where
  toFun a := WithLp.toLp 2 (fun i ↦ ((a i).val : ℝ))
  inj' := by
    intro a b h
    have h' := WithLp.toLp_injective 2 h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h' i

private lemma cast_nat_dist (a b : ℕ) : dist (a : ℝ) (b : ℝ) = (Nat.dist a b : ℝ) := by
  rw [Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]

private lemma grid_dist_mem (d k : ℕ) (a b : Fin d → Fin (k+1))
    (h : gridEmb d k a ≠ gridEmb d k b) :
    dist (gridEmb d k a) (gridEmb d k b) ∈
      (Finset.Ioc 0 (d*k^2)).image (fun n : ℕ ↦ Real.sqrt n) := by
  classical
  let m := ∑ i, (Nat.dist (a i) (b i))^2
  have he : dist (gridEmb d k a) (gridEmb d k b) = Real.sqrt m := by
    rw [EuclideanSpace.dist_eq]
    change Real.sqrt (∑ i, dist ((a i).val : ℝ) ((b i).val : ℝ) ^ 2) = _
    simp only [cast_nat_dist, m, Nat.cast_sum, Nat.cast_pow]
  refine Finset.mem_image.mpr ⟨m, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, he.symm⟩
  · by_contra! hm
    have : m = 0 := by omega
    exact dist_ne_zero.mpr h (by simp [he, this])
  · calc
      m ≤ ∑ _ : Fin d, k ^ 2 := Finset.sum_le_sum (fun i _ ↦ Nat.pow_le_pow_left (by
        have ha := (a i).isLt
        have hb := (b i).isLt
        dsimp [Nat.dist]
        omega) 2)
      _ = d*k^2 := by simp

/-- A subset of the integer coordinate cube of side `k` has at most `d*k²` nonzero distances. -/
theorem minimalDistinctDistances_grid_upper {d k n : ℕ} (hn : n ≤ (k+1)^d) :
    minimalDistinctDistances (ℝ^d) n ≤ d*k^2 := by
  classical
  let G := Finset.univ.map (gridEmb d k)
  have hG : G.card = (k+1)^d := by simp [G]
  obtain ⟨S, hS, hnS⟩ := Finset.exists_subset_card_eq (s := G) (hG.symm ▸ hn)
  apply (Nat.sInf_le (s := {m : ℕ | ∃ s : Finset (ℝ^d), s.card = n ∧ distinctDistances s = m})
    (m := distinctDistances S) ⟨S, hnS, rfl⟩).trans
  let T := (Finset.Ioc 0 (d*k^2)).image (fun n : ℕ ↦ Real.sqrt n)
  have hsub : distanceSet S ⊆ T := by
    rintro x hx
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp huv
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp (hS hu)
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp (hS hv)
    change gridEmb d k a = u at ha
    change gridEmb d k b = v at hb
    subst u; subst v
    exact grid_dist_mem d k a b hne
  calc
    distinctDistances S = (distanceSet S).card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (Finset.Ioc 0 (d*k^2)).card := Finset.card_image_le
    _ = d*k^2 := by simp

/-- The grid construction gives the conjectured upper exponent, with explicit constant `d`. -/
theorem minimalDistinctDistances_rpow_upper {d n : ℕ} (hd : 0 < d) :
    (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  let r : ℝ := (n : ℝ) ^ ((1:ℝ)/(d:ℝ))
  have hn : (0:ℝ) ≤ n := by positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 0 ≤ r := Real.rpow_nonneg hn _
  have hrd : r^d = n := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hn, one_div_mul_cancel (ne_of_gt hd'), Real.rpow_one]
  have hk : n ≤ (⌊r⌋₊+1)^d := by
    have hreal : (n : ℝ) ≤ ((⌊r⌋₊ : ℝ) + 1)^d := by
      rw [← hrd]
      exact pow_le_pow_left₀ hr (Nat.lt_floor_add_one r).le d
    exact_mod_cast hreal
  calc
    (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (d : ℝ) * (⌊r⌋₊ : ℝ)^2 := by
      exact_mod_cast minimalDistinctDistances_grid_upper hk
    _ ≤ (d : ℝ) * r^2 := by
      gcongr
      exact Nat.floor_le hr
    _ = (d : ℝ) * (n : ℝ) ^ ((2:ℝ)/(d : ℝ)) := by
      dsimp [r]
      rw [← Real.rpow_mul_natCast hn]
      push_cast
      ring_nf

end Erdos1083