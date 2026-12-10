import Submission.PairDefs

/-! # A lower bound for the reflected prime weights

Within a class of fixed `vₚ(2x)`, count equal and opposite residues at each
of the next `K` prime-power levels. Their difference recovers `delta` off
the diagonal, and their total over the whole square is nonnegative.
-/

namespace Erdos126

open Finset

private def doubleVal (p x : ℕ) : ℕ := (x + x).factorization p

private lemma residue_eq_iff {p x y : ℕ} (hp : p.Prime) (hxy : x ≠ y) (t : ℕ) :
    ((x : ZMod (p ^ t)) = (y : ZMod (p ^ t))) ↔ t ≤ (Nat.dist x y).factorization p := by
  rw [ZMod.natCast_eq_natCast_iff, ← hp.pow_dvd_iff_le_factorization (mt Nat.eq_of_dist_eq_zero hxy)]
  rcases le_total x y with h | h
  · rw [Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]

private lemma residue_neg_iff {p x y : ℕ} (hp : p.Prime) (h : x + y ≠ 0) (t : ℕ) :
    ((x : ZMod (p ^ t)) = -(y : ZMod (p ^ t))) ↔ t ≤ (x + y).factorization p := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    hp.pow_dvd_iff_le_factorization h]

private lemma self_neg_iff_both {G : Type*} [AddGroup G] {a b : G} (h : a = b ∨ a = -b) :
    a = -a ↔ a = b ∧ a = -b := by
  rcases h with h | h <;> subst a <;> simp

/-- When the two valuations differ, the last level at which both tests succeed
is precisely the valuation of `2x`. -/
private lemma doubleVal_eq_min {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hxy : x ≠ y)
    (hne : (Nat.dist x y).factorization p ≠ (x + y).factorization p) :
    doubleVal p x = min ((Nat.dist x y).factorization p) ((x + y).factorization p) := by
  let d := (Nat.dist x y).factorization p
  let a := (x + y).factorization p
  change d ≠ a at hne
  change doubleVal p x = min d a
  have level (t : ℕ) (h : t ≤ d ∨ t ≤ a) : t ≤ doubleVal p x ↔ t ≤ d ∧ t ≤ a := by
    have hd := residue_eq_iff hp hxy t
    have ha := residue_neg_iff (x := x) (y := y) hp (by omega) t
    change _ ↔ t ≤ d at hd
    change _ ↔ t ≤ a at ha
    rw [← hd, ← ha] at h
    exact (residue_neg_iff (x := x) (y := x) hp (by omega) t).symm.trans
      ((self_neg_iff_both h).trans (and_congr hd ha))
  have h₀ := (level (min d a) (.inl (min_le_left ..))).2 ⟨min_le_left .., min_le_right ..⟩
  have h₁ := level (min d a + 1) (by omega)
  omega

private noncomputable def residueKernel (q x y : ℕ) : ℝ :=
  (if (x : ZMod q) = (y : ZMod q) then 1 else 0) -
    (if (x : ZMod q) = -(y : ZMod q) then 1 else 0)

private noncomputable def truncKernel (p K x y : ℕ) : ℝ :=
  if doubleVal p y = doubleVal p x then
    ∑ k ∈ range K, residueKernel (p ^ (doubleVal p x + k + 1)) x y
  else 0

private lemma count_levels {s n K : ℕ} (hn : n ≤ s + K) :
    (∑ k ∈ range K, if s + k + 1 ≤ n then (1 : ℝ) else 0) = ((n - s : ℕ) : ℝ) := by
  have hf : (range K).filter (fun k => s + k + 1 ≤ n) = range (n - s) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hf]
  simp

private lemma truncKernel_off {p K x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hK : |delta p x y| ≤ (K : ℤ)) :
    truncKernel p K x y = (delta p x y : ℝ) := by
  let d := (Nat.dist x y).factorization p
  let a := (x + y).factorization p
  have test (t : ℕ) : residueKernel (p ^ t) x y =
      (if t ≤ d then (1 : ℝ) else 0) - (if t ≤ a then 1 else 0) := by
    simp only [residueKernel, residue_eq_iff hp hxy, residue_neg_iff hp (show x + y ≠ 0 by omega), d, a]
  have hδ : (delta p x y : ℝ) = (d : ℝ) - (a : ℝ) := by simp [delta, d, a]
  rw [hδ]
  by_cases h : d = a
  · simp [truncKernel, test, h]
  · have hs : doubleVal p x = min d a := doubleVal_eq_min hp hx hxy h
    have hs' : doubleVal p y = min d a := by
      have h' : (Nat.dist y x).factorization p ≠ (y + x).factorization p := by
        simpa only [Nat.dist_comm y x, Nat.add_comm y x] using h
      simpa only [Nat.dist_comm y x, Nat.add_comm y x] using doubleVal_eq_min hp hy hxy.symm h'
    change |(d : ℤ) - (a : ℤ)| ≤ (K : ℤ) at hK
    obtain ⟨hlo, hhi⟩ := abs_le.mp hK
    simp only [truncKernel, hs, hs', if_true, test, sum_sub_distrib]
    rw [count_levels (show d ≤ min d a + K by omega), count_levels (show a ≤ min d a + K by omega),
      Nat.cast_sub (min_le_left d a), Nat.cast_sub (min_le_right d a)]
    ring

private lemma truncKernel_diag {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (K : ℕ) :
    truncKernel p K x x = (K : ℝ) := by
  have h (k : ℕ) : ¬ (doubleVal p x + k + 1 ≤ (x + x).factorization p) := by
    unfold doubleVal
    omega
  simp [truncKernel, residueKernel, residue_neg_iff hp (show x + x ≠ 0 by omega), h]

/-- The reflection energy is half a sum of squared count differences. -/
private lemma reflection_energy {ι : Type*} [Fintype ι] (σ : ι ≃ ι) (c : ι → ℝ) :
    0 ≤ ∑ u, c u * (c u - c (σ u)) := by
  have hσ : (∑ u, c (σ u) ^ 2) = ∑ u, c u ^ 2 := σ.sum_comp (fun u => c u ^ 2)
  have h := sum_nonneg (s := univ) (fun u _ => sq_nonneg (c u - c (σ u)))
  have he : (∑ u, (c u - c (σ u)) ^ 2) =
      2 * (∑ u, c u * (c u - c (σ u))) + (∑ u, c (σ u) ^ 2) - ∑ u, c u ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun u _ => by ring)
  rw [he, hσ, add_sub_cancel_right] at h
  linarith

private lemma residue_sum_nonneg (B : Finset ℕ) {q : ℕ} (hq : q ≠ 0) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, residueKernel q x y := by
  classical
  let : NeZero q := ⟨hq⟩
  let r (x : ℕ) : ZMod q := x
  let c (u : ZMod q) : ℝ := (B.filter (fun x => r x = u)).card
  have hc (u : ZMod q) : (∑ x ∈ B, if r x = u then (1 : ℝ) else 0) = c u := by
    rw [← sum_filter]
    simp [c]
  have col (y : ℕ) : (∑ x ∈ B, residueKernel q x y) = c (r y) - c (-(r y)) := by
    change (∑ x ∈ B, ((if r x = r y then (1 : ℝ) else 0) - (if r x = -(r y) then 1 else 0))) = _
    rw [sum_sub_distrib, hc, hc]
  rw [sum_comm]
  simp_rw [col]
  rw [← sum_fiberwise' B r (fun u => c u - c (-u))]
  simp only [sum_const, nsmul_eq_mul]
  exact reflection_energy (Equiv.neg (ZMod q)) c

private lemma trunc_sum_nonneg (B : Finset ℕ) {p : ℕ} (hp : p.Prime) (K : ℕ) :
    0 ≤ ∑ z ∈ B ×ˢ B, truncKernel p K z.1 z.2 := by
  rw [sum_product']
  have hmap (x : ℕ) (hx : x ∈ B) : doubleVal p x ∈ B.image (doubleVal p) :=
    mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmap (fun x => ∑ y ∈ B, truncKernel p K x y)]
  apply sum_nonneg
  intro s _
  let S := B.filter (fun x => doubleVal p x = s)
  have hrow (x : ℕ) (hx : x ∈ S) : (∑ y ∈ B, truncKernel p K x y) =
      ∑ y ∈ S, ∑ k ∈ range K, residueKernel (p ^ (s + k + 1)) x y := by
    have hv := (mem_filter.mp hx).2
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    rw [truncKernel, hv]
  change 0 ≤ ∑ x ∈ S, ∑ y ∈ B, truncKernel p K x y
  rw [sum_congr rfl hrow]
  calc
    0 ≤ ∑ k ∈ range K, ∑ x ∈ S, ∑ y ∈ S, residueKernel (p ^ (s + k + 1)) x y :=
      sum_nonneg fun k _ => residue_sum_nonneg S (pow_ne_zero _ hp.ne_zero)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

private lemma delta_lower (B : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hpos : ∀ x ∈ B, 0 < x) (K : ℕ)
    (hK : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → |delta p x y| ≤ (K : ℤ)) :
    -((B.card : ℝ) * K) ≤ ∑ z ∈ B.offDiag, (delta p z.1 z.2 : ℝ) := by
  have hd : (∑ z ∈ B.diag, truncKernel p K z.1 z.2) = (B.card : ℝ) * K := by
    calc
      _ = ∑ _z ∈ B.diag, (K : ℝ) := by
        apply sum_congr rfl
        intro z hz
        obtain ⟨hx, h⟩ := mem_diag.mp hz
        rw [← h]
        exact truncKernel_diag hp (hpos _ hx) K
      _ = _ := by simp
  have ho : (∑ z ∈ B.offDiag, truncKernel p K z.1 z.2) = ∑ z ∈ B.offDiag, (delta p z.1 z.2 : ℝ) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact truncKernel_off hp (hpos _ hx) (hpos _ hy) hne (hK _ hx _ hy hne)
  have hall := trunc_sum_nonneg B hp K
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag B), hd, ho] at hall
  linarith

/-- A uniform bound on each off-diagonal weight gives a lower bound linear in
`B.card` for the sum over all ordered off-diagonal pairs. -/
theorem reflected_lower (B : Finset ℕ) (p : ℕ) (hp : p.Prime)
    (hpos : ∀ x ∈ B, 0 < x) (L : ℝ) (hL : 0 ≤ L)
    (hbnd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → |weight p x y| ≤ L) :
    -((B.card : ℝ) * L) ≤ ∑ z ∈ B.offDiag, weight p z.1 z.2 := by
  let l := Real.log (p : ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hp.one_lt)
  let K := ⌊L / l⌋₊
  have hKL : (K : ℝ) * l ≤ L := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hL hl.le))
  have hK : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → |delta p x y| ≤ (K : ℤ) := by
    intro x hx y hy hxy
    have h := hbnd x hx y hy hxy
    change |(delta p x y : ℝ) * l| ≤ L at h
    rw [abs_mul, abs_of_pos hl] at h
    have hn : (delta p x y).natAbs ≤ K := Nat.le_floor (by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (le_div_iff₀ hl).mpr h)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  calc
    -((B.card : ℝ) * L) ≤ -((B.card : ℝ) * ((K : ℝ) * l)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg _))
    _ = -((B.card : ℝ) * K) * l := by rw [neg_mul, mul_assoc]
    _ ≤ (∑ z ∈ B.offDiag, (delta p z.1 z.2 : ℝ)) * l :=
      mul_le_mul_of_nonneg_right (delta_lower B hp hpos K hK) hl.le
    _ = ∑ z ∈ B.offDiag, weight p z.1 z.2 :=
      sum_mul B.offDiag (fun z => (delta p z.1 z.2 : ℝ)) l

end Erdos126
