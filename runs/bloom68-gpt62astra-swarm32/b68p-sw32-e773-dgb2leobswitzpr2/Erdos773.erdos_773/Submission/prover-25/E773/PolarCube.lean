import Submission.E773.PolarDefs

/-!
# Row cubes in a dense square

For a row scale `J`, try the multiples of `⌊J/(4D)⌋` up to the `4D`-th,
where `1/D` is the density. The corresponding translates of points having
no forward partner are pairwise disjoint, but fit in a double-width box.
Thus many starts admit a partner, and one of the `4D` gaps works frequently.
-/

namespace E773.Polar7

private theorem card_pos_interval (M : ℕ) : (pos M).card = M := by
  simp [pos, Int.card_Icc]

private def starts (E : Finset (ℤ × ℤ)) (a : ℤ) : Finset (ℤ × ℤ) :=
  E.filter fun p => (p.1 + a, p.2) ∈ E

private theorem starts_subset (E : Finset (ℤ × ℤ)) (a : ℤ) : starts E a ⊆ E :=
  Finset.filter_subset _ _

/-- A single gap on a prescribed scale, with density measured back in the
original square (not in a thin subbox). -/
private theorem axis_gap {M D J : ℕ} {E : Finset (ℤ × ℤ)}
    (hD : 0 < D) (hJ : 4 * D ≤ J) (hJM : J ≤ M)
    (hE : E ⊆ pos M ×ˢ pos M) (hd : M ^ 2 ≤ D * E.card) :
    ∃ a ∈ pos J, (J : ℤ) ≤ (8 * D : ℕ) * a ∧
      M ^ 2 ≤ (8 * D ^ 2) * (starts E a).card := by
  let L := 4 * D
  let q := J / L
  have hL : 0 < L := by dsimp [L]; omega
  have hq : 0 < q := Nat.div_pos hJ hL
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hfloor : (L : ℤ) * q ≤ J := by exact_mod_cast Nat.mul_div_le J L
  have hceil : (J : ℤ) ≤ (8 * D : ℕ) * (q : ℤ) := by
    exact_mod_cast (calc
      J ≤ L * (q + 1) := (Nat.lt_mul_div_succ J hL).le
      _ ≤ L * (q + q) := Nat.mul_le_mul_left _ (by omega)
      _ = (8 * D) * q := by dsimp only [L]; ring)
  have bounds {j : ℤ} (hj : j ∈ pos L) : j * q ∈ pos J ∧ (J : ℤ) ≤ (8 * D : ℕ) * (j * q) := by
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    have hjq : (q : ℤ) ≤ j * q := by
      simpa using mul_le_mul_of_nonneg_right hj1 (show (0 : ℤ) ≤ q by omega)
    exact ⟨Finset.mem_Icc.mpr ⟨hq1.trans hjq,
      (mul_le_mul_of_nonneg_right hjL (by omega)).trans hfloor⟩,
      hceil.trans (mul_le_mul_of_nonneg_left hjq (by positivity))⟩
  let U := (pos L).biUnion fun i => starts E (i * q)
  let B := E \ U
  have hUE : U ⊆ E := Finset.biUnion_subset.mpr fun i _ => starts_subset _ _
  have isolated {p : ℤ × ℤ} (hp : p ∈ B) {j : ℤ} (hj : j ∈ pos L) :
      (p.1 + j * q, p.2) ∉ E := by
    obtain ⟨hpE, hpU⟩ := Finset.mem_sdiff.mp hp
    intro hh
    exact hpU (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hpE, hh⟩⟩)
  have ordered {p p' : ℤ × ℤ} {i i' : ℤ} (hp : p ∈ B) (hp' : p' ∈ B)
      (hi : i ∈ pos L) (hi' : i' ∈ pos L)
      (hr : p.1 + i * q = p'.1 + i' * q) (hc : p.2 = p'.2) : i ≤ i' := by
    by_contra! hh
    have hiL := (Finset.mem_Icc.mp hi).2
    have hi1 := (Finset.mem_Icc.mp hi').1
    have hj : i - i' ∈ pos L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : (p.1 + (i - i') * q, p.2) = p' := Prod.ext (by dsimp; linear_combination hr) hc
    exact isolated hp hj (heq ▸ (Finset.mem_sdiff.mp hp').1)
  have pack : (B ×ˢ pos L).card ≤ (pos (2 * M) ×ˢ pos M).card := by
    refine Finset.card_le_card_of_injOn
      (fun z : (ℤ × ℤ) × ℤ => (z.1.1 + z.2 * q, z.1.2)) ?_ ?_
    · rintro ⟨p, i⟩ hpi
      obtain ⟨hp, hi⟩ := Finset.mem_product.mp hpi
      obtain ⟨hr, hc⟩ := Finset.mem_product.mp (hE (Finset.mem_sdiff.mp hp).1)
      obtain ⟨hr1, hrM⟩ := Finset.mem_Icc.mp hr
      obtain ⟨hs1, hsJ⟩ := Finset.mem_Icc.mp (bounds hi).1
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp at *; omega, by dsimp at *; omega⟩, hc⟩
    · rintro ⟨p, i⟩ hpi ⟨p', i'⟩ hpi' he
      obtain ⟨hp, hi⟩ := Finset.mem_product.mp hpi
      obtain ⟨hp', hi'⟩ := Finset.mem_product.mp hpi'
      have hr : p.1 + i * q = p'.1 + i' * q := congrArg Prod.fst he
      have hc := congrArg Prod.snd he
      change p.2 = p'.2 at hc
      have hii : i = i' :=
        le_antisymm (ordered hp hp' hi hi' hr hc) (ordered hp' hp hi' hi hr.symm hc.symm)
      subst i'
      exact Prod.ext (Prod.ext (add_right_cancel hr) hc) rfl
  have hpack : B.card * L ≤ 2 * M ^ 2 := by
    simpa only [Finset.card_product, card_pos_interval, sq, Nat.mul_assoc] using pack
  have hsum : B.card + U.card = E.card := Finset.card_sdiff_add_card_eq_card hUE
  have hbig : M ^ 2 ≤ 2 * D * U.card := by
    rw [← hsum, Nat.mul_add] at hd
    dsimp only [L] at hpack
    nlinarith only [hd, hpack]
  obtain ⟨i, hi, hmax⟩ := (pos L).exists_max_image (fun j => (starts E (j * q)).card)
    (Finset.card_pos.mp (by rwa [card_pos_interval]))
  have hu : U.card ≤ L * (starts E (i * q)).card := by
    simpa only [card_pos_interval] using
      Finset.card_biUnion_le_card_mul (pos L) (fun j => starts E (j * q)) _ hmax
  refine ⟨i * q, (bounds hi).1, (bounds hi).2, ?_⟩
  calc
    M ^ 2 ≤ 2 * D * U.card := hbig
    _ ≤ 2 * D * (L * (starts E (i * q)).card) := Nat.mul_le_mul_left _ hu
    _ = _ := by dsimp only [L]; ring

private def cubeOn (E F : Finset (ℤ × ℤ)) (w : List ℤ) : Prop :=
  ∀ p ∈ F, ∀ h ∈ shifts w, (p.1 + h, p.2) ∈ E

private theorem cubeOn_step {E F : Finset (ℤ × ℤ)} {w : List ℤ} (hf : cubeOn E F w) (a : ℤ) :
    cubeOn E (starts F a) (a :: w) := by
  intro p hp h hh
  obtain ⟨hp₀, hp₁⟩ := Finset.mem_filter.mp hp
  rcases Finset.mem_union.mp hh with hh | hh
  · exact hf _ hp₀ h hh
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hh
    simpa only [add_assoc] using hf _ hp₁ u hu

/-- Prepend one offset to a cube, controlling both scale and density by powers
of the original `K`. The new density exponent is `2*b+3`. -/
private theorem prepend_gap {M K J b C : ℕ} {E F : Finset (ℤ × ℤ)} {w : List ℤ}
    (hK : 2 ≤ K) (hb : b + 3 ≤ C) (hJ : K ^ C ≤ J) (hJM : J ≤ M)
    (hF : F ⊆ pos M ×ˢ pos M) (hd : M ^ 2 ≤ K ^ b * F.card) (hf : cubeOn E F w) :
    ∃ a ∈ pos J, (J : ℤ) ≤ (K ^ C : ℕ) * a ∧ ∃ G ⊆ pos M ×ˢ pos M,
      M ^ 2 ≤ K ^ (2 * b + 3) * G.card ∧ cubeOn E G (a :: w) := by
  have h8 : 8 ≤ K ^ 3 := (show 8 ≤ (2 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hK _)
  have hcoef : 8 * K ^ b ≤ K ^ C := calc
    8 * K ^ b ≤ K ^ 3 * K ^ b := Nat.mul_le_mul_right _ h8
    _ = K ^ (b + 3) := by rw [pow_add, mul_comm]
    _ ≤ K ^ C := Nat.pow_le_pow_right (by omega) hb
  obtain ⟨a, ha, hl, hnew⟩ := axis_gap (D := K ^ b) (Nat.pow_pos (by omega))
    ((Nat.mul_le_mul_right (K ^ b) (by decide : 4 ≤ 8)).trans (hcoef.trans hJ)) hJM hF hd
  have hdcoef : 8 * (K ^ b) ^ 2 ≤ K ^ (2 * b + 3) := calc
    8 * (K ^ b) ^ 2 ≤ K ^ 3 * (K ^ b) ^ 2 := Nat.mul_le_mul_right _ h8
    _ = K ^ (2 * b + 3) := by rw [← pow_mul, Nat.mul_comm b 2, pow_add, mul_comm]
  have ha₀ : 0 ≤ a := le_trans (by decide : (0 : ℤ) ≤ 1) (Finset.mem_Icc.mp ha).1
  refine ⟨a, ha, hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcoef) ha₀),
    starts F a, (starts_subset _ _).trans hF, hnew.trans (Nat.mul_le_mul_right _ hdcoef),
    cubeOn_step hf a⟩

/-- One base row of a dense subset of the original square. -/
private theorem extract_cols {M D : ℕ} {F : Finset (ℤ × ℤ)}
    (hM : 0 < M) (hF : F ⊆ pos M ×ˢ pos M) (hd : M ^ 2 ≤ D * F.card) :
    ∃ d ∈ pos M, ∃ cols ⊆ pos M, M ≤ D * cols.card ∧ ∀ e ∈ cols, (d, e) ∈ F := by
  let cols (j : ℤ) := (pos M).filter fun e => (j, e) ∈ F
  obtain ⟨d, hdM, hmax⟩ := (pos M).exists_max_image (fun j => (cols j).card)
    (Finset.card_pos.mp (by rwa [card_pos_interval]))
  have hcov : F ⊆ (pos M).biUnion (fun j => {j} ×ˢ cols j) := by
    intro p hp
    obtain ⟨hr, hc⟩ := Finset.mem_product.mp (hF hp)
    exact Finset.mem_biUnion.mpr ⟨p.1, hr,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hc, hp⟩⟩⟩
  have hcard : F.card ≤ M * (cols d).card := by
    have hrow (j : ℤ) (hj : j ∈ pos M) : (({j} : Finset ℤ) ×ˢ cols j).card ≤ (cols d).card := by
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact hmax j hj
    have hu := Finset.card_biUnion_le_card_mul (pos M) (fun j => ({j} : Finset ℤ) ×ˢ cols j)
      (cols d).card hrow
    rw [card_pos_interval] at hu
    exact (Finset.card_le_card hcov).trans hu
  refine ⟨d, hdM, cols d, Finset.filter_subset _ _, ?_, fun e he => (Finset.mem_filter.mp he).2⟩
  apply Nat.le_of_mul_le_mul_right (c := M) _ hM
  calc
    M * M = M ^ 2 := (sq _).symm
    _ ≤ D * (M * (cols d).card) := hd.trans (Nat.mul_le_mul_left _ hcard)
    _ = _ := by ring

/-- Explicit uniform exponent version. Even the common base row belongs to `pos M`.
The two short gaps use the scale `K^C`; the two long gaps use `M`. -/
theorem dense_row_cube_at {C M K S : ℕ} {E : Finset (ℤ × ℤ)} (hC : 125 ≤ C)
    (hK : 2 ≤ K) (hE : E ⊆ pos M ×ˢ pos M) (hd : M ^ 2 ≤ K * E.card)
    (hS : K ^ C ≤ S) (hSM : S ≤ M) :
    ∃ d ∈ pos M, ∃ v s t m n : ℤ, ∃ Ecols : Finset ℤ,
      Ecols ⊆ pos M ∧ M ≤ K ^ C * Ecols.card ∧
      v ∈ pos S ∧ (S : ℤ) ≤ (K ^ C : ℕ) * v ∧ s ∈ pos (K ^ C) ∧ t ∈ pos (K ^ C) ∧
      m ∈ pos M ∧ (M : ℤ) ≤ (K ^ C : ℕ) * m ∧ n ∈ pos M ∧ (M : ℤ) ≤ (K ^ C : ℕ) * n ∧
      ∀ e ∈ Ecols, ∀ h ∈ shifts [v, s, t, m, n], (d + h, e) ∈ E := by
  have hKM := hS.trans hSM
  have hM : 0 < M := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < K)) hKM
  have h₀ : cubeOn E E [] := by
    intro p hp h hh
    have h0 : h = 0 := Finset.mem_singleton.mp hh
    simpa [h0] using hp
  obtain ⟨n, hn, hnL, F₁, hF₁, hD₁, hc₁⟩ :=
    prepend_gap (b := 1) hK (by omega) hKM le_rfl hE (by simpa using hd) h₀
  obtain ⟨m, hm, hmL, F₂, hF₂, hD₂, hc₂⟩ :=
    prepend_gap (b := 5) hK (by omega) hKM le_rfl hF₁ hD₁ hc₁
  obtain ⟨t, ht, _, F₃, hF₃, hD₃, hc₃⟩ :=
    prepend_gap (b := 13) hK (by omega) (le_refl (K ^ C)) hKM hF₂ hD₂ hc₂
  obtain ⟨s, hs, _, F₄, hF₄, hD₄, hc₄⟩ :=
    prepend_gap (b := 29) hK (by omega) (le_refl (K ^ C)) hKM hF₃ hD₃ hc₃
  obtain ⟨v, hv, hvL, F₅, hF₅, hD₅, hc₅⟩ :=
    prepend_gap (b := 61) hK (by omega) hS hSM hF₄ hD₄ hc₄
  have hd₅ : M ^ 2 ≤ K ^ C * F₅.card := hD₅.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hC))
  obtain ⟨d, hdM, cols, hcols, hcnt, hall⟩ := extract_cols hM hF₅ hd₅
  exact ⟨d, hdM, v, s, t, m, n, cols, hcols, hcnt, hv, hvL, hs, ht, hm, hmL, hn, hnL,
    fun e he h hh => hc₅ (d, e) (hall e he) h hh⟩

/-- A dense square contains a five-step row cube on many common columns,
with one prescribed-scale step, two polynomial steps and two full-scale steps. -/
theorem dense_row_cube : ∃ C : ℕ, ∀ {M K S : ℕ} {E : Finset (ℤ × ℤ)},
    2 ≤ K → E ⊆ pos M ×ˢ pos M → M ^ 2 ≤ K * E.card → K ^ C ≤ S → S ≤ M →
    ∃ d v s t m n : ℤ, ∃ Ecols : Finset ℤ,
      Ecols ⊆ pos M ∧ M ≤ K ^ C * Ecols.card ∧
      v ∈ pos S ∧ (S : ℤ) ≤ (K ^ C : ℕ) * v ∧ s ∈ pos (K ^ C) ∧ t ∈ pos (K ^ C) ∧
      m ∈ pos M ∧ (M : ℤ) ≤ (K ^ C : ℕ) * m ∧ n ∈ pos M ∧ (M : ℤ) ≤ (K ^ C : ℕ) * n ∧
      ∀ e ∈ Ecols, ∀ h ∈ shifts [v, s, t, m, n], (d + h, e) ∈ E := by
  refine ⟨125, ?_⟩
  intro M K S E hK hE hd hS hSM
  obtain ⟨d, _, v, s, t, m, n, cols, hcols⟩ := dense_row_cube_at le_rfl hK hE hd hS hSM
  exact ⟨d, v, s, t, m, n, cols, hcols⟩

end E773.Polar7
