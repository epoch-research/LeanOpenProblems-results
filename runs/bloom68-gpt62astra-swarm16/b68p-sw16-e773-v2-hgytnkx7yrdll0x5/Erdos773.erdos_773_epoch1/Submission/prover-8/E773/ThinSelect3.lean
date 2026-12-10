import Submission.E773.Base
import Submission.E773.Slicing3
import Submission.E773.GramDefs

/-!
# From a thin Gram term to many large root sums

The ordered second atom pair is evaluated at the exchanged slopes and
conjugated. Its four literal root cutoffs and all five coefficients are
retained. `Slicing3.rootSum` is unnormalized; `Gram.thin` divides by `U²`,
where `U = longU Y`, not by `rootN Y` squared.
-/

namespace E773.ThinSelect3

open Finset Gram Slicing3
noncomputable section

/-- Coefficient of `x²`. The abbreviations use the actual ordered Gram pair moments. -/
abbrev A (b c : Pair) (m n : ℕ) : ℝ := sig b * (m:ℝ)^2 - sig c * (n:ℝ)^2
/-- Coefficient of `v²`. -/
abbrev B (b c : Pair) (m n : ℕ) : ℝ := sig b * (n:ℝ)^2 - sig c * (m:ℝ)^2
/-- Coefficient of `x*v`; `tau` itself already contains the factor of two. -/
abbrev C (b c : Pair) (m n : ℕ) : ℝ := (tau b - tau c) * m * n
/-- Coefficient of `x`. -/
abbrev P (b c : Pair) (m n : ℕ) : ℝ := linP b * m - linP c * n
/-- Coefficient of `v`. -/
abbrev R (b c : Pair) (m n : ℕ) : ℝ := linH b * n - linH c * m

/-- Shorthand only: this is literally the existing, unnormalized `rootSum`. -/
abbrev atomRootSum (Y m n : ℕ) (b c : Pair) : ℂ :=
  rootSum Y m n (A b c m n) (B b c m n) (C b c m n) (P b c m n) (R b c m n)

/-- The real clipped atom tests exactly the *punctured* integer root box,
including both endpoints. -/
theorem cut_int_eq_rootInd (Y : ℕ) (z : ℤ) : cut Y (z:ℝ) = rootInd Y z := by
  have h : ((z:ℝ) ≠ 0 ∧ |(z:ℝ)| ≤ (rootN Y:ℝ)) ↔ z ∈ rootBox Y := by
    simp only [abs_le, rootBox, mem_erase, intBox, mem_Icc]
    norm_cast
  simp only [cut, rootInd, h]

private lemma star_rootInd (Y : ℕ) (z : ℤ) : star (rootInd Y z) = rootInd Y z := by
  unfold rootInd
  split <;> simp

private lemma e_add' (a b : ℝ) : e (a+b) = e a * e b := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma star_e (a : ℝ) : star (e a) = e (-a) := by
  rw [Complex.star_def]
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

/-- Exact phase expansion before the four support indicators are inserted. -/
theorem four_chirps (m n : ℕ) (b c : Pair) (x v : ℤ) :
    (chirp b.1.1 b.1.2 (L1 m n x v) * chirp b.2.1 b.2.2 (L2 m n x v)) *
      star (chirp c.1.1 c.1.2 (L3 m n x v) * chirp c.2.1 c.2.2 (L4 m n x v)) =
    e (quad (A b c m n) (B b c m n) (C b c m n) (P b c m n) (R b c m n) x v) := by
  unfold chirp
  rw [← e_add', ← e_add', star_e, ← e_add']
  congr 1
  simp only [quad, A, B, C, P, R, sig, tau, linP, linH, L1, L2, L3, L4,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

/-- Pointwise identity for the actual summand of `Gram.thin`; even equal
slopes and zero roots are covered. There is no distinct-absolute-roots mask. -/
theorem pairAt_mul_star (Y m n : ℕ) (b c : Pair) (x v : ℤ) :
    pairAt Y m n b x v * star (pairAt Y n m c x v) =
    rootInd Y (L1 m n x v) * rootInd Y (L2 m n x v) *
      rootInd Y (L3 m n x v) * rootInd Y (L4 m n x v) *
      e (quad (A b c m n) (B b c m n) (C b c m n) (P b c m n) (R b c m n) x v) := by
  rw [← four_chirps]
  simp only [pairAt, Gram.val, cut_int_eq_rootInd, star_mul', star_rootInd,
    show L1 n m = L3 m n from rfl, show L2 n m = L4 m n from rfl]
  ac_rfl

/-- Literal, unnormalized sum identity, before any division. -/
theorem thin_numerator_eq_rootSum (Y m n : ℕ) (b c : Pair) :
    (∑ x ∈ paramBox Y, ∑ v ∈ paramBox Y, pairAt Y m n b x v * star (pairAt Y n m c x v)) =
    atomRootSum Y m n b c := by
  simp only [atomRootSum, pairAt_mul_star, rootSum_eq_product]

/-- Exact complex identity. No positivity hypothesis is needed, even for the normalization. -/
theorem thin_eq_rootSum (Y m n : ℕ) (b c : Pair) :
    thin Y m n b c = atomRootSum Y m n b c / (longU Y:ℂ)^2 := by
  rw [thin, thin_numerator_eq_rootSum]

/-- The triangle bound uses only the actual parameter square. -/
theorem norm_rootSum_le (Y m n : ℕ) (a b c p r : ℝ) :
    ‖rootSum Y m n a b c p r‖ ≤ ((4 * longU Y + 1 : ℕ):ℝ)^2 := by
  rw [rootSum_eq]
  calc
    _ ≤ ∑ w ∈ rootDomain Y m n, ‖e (quad a b c p r w.1 w.2)‖ := norm_sum_le ..
    _ = ((rootDomain Y m n).card:ℝ) := by
      simp [show ∀ t : ℝ, ‖e t‖ = 1 from fun t ↦ Complex.norm_exp_ofReal_mul_I _]
    _ ≤ ((paramBox Y ×ˢ paramBox Y).card:ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _ : rootDomain Y m n ⊆ _)
    _ = _ := by rw [card_product, paramBox, card_intBox]; push_cast; ring

/-- Uniform per-axis bound. For `U≥1`, `(4U+1)² ≤ 25U²`; for `U=0`,
`Gram.thin` vanishes by its definition. -/
theorem norm_thin_le (Y m n : ℕ) (b c : Pair) : ‖thin Y m n b c‖ ≤ 25 := by
  rw [thin_eq_rootSum, norm_div, norm_pow, Complex.norm_natCast]
  by_cases hU : longU Y = 0
  · simp [hU]
  have hUr : 0 < (longU Y:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hU)
  apply (div_le_iff₀ (sq_pos_of_pos hUr)).mpr
  refine (norm_rootSum_le ..).trans ?_
  have hlen : 4*longU Y + 1 ≤ 5*longU Y := by omega
  calc
    _ ≤ ((5*longU Y:ℕ):ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hlen 2
    _ = _ := by push_cast; ring

/-- Remove a nonnegative real denominator. This works also at zero since
we only use it for nonnegative, unnormalized masses or norms. -/
private lemma clear_average {d k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s)
    (h : 1/d ≤ s/k) : k/d ≤ s := by
  rcases hk.eq_or_lt with h0 | hpos
  · simpa only [← h0, zero_div] using hs
  · simpa only [one_div_mul_eq_div] using (le_div_iff₀ hpos).mp h

/-- A single large normalized thin term gives the exact unnormalized height
needed by `Slicing3.rootBox_slice_div`. -/
theorem large_rootSum_of_thin {Y m n : ℕ} {b c : Pair} {E : ℝ}
    (h : 1/E ≤ ‖thin Y m n b c‖) : (longU Y:ℝ)^2/E ≤ ‖atomRootSum Y m n b c‖ := by
  rw [thin_eq_rootSum, norm_div, norm_pow, Complex.norm_natCast] at h
  exact clear_average (sq_nonneg _) (norm_nonneg _) h

/-- Finite threshold counting with an ambient mass `k` (possibly larger
than the size of the actual summation set). No positivity assumption on
individual `f i` is required. -/
theorem card_filter_of_mass {ι : Type*} (T : Finset ι) (f : ι → ℝ) {D M k : ℝ}
    (hD : 0 < D) (hT : (T.card:ℝ) ≤ k) (hbound : ∀ i ∈ T, f i ≤ M)
    (hmass : k/D ≤ ∑ i ∈ T, f i) :
    k ≤ 2*D*M*((T.filter fun i ↦ 1/(2*D) ≤ f i).card:ℝ) := by
  let G := T.filter fun i ↦ 1/(2*D) ≤ f i
  have hsum : k/D ≤ k/(2*D) + (G.card:ℝ)*M := calc
    k/D ≤ ∑ i ∈ T, f i := hmass
    _ ≤ ∑ i ∈ T, (1/(2*D) + if 1/(2*D) ≤ f i then M else 0) := by
      apply sum_le_sum
      intro i hi
      split_ifs with h
      · exact (hbound i hi).trans (le_add_of_nonneg_left (by positivity))
      · simpa only [add_zero] using (le_of_not_ge h)
    _ = (T.card:ℝ)*(1/(2*D)) + (G.card:ℝ)*M := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, G]
    _ ≤ k*(1/(2*D)) + (G.card:ℝ)*M := by gcongr
    _ = _ := by ring
  have hhalf : k/(2*D) ≤ (G.card:ℝ)*M := by
    have htwice : k/D = k/(2*D) + k/(2*D) := by ring
    rw [htwice] at hsum
    exact (add_le_add_iff_left _).mp hsum
  calc k ≤ (G.card:ℝ)*M*(2*D) := (div_le_iff₀ (by positivity)).mp hhalf
       _ = _ := by dsimp only [G]; ring

/-- The simultaneous box and height certificate for every member of `G`. -/
abbrev LargeOn (Y : ℕ) (D : ℝ) (b c : Pair) (G : Finset (ℕ × ℕ)) : Prop :=
  ∀ w ∈ G, w.1 ≤ Y ∧ w.2 ≤ Y ∧ (longU Y:ℝ)^2/(2*D) ≤ ‖atomRootSum Y w.1 w.2 b c‖

/-- Real-parameter version, allowing any subsum of the palette square, at
normalization `#palette²`. The only use of the prime supply is `hpal`. -/
theorem select_of_mass {Y : ℕ} {D : ℝ} {b c : Pair} {T : Finset (ℕ × ℕ)}
    (hD : 1 ≤ D) (hpal : (Y:ℝ) ≤ D*(palette Y).card) (hT : T ⊆ palette Y ×ˢ palette Y)
    (hmass : ((palette Y).card:ℝ)^2/D ≤ ∑ w ∈ T, ‖thin Y w.1 w.2 b c‖) :
    ∃ G ⊆ T, (Y:ℝ)^2 ≤ 50*D^3*(G.card:ℝ) ∧ LargeOn Y D b c G := by
  let G := T.filter fun w ↦ 1/(2*D) ≤ ‖thin Y w.1 w.2 b c‖
  have hsize : T.card ≤ (palette Y).card^2 := by
    simpa only [card_product, sq] using card_le_card hT
  have hG : ((palette Y).card:ℝ)^2 ≤ 2*D*25*(G.card:ℝ) :=
    card_filter_of_mass T _ (lt_of_lt_of_le zero_lt_one hD) (by exact_mod_cast hsize)
      (fun w _ ↦ norm_thin_le Y w.1 w.2 b c) hmass
  refine ⟨G, filter_subset .., ?_, ?_⟩
  · calc (Y:ℝ)^2 ≤ (D*(palette Y).card)^2 := pow_le_pow_left₀ (by positivity) hpal _
         _ = D^2*((palette Y).card:ℝ)^2 := mul_pow ..
         _ ≤ D^2*(2*D*25*(G.card:ℝ)) := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
         _ = _ := by ring
  · intro w hw
    obtain ⟨hw,hlarge⟩ := mem_filter.mp hw
    obtain ⟨hm,hn⟩ := mem_product.mp (hT hw)
    have box {i : ℕ} (hi : i ∈ palette Y) : i ≤ Y := (mem_Icc.mp (mem_filter.mp hi).1).2
    exact ⟨box hm,box hn,large_rootSum_of_thin hlarge⟩

/-- Average-of-norms version at real `D`. -/
theorem select_of_avg_norm_real {Y : ℕ} {D : ℝ} {b c : Pair} {T : Finset (ℕ × ℕ)}
    (hD : 1 ≤ D) (hpal : (Y:ℝ) ≤ D*(palette Y).card) (hT : T ⊆ palette Y ×ˢ palette Y)
    (havg : 1/D ≤ (∑ w ∈ T, ‖thin Y w.1 w.2 b c‖)/((palette Y).card:ℝ)^2) :
    ∃ G ⊆ T, (Y:ℝ)^2 ≤ 50*D^3*(G.card:ℝ) ∧ LargeOn Y D b c G :=
  select_of_mass hD hpal hT (clear_average (sq_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _) havg)

/-- Selection with a natural height for use in finite box-counting lemmas. -/
abbrev Selected (Y D : ℕ) (b c : Pair) (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ G ⊆ T, Y^2 ≤ 50*D^3*G.card ∧ LargeOn Y (D:ℝ) b c G

/-- The *average of the norms* suffices. Here `T` may be either the entire
palette square or the off-diagonal set (or any subset), with the same
`#palette²` denominator in every case. -/
theorem select_of_avg_norm {Y D : ℕ} {b c : Pair} {T : Finset (ℕ × ℕ)}
    (hD : 1 ≤ D) (hpal : Y ≤ D*(palette Y).card) (hT : T ⊆ palette Y ×ˢ palette Y)
    (havg : 1/(D:ℝ) ≤ (∑ w ∈ T, ‖thin Y w.1 w.2 b c‖)/((palette Y).card:ℝ)^2) :
    Selected Y D b c T := by
  obtain ⟨G,hsub,hden,hpts⟩ := select_of_avg_norm_real (D := (D:ℝ)) (by exact_mod_cast hD)
    (by exact_mod_cast hpal) hT havg
  exact ⟨G,hsub,by exact_mod_cast hden,hpts⟩

/-- The norm of the complex average on a subset is bounded by its average
of norms, without any hypothesis on reality or on the signs. -/
theorem select_of_abs_avg {Y D : ℕ} {b c : Pair} {T : Finset (ℕ × ℕ)}
    (hD : 1 ≤ D) (hpal : Y ≤ D*(palette Y).card) (hT : T ⊆ palette Y ×ˢ palette Y)
    (havg : 1/(D:ℝ) ≤ ‖(∑ w ∈ T, thin Y w.1 w.2 b c)/((palette Y).card:ℂ)^2‖) :
    Selected Y D b c T := by
  apply select_of_avg_norm hD hpal hT
  rw [norm_div, norm_pow, Complex.norm_natCast] at havg
  exact havg.trans (div_le_div_of_nonneg_right (norm_sum_le ..) (sq_nonneg _))

/-- The literal nested average on all ordered axes, including `m=n`. -/
theorem select_full {Y D : ℕ} {b c : Pair} (hD : 1 ≤ D) (hpal : Y ≤ D*(palette Y).card)
    (havg : 1/(D:ℝ) ≤ ‖(∑ m ∈ palette Y, ∑ n ∈ palette Y, thin Y m n b c)/((palette Y).card:ℂ)^2‖) :
    ∃ G ⊆ palette Y ×ˢ palette Y, Y^2 ≤ 50*D^3*G.card ∧ LargeOn Y (D:ℝ) b c G := by
  apply select_of_abs_avg hD hpal Subset.rfl
  simpa only [sum_product] using havg

/-- Switch between the off-diagonal finset and the literal Gram nested sum
(for complex terms or for real norms). -/
theorem sum_offDiag_eq_sum_erase {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (f : α → α → β) :
    ∑ w ∈ S.offDiag, f w.1 w.2 = ∑ m ∈ S, ∑ n ∈ S.erase m, f m n := by
  have h : S.offDiag = (S ×ˢ S).filter fun w ↦ w.1 ≠ w.2 := by ext; simp [and_assoc]
  rw [h, sum_filter, sum_product]
  exact sum_congr rfl fun m _ ↦ by simp only [← sum_filter, filter_ne]

/-- The Gram convention: omit equal slopes in the inner sum, but divide by
`#palette²`. Here **every** selected pair has unequal entries. -/
theorem select_off {Y D : ℕ} {b c : Pair} (hD : 1 ≤ D) (hpal : Y ≤ D*(palette Y).card)
    (havg : 1/(D:ℝ) ≤ ‖(∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, thin Y m n b c)/
      ((palette Y).card:ℂ)^2‖) :
    ∃ G ⊆ (palette Y).offDiag, Y^2 ≤ 50*D^3*G.card ∧ LargeOn Y (D:ℝ) b c G := by
  apply select_of_abs_avg hD hpal
  · intro w hw
    obtain ⟨hm,hn,_⟩ := mem_offDiag.mp hw
    exact mem_product.mpr ⟨hm,hn⟩
  · rwa [sum_offDiag_eq_sum_erase (palette Y) (fun m n ↦ thin Y m n b c)]

end
end E773.ThinSelect3
