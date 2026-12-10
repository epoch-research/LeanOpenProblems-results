import FormalConjecturesUtil

/-!
# Extracting dense, collision-free roots along a chosen sequence

The maximum Sidon cardinality for a square image is attained by the squares of an
actual set of positive roots. Its normalized indicator is on `Fin n`, with index `i`
representing the root `i.val + 1`. The signed extension uses ordinary absolute values,
not reduction modulo a period. No result from `Submission.Spec` is used.
-/

namespace Erdos773.DenseRoots

open Filter Finset
open scoped BigOperators

noncomputable section

/-- The exact numerical maximum in the positive conjecture. -/
abbrev squareMax (n : ℕ) : ℕ :=
  Finset.maxSidonSubsetCard ((Finset.Icc 1 n).image (fun x : ℕ => x ^ 2))

/-- All equal two-square sums come from equal unordered pairs of roots.
Repeated roots on either side are allowed. -/
def Clean (R : Finset ℕ) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
    a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Real indicator on the index space, with no index for the root zero. -/
def indicator {n : ℕ} (R : Finset ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 ∈ R then 1 else 0

/-- Root density (zero at an empty cutoff, by the convention for real division). -/
def density (n : ℕ) (R : Finset ℕ) : ℝ := (R.card : ℝ) / n

/-- Uniform point weight, a probability weight when `n > 0`. -/
def uniformWeight (n : ℕ) (_i : Fin n) : ℝ := 1 / (n : ℝ)

/-- Indexed real word along the sequence of cutoffs. -/
abbrev f (N : ℕ → ℕ) (R : ℕ → Finset ℕ) (k : ℕ) : Fin (N k) → ℝ := indicator (R k)

/-- Indexed density. -/
abbrev α (N : ℕ → ℕ) (R : ℕ → Finset ℕ) (k : ℕ) : ℝ := density (N k) (R k)

/-- Even extension of a finite root word by zero, including at the origin.
This uses the same formula as the analytic even extension on `Fin n`. -/
def evenExt {n : ℕ} (g : Fin n → ℝ) (x : ℤ) : ℝ :=
  if h : 0 < x.natAbs ∧ x.natAbs ≤ n then g ⟨x.natAbs - 1, by omega⟩ else 0

/-- Four distinct absolute roots, not merely four distinct signed coordinates. -/
abbrev FourDistinct (a b c d : ℤ) : Prop :=
  [a.natAbs, b.natAbs, c.natAbs, d.natAbs].Nodup

/-- Properties of one family, with a single choice independent of the exponent losses. -/
structure IsDenseRoots (N : ℕ → ℕ) (R : ℕ → Finset ℕ) : Prop where
  subset : ∀ k, R k ⊆ Finset.Icc 1 (N k)
  clean : ∀ k, Clean (R k)
  card_eq_max : ∀ k, (R k).card = squareMax (N k)
  eventually_pos_le_one : ∀ᶠ k : ℕ in atTop, 0 < α N R k ∧ α N R k ≤ 1
  eventually_recip_le : ∀ τ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, 1 / α N R k ≤ (N k : ℝ) ^ τ

/-- The finite supremum is achieved. Pull a maximizing set back along the injective
square map on the interval; its square image is exactly the maximizing set. -/
theorem exists_max_clean (n : ℕ) : ∃ R : Finset ℕ, R ⊆ Finset.Icc 1 n ∧ Clean R ∧
    R.card = squareMax n := by
  classical
  let sqr := fun x : ℕ => x ^ 2
  let T := (Finset.Icc 1 n).image sqr
  let U := T.powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)
  have hU : U.Nonempty := ⟨∅, by simp [U, IsSidon]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_mem_eq_sup U hU Finset.card
  obtain ⟨hBT, hs⟩ : B ∈ T.powerset ∧ IsSidon (B : Set ℕ) := Finset.mem_filter.mp hB
  have hsub := Finset.mem_powerset.mp hBT
  let R := (Finset.Icc 1 n).filter fun x => sqr x ∈ B
  have himage : R.image sqr = B := by
    ext b
    constructor
    · intro hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp hx).2
    · intro hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hb)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hb⟩, rfl⟩
  have hinj : Function.Injective sqr := Nat.pow_left_injective (by decide)
  refine ⟨R, Finset.filter_subset .., ?_, ?_⟩
  · intro a ha b hb c hc d hd he
    obtain h | h := hs (sqr a) (Finset.mem_filter.mp ha).2 (sqr c) (Finset.mem_filter.mp hc).2
      (sqr b) (Finset.mem_filter.mp hb).2 (sqr d) (Finset.mem_filter.mp hd).2 he
    · exact .inl ⟨hinj h.1, hinj h.2⟩
    · exact .inr ⟨hinj h.1, hinj h.2⟩
  · rw [← Finset.card_image_of_injective R hinj, himage]
    exact hmax.symm

/-- Choose a maximizing root family once per cutoff, independently of `TARGET`,
the chosen sequence of cutoffs, and all exponent parameters. -/
def maxRoots (n : ℕ) : Finset ℕ := (exists_max_clean n).choose

theorem maxRoots_spec (n : ℕ) : maxRoots n ⊆ Finset.Icc 1 n ∧ Clean (maxRoots n) ∧
    (maxRoots n).card = squareMax n := (exists_max_clean n).choose_spec

/-- The graph of the exact root indexing `i ↦ i.val + 1`. -/
def rootEmb (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' := fun _ _ h => Fin.ext (Nat.add_right_cancel h)

/-- Indices of the roots retained in `R`. -/
def indices (n : ℕ) (R : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun i => i.val + 1 ∈ R

/-- No mass is lost or duplicated: the image of the support under `i ↦ i.val+1` is `R`. -/
theorem map_indices {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) :
    (indices n R).map (rootEmb n) = R := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (hR hx)
    let i : Fin n := ⟨x - 1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hx⟩, hi⟩

theorem card_indices {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) :
    (indices n R).card = R.card := calc
  _ = ((indices n R).map (rootEmb n)).card := (card_map _).symm
  _ = _ := congrArg Finset.card (map_indices hR)

theorem sum_indicator {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) :
    (∑ i : Fin n, indicator R i) = (R.card : ℝ) := calc
  _ = ((indices n R).card : ℝ) := sum_boole (fun i : Fin n => i.val + 1 ∈ R) _
  _ = _ := by rw [card_indices hR]

theorem abs_indicator_le_one {n : ℕ} (R : Finset ℕ) (i : Fin n) : |indicator R i| ≤ 1 := by
  unfold indicator
  split <;> norm_num

theorem uniformWeight_nonneg (n : ℕ) (i : Fin n) : 0 ≤ uniformWeight n i := by
  unfold uniformWeight; positivity

theorem sum_uniformWeight {n : ℕ} (hn : 0 < n) : (∑ i : Fin n, uniformWeight n i) = 1 := by
  simp [uniformWeight, hn.ne']

/-- Exact uniform mean, also valid in the empty space when `n=0`. -/
theorem mean_indicator {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) :
    (∑ i : Fin n, uniformWeight n i * indicator R i) = density n R := by
  unfold uniformWeight density
  rw [← Finset.mul_sum, sum_indicator hR, one_div, div_eq_mul_inv, mul_comm]

theorem density_le_one {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) : density n R ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [density]
  · have hcard : R.card ≤ n := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hR
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hcard)

/-- The signed extension is exactly the membership indicator on absolute roots. -/
theorem evenExt_indicator {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) (x : ℤ) :
    evenExt (indicator (n := n) R) x = if x.natAbs ∈ R then 1 else 0 := by
  by_cases hx : 0 < x.natAbs ∧ x.natAbs ≤ n
  · simp only [evenExt, dif_pos hx, indicator]
    rw [show x.natAbs - 1 + 1 = x.natAbs by omega]
  · rw [evenExt, dif_neg hx, if_neg (fun h => hx (mem_Icc.mp (hR h)))]

/-- The ordinary integer norm equality descends to the *natural* absolute roots. -/
theorem natAbs_norm_eq {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    a.natAbs ^ 2 + b.natAbs ^ 2 = c.natAbs ^ 2 + d.natAbs ^ 2 := by
  exact_mod_cast (show (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 =
      (c.natAbs : ℤ) ^ 2 + (d.natAbs : ℤ) ^ 2 by simpa only [Int.natAbs_sq] using h)

/-- It suffices that the first absolute coordinate differs from both across the norm equality. -/
theorem signed_zero_of_cross_ne {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n)
    (hclean : Clean R) {a b c d : ℤ} (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (hac : a.natAbs ≠ c.natAbs) (had : a.natAbs ≠ d.natAbs) :
    let g := evenExt (indicator (n := n) R)
    g a * g b * g c * g d = 0 := by
  dsimp only
  have hnot (ha : a.natAbs ∈ R) (hb : b.natAbs ∈ R) (hc : c.natAbs ∈ R)
      (hd : d.natAbs ∈ R) : False := by
    rcases hclean _ ha _ hb _ hc _ hd (natAbs_norm_eq hnorm) with he | he
    · exact hac he.1
    · exact had he.1
  simp only [evenExt_indicator hR]
  split_ifs <;> simp_all

/-- At a genuine four-distinct signed norm tuple the real indicator product vanishes.
The cutoff test is in `evenExt`; no in-range or nonzero assumption is needed. -/
theorem signed_zero {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.Icc 1 n) (hclean : Clean R)
    {a b c d : ℤ} (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (hd : FourDistinct a b c d) :
    let g := evenExt (indicator (n := n) R)
    g a * g b * g c * g d = 0 := by
  have hn := (List.nodup_cons.mp hd).1
  exact signed_zero_of_cross_ne hR hclean hnorm
    (fun he => hn (by simp [he])) (fun he => hn (by simp [he]))

/-- Exact integer four-slot frame: squared norms agree without absolute value or wraparound. -/
theorem frame_norm (m n t u : ℤ) :
    (m*t+n*u)^2 + (n*t-m*u)^2 = (m*t-n*u)^2 + (n*t+m*u)^2 := by ring

/-- Pointwise form of the reciprocal-density conversion; valid for every real loss `τ`,
even when `1-τ` is negative. -/
theorem bounds_of_rpow_le_card {n : ℕ} {R : Finset ℕ} {τ : ℝ} (hn : 0 < n)
    (hlo : (n : ℝ) ^ (1 - τ) ≤ (R.card : ℝ)) :
    0 < density n R ∧ 1 / density n R ≤ (n : ℝ) ^ τ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (0 : ℝ) < R.card := (Real.rpow_pos_of_pos hn' _).trans_le hlo
  refine ⟨div_pos hc hn', ?_⟩
  rw [density, one_div_div, div_le_iff₀ hc]
  calc (n : ℝ) = (n : ℝ) ^ τ * (n : ℝ) ^ (1 - τ) := by
         rw [← Real.rpow_add hn', show τ + (1 - τ) = 1 by ring, Real.rpow_one]
       _ ≤ _ := mul_le_mul_of_nonneg_left hlo (Real.rpow_pos_of_pos hn' _).le

/-- Extract a single maximizing family along *any* sequence tending to infinity from
the literal positive conjecture. Only the eventual assertions exclude zero cutoffs. -/
theorem extract
    (TARGET : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2)) : ℝ))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    IsDenseRoots N (fun k => maxRoots (N k)) := by
  have hlo (τ : ℝ) (hτ : 0 < τ) : ∀ᶠ k : ℕ in atTop,
      (N k : ℝ) ^ (1 - τ) ≤ ((maxRoots (N k)).card : ℝ) := by
    filter_upwards [hN.eventually (TARGET τ hτ)] with k hk
    rwa [(maxRoots_spec _).2.2]
  have hpos := hN.eventually_gt_atTop 0
  refine ⟨fun k => (maxRoots_spec (N k)).1, fun k => (maxRoots_spec (N k)).2.1,
    fun k => (maxRoots_spec (N k)).2.2, ?_, ?_⟩
  · filter_upwards [hpos, hlo 1 (by norm_num)] with k hk hcard
    exact ⟨(bounds_of_rpow_le_card hk hcard).1, density_le_one (maxRoots_spec (N k)).1⟩
  · intro τ hτ
    filter_upwards [hpos, hlo τ hτ] with k hk hcard
    exact (bounds_of_rpow_le_card hk hcard).2

/-- Existential interface if a client does not wish to name the maximizing choice. -/
theorem exists_dense_roots
    (TARGET : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2)) : ℝ))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) : ∃ R : ℕ → Finset ℕ, IsDenseRoots N R :=
  ⟨_, extract TARGET N hN⟩

namespace IsDenseRoots

variable {N : ℕ → ℕ} {R : ℕ → Finset ℕ}

theorem mean (h : IsDenseRoots N R) (k : ℕ) :
    (∑ i : Fin (N k), uniformWeight (N k) i * f N R k i) = α N R k :=
  mean_indicator (h.subset k)

/-- Direct signed output, not a modular image or an unmasked tuple count. -/
theorem signed_zero (h : IsDenseRoots N R) (k : ℕ) {a b c d : ℤ}
    (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (hd : FourDistinct a b c d) :
    let g := evenExt (f N R k)
    g a * g b * g c * g d = 0 :=
  DenseRoots.signed_zero (h.subset k) (h.clean k) hnorm hd

/-- The actual four Gaussian-product coordinates. No nonzero, range, coprimality,
primality or distribution hypothesis on the parameters is needed. -/
theorem frame_zero (h : IsDenseRoots N R) (k : ℕ) (m n t u : ℤ)
    (hd : FourDistinct (m*t+n*u) (n*t-m*u) (m*t-n*u) (n*t+m*u)) :
    let g := evenExt (f N R k)
    g (m*t+n*u) * g (n*t-m*u) * g (m*t-n*u) * g (n*t+m*u) = 0 :=
  h.signed_zero k (frame_norm m n t u) hd

/-- Gaussian integer form of the same zero test. -/
theorem gaussian_zero (h : IsDenseRoots N R) (k : ℕ) (u v : GaussianInt)
    (hd : FourDistinct (u*v).re (u*v).im (u*star v).re (u*star v).im) :
    let g := evenExt (f N R k)
    g (u*v).re * g (u*v).im * g (u*star v).re * g (u*star v).im = 0 := by
  apply h.signed_zero k _ hd
  have hn (z : GaussianInt) : z.re ^ 2 + z.im ^ 2 = z.norm := by
    change _ = z.re*z.re - (-1)*z.im*z.im
    ring
  rw [hn, hn, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_conj]

/-- Product formulation for signed tuples indexed by `Fin 4`. -/
theorem tuple_zero (h : IsDenseRoots N R) (k : ℕ) (z : Fin 4 → ℤ)
    (hn : z 0 ^ 2 + z 1 ^ 2 = z 2 ^ 2 + z 3 ^ 2)
    (hd : Function.Injective (fun i => (z i).natAbs)) :
    (∏ i, evenExt (f N R k) (z i)) = 0 := by
  rw [Fin.prod_univ_four]
  exact signed_zero_of_cross_ne (h.subset k) (h.clean k) hn
    (fun he => (by decide : (0 : Fin 4) ≠ 2) (hd he))
    (fun he => (by decide : (0 : Fin 4) ≠ 3) (hd he))

/-- Direct evaluation on finite indices encoding the actual signed tuple. -/
theorem indexed_tuple_zero (h : IsDenseRoots N R) (k : ℕ) (z : Fin 4 → ℤ)
    (x : Fin 4 → Fin (N k)) (hx : ∀ i, (x i).val + 1 = (z i).natAbs)
    (hn : z 0 ^ 2 + z 1 ^ 2 = z 2 ^ 2 + z 3 ^ 2)
    (hd : Function.Injective (fun i => (z i).natAbs)) : (∏ i, f N R k (x i)) = 0 := calc
  _ = ∏ i, evenExt (f N R k) (z i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [evenExt_indicator (h.subset k), ← hx]
    rfl
  _ = 0 := h.tuple_zero k z hn hd

end IsDenseRoots

end

end Erdos773.DenseRoots
