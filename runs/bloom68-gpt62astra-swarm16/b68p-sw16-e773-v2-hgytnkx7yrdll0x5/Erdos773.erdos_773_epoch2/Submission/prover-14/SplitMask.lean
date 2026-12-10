import Mathlib

/-! # Removing short-row and moving long-window masks in the split-torus minor test

Coordinates are ordered `m,n,t,h,t',h'`, and all phases are in positive turns.
The numerator of each row mean is truncated to a radius on a finite net; the denominator
is still the original row cardinality. Only after controlling that error do we discard
row weights by Cauchy–Schwarz. No distribution assumption on the short support is used.
-/

noncomputable section
namespace Erdos773.SplitMask
open Finset
open scoped ComplexConjugate

abbrev Row := ℕ × ℕ
abbrev Long := ℤ × ℤ
abbrev Phase := ℤ → ℤ → ℤ → ℤ → ℝ
abbrev turn (θ : ℝ) : ℂ := Real.fourierChar θ
abbrev width (R : ℕ) : ℕ := 2*R+1
abbrev box (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) R
abbrev dyad (M : ℕ) : Finset ℕ := Icc M (2*M)
abbrev rows (M : ℕ) := dyad M ×ˢ dyad M
abbrev longBox (r V : ℕ) := box r ×ˢ box V

@[simp] theorem card_box (R : ℕ) : (box R).card = width R := by
  rw [Int.card_Icc]; unfold width; omega

theorem mem_box {R : ℕ} {x : ℤ} : x ∈ box R ↔ |x| ≤ R := mem_Icc.trans abs_le.symm

theorem card_longBox (r V : ℕ) : (longBox r V).card = width r * width V := by
  rw [longBox, card_product, card_box, card_box]

/-- Unnormalized long sum, for one ordered short row. -/
def longSum (F : Phase) (a : Row) (r V : ℕ) : ℂ :=
  ∑ b ∈ longBox r V, turn (F a.1 a.2 b.1 b.2)

/-- Each radius has its own actual denominator, including both endpoints. -/
def rowMean (F : Phase) (a : Row) (r V : ℕ) : ℂ :=
  longSum F a r V / ((width r : ℂ) * (width V : ℂ))

def weightedMean (Q : Finset Row) (w : Row → ℂ) (r : Row → ℕ) (V : ℕ) (F : Phase) : ℂ :=
  ∑ a ∈ Q, w a * rowMean F a (r a) V

/-- Definitional copy of `Weyl.rectSum` at `ι = Fin 6`; no Weyl imports are needed. -/
abbrev rectSum (l u : Fin 6 → ℤ) (G : (Fin 6 → ℤ) → ℝ) : ℂ :=
  ∑ x ∈ Icc l u, turn (G x)

def lower (M r V : ℕ) : Fin 6 → ℤ := ![M, M, -(r:ℤ), -(V:ℤ), -(r:ℤ), -(V:ℤ)]
def upper (M r V : ℕ) : Fin 6 → ℤ := ![2*(M:ℤ), 2*(M:ℤ), r, V, r, V]

def diffPhase (F : Phase) (x : Fin 6 → ℤ) : ℝ :=
  F (x 0) (x 1) (x 2) (x 3) - F (x 0) (x 1) (x 4) (x 5)

/-- Cardinality of the full enclosing box; in particular this need not use the selected radius. -/
theorem card_rect (M r V : ℕ) :
    (Icc (lower M r V) (upper M r V)).card = (M+1)^2 * (width r * width V)^2 := by
  have h : (Icc (M:ℤ) (2*(M:ℤ))).card = M+1 := by rw [Int.card_Icc]; omega
  rw [Pi.card_Icc]
  simp only [Fin.prod_univ_succ, lower, upper, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, h, ← card_box]
  ring

private abbrev Site := Row × (Long × Long)
private def pack (v : Site) : Fin 6 → ℤ :=
  ![v.1.1, v.1.2, v.2.1.1, v.2.1.2, v.2.2.1, v.2.2.2]
private def unpack (x : Fin 6 → ℤ) : Site :=
  (((x 0).toNat, (x 1).toNat), ((x 2,x 3), (x 4,x 5)))
private abbrev sites (M r V : ℕ) := rows M ×ˢ (longBox r V ×ˢ longBox r V)

private theorem pack_mem {v : Site} {M r V : ℕ} (hv : v ∈ sites M r V) :
    pack v ∈ Icc (lower M r V) (upper M r V) := by
  simp only [sites, rows, longBox, dyad, box, mem_product, mem_Icc] at hv
  obtain ⟨⟨⟨hm,hm'⟩,hn,hn'⟩, ⟨⟨ht,ht'⟩,hh,hh'⟩, ⟨hs,hs'⟩,hj,hj'⟩ := hv
  rw [mem_Icc]
  constructor <;> intro i <;> fin_cases i <;> simp [pack, lower, upper] <;> omega

private theorem unpack_mem {x : Fin 6 → ℤ} {M r V : ℕ}
    (hx : x ∈ Icc (lower M r V) (upper M r V)) : unpack x ∈ sites M r V := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  simp only [sites, rows, dyad, longBox, box, unpack, mem_product, mem_Icc]
  constructor
  · have h1 := hl 0; have h2 := hu 0; have h3 := hl 1; have h4 := hu 1
    simp [lower, upper] at h1 h2 h3 h4; omega
  · exact ⟨⟨⟨hl 2, hu 2⟩,hl 3, hu 3⟩, ⟨hl 4, hu 4⟩,hl 5, hu 5⟩

private theorem sum_rect_sites {A : Type*} [AddCommMonoid A] (M r V : ℕ)
    (g : (Fin 6 → ℤ) → A) :
    (∑ x ∈ Icc (lower M r V) (upper M r V), g x) = ∑ v ∈ sites M r V, g (pack v) := by
  symm
  apply sum_nbij' pack unpack (fun _ h ↦ pack_mem h) (fun _ h ↦ unpack_mem h)
  · intro v _; simp [unpack, pack]
  · intro x hx; funext i
    have h0 := (mem_Icc.mp hx).1 0; have h1 := (mem_Icc.mp hx).1 1
    simp [lower] at h0 h1
    fin_cases i <;> simp [pack, unpack] <;> omega
  · intro _ _; rfl

private theorem turn_sub (s t : ℝ) : turn (s-t) = turn s * conj (turn t) := by
  rw [turn, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj]

/-- Exact identity, not just a norm bound: the unweighted rectangle is nonnegative real. -/
theorem rect_eq_energy (M r V : ℕ) (F : Phase) :
    rectSum (lower M r V) (upper M r V) (diffPhase F) =
      ((∑ a ∈ rows M, ‖longSum F a r V‖^2 : ℝ) : ℂ) := by
  rw [rectSum, sum_rect_sites, sites, sum_product, Complex.ofReal_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_product]
  change (∑ b ∈ longBox r V, ∑ c ∈ longBox r V,
    turn (F a.1 a.2 b.1 b.2 - F a.1 a.2 c.1 c.2)) = _
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [longSum, map_sum, mul_sum, sum_mul, turn_sub]
  rw [sum_comm]

/-- Ready for `Weyl.rectSum`: Cauchy on the short rows has introduced no other mask. -/
theorem norm_rect_eq (M r V : ℕ) (F : Phase) :
    ‖rectSum (lower M r V) (upper M r V) (diffPhase F)‖ = ∑ a ∈ rows M, ‖longSum F a r V‖^2 := by
  rw [rect_eq_energy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem lower_le_upper (M r V : ℕ) : lower M r V ≤ upper M r V := by
  intro i; fin_cases i <;> simp [lower, upper] <;> omega

theorem subbox {M z U V : ℕ} (hz : z ≤ U) :
    lower M U V ≤ lower M z V ∧ upper M z V ≤ upper M U V := by
  constructor <;> intro i <;> fin_cases i <;> simp [lower, upper] <;> omega

private theorem norm_longSum_le (F : Phase) (a : Row) (R V : ℕ) :
    ‖longSum F a R V‖ ≤ (width R : ℝ) * width V := by
  have H := norm_sum_le (longBox R V) (fun b : Long ↦ turn (F a.1 a.2 b.1 b.2))
  simpa only [turn, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one,
    card_longBox, Nat.cast_mul, longSum] using H

theorem norm_rowMean_le (F : Phase) (a : Row) (r V : ℕ) : ‖rowMean F a r V‖ ≤ 1 := by
  rw [rowMean, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    div_le_one (by unfold width; positivity)]
  exact norm_longSum_le ..

private theorem truncate (F : Phase) (a : Row) (V : ℕ) {z R : ℕ} (hz : z ≤ R) :
    ‖longSum F a R V‖ ≤ ‖longSum F a z V‖ + 2*((R:ℝ)-z)*(width V : ℝ) := by
  let s := longBox z V
  let t := longBox R V
  let f (b : Long) := turn (F a.1 a.2 b.1 b.2)
  have hs : s ⊆ t := product_subset_product (Icc_subset_Icc (by omega) (by omega)) Subset.rfl
  have hc : ((t \ s).card : ℝ) = 2*((R:ℝ)-z)*(width V : ℝ) := by
    rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
    simp only [s,t,card_longBox,Nat.cast_mul, width, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hf : ‖∑ b ∈ t \ s, f b‖ ≤ ((t \ s).card : ℝ) := by
    simpa only [f, turn, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one] using norm_sum_le (t \ s) f
  change ‖∑ b ∈ t, f b‖ ≤ ‖∑ b ∈ s, f b‖ + _
  rw [← sum_sdiff hs, add_comm (∑ b ∈ t \ s, f b)]
  exact (norm_add_le _ _).trans (add_le_add_right (hf.trans_eq hc) _)

private def node (l U K j : ℕ) := max l (min U (j*(U/K+1)))
private def idx (U K r : ℕ) := r/(U/K+1)

private theorem node_bounds {l U : ℕ} (hl : l ≤ U) (K j : ℕ) :
    l ≤ node l U K j ∧ node l U K j ≤ U := ⟨le_max_left .., max_le hl (min_le_left ..)⟩

private theorem node_close {l U K r : ℕ} (hK : 0<K) (hl : l≤r) (hu : r≤U) :
    idx U K r ∈ range K ∧ node l U K (idx U K r) ≤ r ∧ r - node l U K (idx U K r) ≤ U/K := by
  let d := U/K+1
  have hj : idx U K r < K := (Nat.div_lt_iff_lt_mul (k := d) (Nat.zero_lt_succ _)).mpr
    (hu.trans_lt (Nat.lt_mul_div_succ U hK))
  have h₁ : idx U K r * d ≤ r := Nat.div_mul_le_self ..
  have h₂ : r % d < d := Nat.mod_lt _ (Nat.zero_lt_succ _)
  have h₃ : r % d + idx U K r * d = r := by simpa [idx, d, mul_comm] using Nat.mod_add_div r d
  change _ ∧ max l (min U (idx U K r * d)) ≤ r ∧ _ - max l (min U (idx U K r * d)) ≤ _
  rw [min_eq_right (h₁.trans hu)]
  refine ⟨mem_range.mpr hj, max_le hl h₁, ?_⟩
  calc
    _ ≤ r - idx U K r * d := Nat.sub_le_sub_left (le_max_right ..) r
    _ = r % d := by omega
    _ ≤ _ := Nat.le_of_lt_succ h₂

/-- Finite mask removal with caller-specified radii and number of chunks. `E` bounds
`squared` short-weight mass (for the uniform prime-pair law take `1 / |P|²`). The
right side is one unweighted rectangle, with no selected subset of the short variables.
Only an upper bound 1 on absolute weight mass is used; complex weights are allowed. -/
theorem weighted_rectangle {M l U V K : ℕ} (Q : Finset Row) (w : Row → ℂ) (r : Row → ℕ)
    (F : Phase) {γ E : ℝ} (hQ : Q ⊆ rows M) (hl : l ≤ U) (hr : ∀ a ∈ Q, l ≤ r a ∧ r a ≤ U)
    (hK : 0 < K) (hγ : 0 < γ) (hfit : 4*(U:ℝ) ≤ γ*K*(width l : ℝ))
    (h₁ : ∑ a ∈ Q, ‖w a‖ ≤ 1) (h₂ : ∑ a ∈ Q, ‖w a‖^2 ≤ E)
    (hbig : γ ≤ ‖weightedMean Q w r V F‖) :
    ∃ z ∈ Icc l U, (γ / 2 * (width l : ℝ) * width V)^2 ≤
      E * K * ‖rectSum (lower M z V) (upper M z V) (diffPhase F)‖ := by
  let D : ℝ := (width l : ℝ) * width V
  let j (a : Row) := idx U K (r a)
  let Z := node l U K
  let g (a : Row) := ‖longSum F a (Z (j a)) V‖
  let B (i : ℕ) := ∑ a ∈ rows M, ‖longSum F a (Z i) V‖^2
  have hn (a : Row) (ha : a ∈ Q) := node_close hK (hr a ha).1 (hr a ha).2
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hraw : γ*D ≤ ∑ a ∈ Q, ‖w a‖ * ‖longSum F a (r a) V‖ := calc
    _ ≤ ‖weightedMean Q w r V F‖*D := mul_le_mul_of_nonneg_right hbig hd
    _ ≤ (∑ a ∈ Q, ‖w a * rowMean F a (r a) V‖)*D := mul_le_mul_of_nonneg_right (norm_sum_le ..) hd
    _ ≤ _ := by
      rw [sum_mul]; refine sum_le_sum fun a ha ↦ ?_
      have hD : D ≤ (width (r a) : ℝ)*width V := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast (show width l ≤ width (r a) by have := (hr a ha).1; unfold width; omega)
      rw [norm_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans_eq
      rw [rowMean,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
        div_mul_cancel₀ _ (by unfold width; positivity)]
  let e : ℝ := 2*(↑(U/K) : ℝ)*(width V : ℝ)
  have he : e ≤ γ/2*(width l : ℝ)*width V := by
    have hu : (↑(U/K) : ℝ)*(K:ℝ) ≤ U := by exact_mod_cast Nat.div_mul_le_self U K
    have hz : 4*(↑(U/K):ℝ) ≤ γ*(width l : ℝ) := by
      apply le_of_mul_le_mul_right (a := (K:ℝ)) _ (Nat.cast_pos.mpr hK)
      nlinarith only [hu, hfit]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hz]
  have htr (a : Row) (ha : a ∈ Q) : ‖longSum F a (r a) V‖ ≤ g a + e := by
    apply (truncate F a V (hn a ha).2.1).trans
    apply add_le_add_right; apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hs : (r a : ℝ) - Z (j a) ≤ (↑(U/K):ℝ) := by
      rw [← Nat.cast_sub (hn a ha).2.1]; exact_mod_cast (hn a ha).2.2
    linarith only [hs]
  have hmain : γ/2*(width l : ℝ)*width V ≤ ∑ a ∈ Q, ‖w a‖*g a := by
    have h : γ*D ≤ (∑ a ∈ Q, ‖w a‖*g a) + e := hraw.trans <| calc
      _ ≤ ∑ a ∈ Q, ‖w a‖*(g a + e) := sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (htr a ha) (norm_nonneg _)
      _ = (∑ a ∈ Q, ‖w a‖*g a) + (∑ a ∈ Q, ‖w a‖)*e := by simp only [mul_add, sum_add_distrib, sum_mul]
      _ ≤ _ := by simpa only [one_mul] using add_le_add_right (mul_le_mul_of_nonneg_right h₁
                    (show 0 ≤ e by dsimp [e]; positivity)) (∑ a ∈ Q, ‖w a‖ * g a)
    dsimp only [D] at h; linarith only [h, he]
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range K) B ⟨0, mem_range.mpr hK⟩
  have hgs : ∑ a ∈ Q, g a^2 ≤ (K:ℝ)*B i := calc
    _ ≤ ∑ a ∈ Q, ∑ b ∈ range K, ‖longSum F a (Z b) V‖^2 :=
      sum_le_sum fun a ha ↦ single_le_sum (f := fun b ↦ ‖longSum F a (Z b) V‖^2) (fun _ _ ↦ sq_nonneg _) (hn a ha).1
    _ = _ := sum_comm
    _ ≤ ∑ _b ∈ range K, B i := sum_le_sum fun b hb ↦ (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ ↦ sq_nonneg _)).trans (hmax b hb)
    _ = _ := by simp
  refine ⟨Z i, mem_Icc.mpr (node_bounds hl K i), ?_⟩
  rw [norm_rect_eq, mul_assoc E]
  exact (pow_le_pow_left₀ (by positivity) hmain 2).trans <| (sum_mul_sq_le_sq_mul_sq Q (fun a ↦ ‖w a‖) g).trans
    (mul_le_mul h₂ hgs (sum_nonneg fun _ _ ↦ sq_nonneg _) ((sum_nonneg fun _ _ ↦ sq_nonneg _).trans h₂))

/-- Convert the cross-multiplied energy bound to a fraction of the **enclosing** volume. -/
theorem enclosure_bound {M l U V K : ℕ} {γ E X : ℝ} (hE : 0<E) (hK : 0<K)
    (h : (γ/2*(width l:ℝ)*width V)^2 ≤ E*K*X) :
    (γ/2*(width l:ℝ)/width U)^2 / (E*K*((M:ℝ)+1)^2) *
      ((Icc (lower M U V) (upper M U V)).card:ℝ) ≤ X := by
  have h' : (γ/2*(width l:ℝ)*width V)^2 / (E*K) ≤ X :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm X] using h)
  apply le_trans (le_of_eq _) h'
  rw [card_rect]; push_cast
  field_simp

/-- A pointwise atom cap is sufficient for the squared-mass hypothesis in `weighted_rectangle`. -/
theorem sq_mass_le {ι : Type*} (Q : Finset ι) (w : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∑ a ∈ Q, ‖w a‖ ≤ 1) (hcap : ∀ a ∈ Q, ‖w a‖ ≤ B) : ∑ a ∈ Q, ‖w a‖^2 ≤ B := calc
  _ ≤ ∑ a ∈ Q, ‖w a‖ * B := sum_le_sum fun a ha ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hcap a ha) (norm_nonneg _)
  _ = _ := (sum_mul ..).symm
  _ ≤ _ := mul_le_of_le_one_left hB hmass

abbrev radius (S : ℕ) (a : Row) := S/(a.1*a.2)
abbrev rmax (S M : ℕ) := S/(M*M)

/-- The actual ordered-pair law with optional signed/complex short mask `w`.
The denominator remains `P.card²` even if `w` vanishes on some pairs. -/
def poolMean (P : Finset ℕ) (S V : ℕ) (w : Row → ℂ) (F : Phase) : ℂ :=
  weightedMean (P ×ˢ P) (fun a ↦ w a / (P.card:ℂ)^2) (radius S) V F

/-- Literal four nested sums with the per-site probability of the actual flat law. -/
theorem poolMean_eq (P : Finset ℕ) (S V : ℕ) (w : Row → ℂ) (F : Phase) :
    poolMean P S V w F = ∑ m ∈ P, ∑ n ∈ P, ∑ t ∈ box (S/(m*n)), ∑ h ∈ box V,
      ((1 / ((P.card:ℝ)^2 * (2*(↑(S/(m*n)):ℝ)+1) * (2*(V:ℝ)+1)) : ℝ) : ℂ) *
        w (m,n) * turn (F m n t h) := by
  simp only [poolMean,weightedMean,rowMean,longSum,longBox,sum_product,radius,← mul_sum]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  push_cast [width]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem radius_bounds {M S : ℕ} (hM : 0 < M) {a : Row} (ha : a ∈ rows M) :
    rmax S M / 4 ≤ radius S a ∧ radius S a ≤ rmax S M := by
  obtain ⟨hm,hn⟩ := mem_product.mp ha
  obtain ⟨hm,hm'⟩ := mem_Icc.mp hm; obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
  constructor
  · rw [rmax, Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_left _ (Nat.mul_pos (hM.trans_le hm) (hM.trans_le hn))
    exact (Nat.mul_le_mul hm' hn').trans_eq (by ring)
  · exact Nat.div_le_div_left (Nat.mul_le_mul hm hn) (Nat.mul_pos hM hM)

private theorem pool_mass {P : Finset ℕ} (hP : P.Nonempty) (w : Row → ℂ)
    (hw : ∀ a ∈ P ×ˢ P, ‖w a‖ ≤ 1) :
    (∑ a ∈ P ×ˢ P, ‖w a / (P.card:ℂ)^2‖) ≤ 1 ∧
    (∑ a ∈ P ×ˢ P, ‖w a / (P.card:ℂ)^2‖^2) ≤ 1 / (P.card:ℝ)^2 := by
  have hp : (P.card:ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  have hc (a : Row) (ha : a ∈ P ×ˢ P) : ‖w a / (P.card:ℂ)^2‖ ≤ 1 / (P.card:ℝ)^2 := by
    rw [norm_div, norm_pow, Complex.norm_natCast]; exact div_le_div_of_nonneg_right (hw a ha) (sq_nonneg _)
  have h₁ : (∑ a ∈ P ×ˢ P, ‖w a / (P.card:ℂ)^2‖) ≤ 1 := (sum_le_sum hc).trans_eq <| by
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]; field_simp
  exact ⟨h₁,sq_mass_le _ _ (by positivity) h₁ hc⟩

private theorem norm_weightedMean_le {Q : Finset Row} (w : Row → ℂ) (r : Row → ℕ) (V : ℕ)
    (F : Phase) (hmass : ∑ a ∈ Q, ‖w a‖ ≤ 1) : ‖weightedMean Q w r V F‖ ≤ 1 :=
  (norm_sum_le ..).trans ((sum_le_sum (fun a _ ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_rowMean_le F a (r a) V))).trans hmass)

/-- `K=ceil(12/γ)` always suffices for the true radii. Using the width ratio at most 7,
`K*γ≤13` and the original short denominator gives `2548 = 2² * 7² * 13`.
There is no assumption on the size of `S`, `V` or `γ*(S/M²)`. -/
theorem pool_rectangle {P : Finset ℕ} {M S V : ℕ} (hM : 0<M) (hP : P ⊆ dyad M)
    (w : Row → ℂ) (hw : ∀ a ∈ P ×ˢ P, ‖w a‖ ≤ 1) (F : Phase) {γ : ℝ} (hγ : 0<γ)
    (hbig : γ ≤ ‖poolMean P S V w F‖) :
    ∃ z ∈ Icc (rmax S M / 4) (rmax S M),
      (γ^3 / 2548 * ((P.card:ℝ) / ((M:ℝ)+1))^2) *
        ((Icc (lower M (rmax S M) V) (upper M (rmax S M) V)).card:ℝ) ≤
      ‖rectSum (lower M z V) (upper M z V) (diffPhase F)‖ := by
  have hn : P.Nonempty := by
    by_contra he; simp [not_nonempty_iff_eq_empty.mp he, poolMean, weightedMean] at hbig; linarith
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hn.card_pos
  obtain ⟨hw₁,hw₂⟩ := pool_mass hn w hw
  have hg1 := hbig.trans (norm_weightedMean_le _ _ _ _ hw₁)
  let U := rmax S M
  let l := U/4
  let K := ⌈12/γ⌉₊
  have hK : 0<K := Nat.ceil_pos.mpr (by positivity : (0:ℝ)<12/γ)
  have hK₁ : 12 ≤ (K:ℝ)*γ := (div_le_iff₀ hγ).mp (Nat.le_ceil (12/γ))
  have hK₂ : (K:ℝ)*γ ≤ 13 := by
    have H := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 12/γ)) hγ
    rw [add_mul, div_mul_cancel₀ _ hγ.ne', one_mul] at H; linarith only [H, hg1]
  have hfit : 4*(U:ℝ) ≤ γ*K*(width l:ℝ) := calc
    _ ≤ 12*(width l : ℝ) := by exact_mod_cast (show 4*U ≤ 12*width l by dsimp [l,width]; omega)
    _ ≤ _ := by simpa only [mul_comm (K:ℝ) γ] using mul_le_mul_of_nonneg_right hK₁ (Nat.cast_nonneg (width l))
  have hsub := product_subset_product hP hP
  obtain ⟨z,hz,he⟩ := weighted_rectangle (P ×ˢ P) _ _ F hsub (Nat.div_le_self U 4)
    (fun _ ha ↦ radius_bounds hM (hsub ha)) hK hγ hfit hw₁ hw₂ hbig
  refine ⟨z,hz,?_⟩
  let X := ‖rectSum (lower M z V) (upper M z V) (diffPhase F)‖
  have hX : 0 ≤ X := norm_nonneg _
  have he' : (P.card:ℝ)^2 * (γ/2*(width l:ℝ)*width V)^2 ≤ (K:ℝ)*X := by
    calc
      _ ≤ (P.card:ℝ)^2 * (1/(P.card:ℝ)^2 * (K:ℝ) * X) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = _ := by field_simp
  have hW : (width U:ℝ) ≤ 7*(width l:ℝ) := by
    exact_mod_cast (show width U ≤ 7*width l by dsimp [l,width]; omega)
  calc
    _ = γ^3/2548 * (P.card:ℝ)^2 * ((width U:ℝ)*width V)^2 := by
      rw [card_rect]; push_cast; dsimp only [U]; field_simp
    _ ≤ γ^3/2548 * (P.card:ℝ)^2 * ((7*(width l:ℝ))*width V)^2 := by gcongr
    _ = γ/13 * ((P.card:ℝ)^2*(γ/2*(width l:ℝ)*width V)^2) := by ring
    _ ≤ γ/13 * ((K:ℝ)*X) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ ≤ X := by linarith only [mul_le_mul_of_nonneg_right hK₂ hX]

/-- Side counts in coordinate order. This is definitionally the integer-interval count
used by the Weyl API. -/
theorem side_counts (M r V : ℕ) (i : Fin 6) :
    (Icc (lower M r V i) (upper M r V i)).card =
      ![M+1, M+1, width r, width V, width r, width V] i := by
  fin_cases i <;> simp [lower,upper,Int.card_Icc,width] <;> omega

/-- A fraction of the common enclosing box, *not* of the returned subbox. -/
abbrev LargeRect (M S V J : ℕ) (γ : ℝ) (G : (Fin 6 → ℤ) → ℝ) : Prop :=
  ∃ z ∈ Icc (rmax S M / 4) (rmax S M),
    (γ^3 / 2548 * ((J:ℝ)/((M:ℝ)+1))^2) *
      ((Icc (lower M (rmax S M) V) (upper M (rmax S M) V)).card:ℝ) ≤
    ‖rectSum (lower M z V) (upper M z V) G‖

/-- Frequency-form API. On any positive cycle our radius net uses the **zero** frequency.
The short sides stay entire, and both `t` sides of the subrectangle use the same radius. -/
theorem pool_frequency {P : Finset ℕ} {M S V Tcycle : ℕ} (hT : 0<Tcycle)
    (hM : 0<M) (hP : P ⊆ dyad M) (w : Row → ℂ) (hw : ∀ a ∈ P ×ˢ P, ‖w a‖ ≤ 1)
    (F : Phase) {γ : ℝ} (hγ : 0<γ) (hbig : γ ≤ ‖poolMean P S V w F‖) :
    ∃ k : Fin Tcycle, k.val = 0 ∧ LargeRect M S V P.card γ
      (fun x ↦ diffPhase F x + (k.val:ℝ)/Tcycle*((x 2:ℝ)-x 4)) := by
  refine ⟨⟨0,hT⟩,rfl,?_⟩
  simpa only [Nat.cast_zero,zero_div,zero_mul,add_zero] using pool_rectangle hM hP w hw F hγ hbig

/-- The genuine four-term phase before the long square is expanded. -/
def actualPhase (C1 C2 omega A1 E1 A2 E2 : ℝ) (m n t h : ℤ) : ℝ :=
  C1*((m:ℝ)^2*(t:ℝ)^2 + (n:ℝ)^2*(h:ℝ)^2) - C2*((n:ℝ)^2*(t:ℝ)^2 + (m:ℝ)^2*(h:ℝ)^2) +
    omega*m*n*t*h + A1*m*t + E1*n*h - A2*n*t - E2*m*h

/-- One side's phase at its actual integer arguments; definitionally `SplitPhase.Coeff.eval`
for coefficients `⟨C,D,A,E⟩` evaluated at those two real casts. -/
def sidePhase (C D A E : ℝ) (u w : ℤ) : ℝ :=
  C*((u:ℝ)^2 + (w:ℝ)^2) + D*((u:ℝ)*w) + A*u + E*w

/-- The carrier in the paired test is **only the difference** of the two carriers. -/
theorem actualPhase_atoms (C1 D1 A1 E1 C2 D2 A2 E2 : ℝ) (m n t h : ℤ) :
    turn (actualPhase C1 C2 (D1-D2) A1 E1 A2 E2 m n t h) =
    turn (sidePhase C1 D1 A1 E1 (m*t) (n*h)) * conj (turn (sidePhase C2 D2 A2 E2 (n*t) (m*h))) := by
  rw [← turn_sub]; congr 1; simp only [actualPhase,sidePhase,Int.cast_mul]; ring

/-- Precisely `SplitMinor.Four` (f229), by definitional equality. In particular there
is no lower-degree term from choosing a nonzero Fourier frequency. -/
def four (C1 C2 omega A1 E1 A2 E2 : ℝ) (x : Fin 6 → ℤ) : ℝ :=
  (C1 * ((x 0 : ℝ)^2 * ((x 2 : ℝ)^2 - (x 4 : ℝ)^2) +
         (x 1 : ℝ)^2 * ((x 3 : ℝ)^2 - (x 5 : ℝ)^2)) -
   C2 * ((x 1 : ℝ)^2 * ((x 2 : ℝ)^2 - (x 4 : ℝ)^2) +
         (x 0 : ℝ)^2 * ((x 3 : ℝ)^2 - (x 5 : ℝ)^2)) +
   omega * x 0 * x 1 * ((x 2 : ℝ)*x 3 - (x 4 : ℝ)*x 5)) +
  (A1 * x 0 * ((x 2 : ℝ)-x 4) + E1 * x 1 * ((x 3 : ℝ)-x 5) -
   A2 * x 1 * ((x 2 : ℝ)-x 4) - E2 * x 0 * ((x 3 : ℝ)-x 5))

theorem diff_actualPhase (C1 C2 omega A1 E1 A2 E2 : ℝ) :
    diffPhase (actualPhase C1 C2 omega A1 E1 A2 E2) = four C1 C2 omega A1 E1 A2 E2 := by
  funext x; unfold diffPhase actualPhase four; ring

/-- One actual coefficient tuple, with no primality, sign, major-arc or frequency premises. -/
theorem coeff_rectangle {P : Finset ℕ} {M S V : ℕ} (hM : 0<M) (hP : P ⊆ dyad M)
    (w : Row → ℂ) (hw : ∀ a ∈ P ×ˢ P, ‖w a‖ ≤ 1) (C1 C2 omega A1 E1 A2 E2 : ℝ)
    {γ : ℝ} (hγ : 0<γ) (hbig : γ ≤ ‖poolMean P S V w (actualPhase C1 C2 omega A1 E1 A2 E2)‖) :
    LargeRect M S V P.card γ (four C1 C2 omega A1 E1 A2 E2) := by
  rw [← diff_actualPhase]; exact pool_rectangle hM hP w hw _ hγ hbig

/-- Finite coefficient arrays, possibly complex outside weights, and an independent
bounded short mask for each term. One tuple and one rectangle suffice. Taking `I` a
product indexes the two sides independently; `omega i` may be the carrier difference. -/
theorem array_rectangle {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    (C1 C2 omega A1 E1 A2 E2 : ι → ℝ) {P : Finset ℕ} {M S V : ℕ} (hM : 0<M) (hP : P ⊆ dyad M)
    (w : ι → Row → ℂ) (hw : ∀ i ∈ I, ∀ a ∈ P ×ˢ P, ‖w i a‖ ≤ 1)
    {γ B : ℝ} (hγ : 0<γ) (hB : 0<B) (hmass : ∑ i ∈ I, ‖c i‖ ≤ B)
    (hbig : γ ≤ ‖∑ i ∈ I, c i * poolMean P S V (w i)
        (actualPhase (C1 i) (C2 i) (omega i) (A1 i) (E1 i) (A2 i) (E2 i))‖) :
    ∃ i ∈ I, LargeRect M S V P.card (γ/B) (four (C1 i) (C2 i) (omega i) (A1 i) (E1 i) (A2 i) (E2 i)) := by
  let g i := poolMean P S V (w i) (actualPhase (C1 i) (C2 i) (omega i) (A1 i) (E1 i) (A2 i) (E2 i))
  have hn : I.Nonempty := by
    by_contra he; simp [not_nonempty_iff_eq_empty.mp he] at hbig; linarith
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun j ↦ ‖g j‖) hn
  have h : γ ≤ ‖g i‖*B := hbig.trans <| calc
    ‖∑ j ∈ I, c j * g j‖ ≤ ∑ j ∈ I, ‖c j * g j‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ I, ‖c j‖*‖g i‖ := sum_le_sum fun j hj ↦ by rw [norm_mul]; gcongr; exact hm j hj
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := by simpa only [mul_comm (‖g i‖)] using mul_le_mul_of_nonneg_right hmass (norm_nonneg (g i))
  exact ⟨i,hi,coeff_rectangle hM hP (w i) (hw i hi) _ _ _ _ _ _ _ (div_pos hγ hB) ((div_le_iff₀ hB).mpr h)⟩

/-- On the canonical scales `N=M*L`, `S=2*M*N`, `V=L`, one can use identical
`[-2L,2L]` enclosing sides in all four long variables. Applies unchanged to an array
witness from `array_rectangle`. Includes the endpoint inequalities for rectangular Weyl. -/
theorem common_long_box {M L J : ℕ} {γ : ℝ} {G : (Fin 6 → ℤ) → ℝ} (hM : 0<M) (hγ : 0≤γ)
    (h : LargeRect M (2*M*(M*L)) L J γ G) :
    ∃ z ∈ Icc (L/2) (2*L), lower M (2*L) (2*L) ≤ lower M z L ∧
      upper M z L ≤ upper M (2*L) (2*L) ∧
      (γ^3/10192 * ((J:ℝ)/((M:ℝ)+1))^2) *
        ((Icc (lower M (2*L) (2*L)) (upper M (2*L) (2*L))).card:ℝ) ≤
        ‖rectSum (lower M z L) (upper M z L) G‖ := by
  have hR : rmax (2*M*(M*L)) M = 2*L := by
    rw [rmax, show 2*M*(M*L) = (2*L)*(M*M) by ring, Nat.mul_div_cancel _ (Nat.mul_pos hM hM)]
  obtain ⟨z,hz,he⟩ := h
  rw [hR] at he hz
  have ⟨hz₁,hz₂⟩ := mem_Icc.mp hz
  refine ⟨z, mem_Icc.mpr ⟨by omega,hz₂⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [lower] <;> omega
  · intro i; fin_cases i <;> simp [upper] <;> omega
  · have hc : (Icc (lower M (2*L) (2*L)) (upper M (2*L) (2*L))).card ≤
        4 * (Icc (lower M (2*L) L) (upper M (2*L) L)).card := by
      rw [card_rect,card_rect]
      calc
        _ ≤ (M+1)^2 * (width (2*L) * (2*width L))^2 := by
          apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; apply Nat.mul_le_mul_left
          unfold width; omega
        _ = _ := by ring
    apply le_trans _ he
    calc
      _ ≤ (γ^3/10192 * ((J:ℝ)/((M:ℝ)+1))^2) *
          (4*((Icc (lower M (2*L) L) (upper M (2*L) L)).card:ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); exact_mod_cast hc
      _ = _ := by ring

end Erdos773.SplitMask
