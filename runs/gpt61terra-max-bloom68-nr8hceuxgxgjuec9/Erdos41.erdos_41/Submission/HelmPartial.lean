import Submission.Partial

/-!
# Erdős 41: positive limiting density

A multiscale signed-sum count rules out a positive limit of the normalized
counting function for a B₃ set.  The proof is independent of the admitted
statement in `Submission.Spec`.
-/

open Filter Set
open scoped BigOperators Topology

namespace Erdos41.HelmPartial

/-- The finite set of elements of `A` in the half-open interval `(l, u]`. -/
noncomputable def block (A : Set ℕ) (l u : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc l u).filter (· ∈ A)

@[simp] theorem mem_block (A : Set ℕ) (l u n : ℕ) :
    n ∈ block A l u ↔ l < n ∧ n ≤ u ∧ n ∈ A := by
  classical
  simp [block, and_assoc]

/-- Counting consecutive half-open intervals is additive. -/
theorem block_card_add (A : Set ℕ) (l m u : ℕ) (hlm : l ≤ m) (hmu : m ≤ u) :
    (block A l m).card + (block A m u).card = (block A l u).card := by
  classical
  have hd : Disjoint (block A l m) (block A m u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [mem_block] at hx hy
    omega
  have hu : block A l m ∪ block A m u = block A l u := by
    ext x
    simp only [Finset.mem_union, mem_block]
    constructor
    · rintro (⟨hxl, hxm, hxA⟩ | ⟨hxm, hxu, hxA⟩)
      · exact ⟨hxl, hxm.trans hmu, hxA⟩
      · exact ⟨by omega, hxu, hxA⟩
    · rintro ⟨hxl, hxu, hxA⟩
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨hxl, hxm, hxA⟩
      · exact Or.inr ⟨by omega, hxu, hxA⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- The initial half-open interval has the counting function used in the spec. -/
theorem block_zero_card (A : Set ℕ) (N : ℕ) :
    (block A 0 N).card = (A ∩ Icc 1 N).ncard := by
  classical
  have hs : (↑(block A 0 N) : Set ℕ) = A ∩ Icc 1 N := by
    ext n
    simp only [Finset.mem_coe, mem_block, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨hl, hu, ha⟩
      exact ⟨ha, by omega, hu⟩
    · rintro ⟨ha, hl, hu⟩
      exact ⟨by omega, hu, ha⟩
  rw [← hs, Set.ncard_coe_finset]

/-- Finite signed-sum packing.  The first summand in each triple is chosen
from one of the disjoint first-coordinate bands; the second is larger than
it, and the third lies within `W` above their sum.  Thus all triples, even
across different bands, inject into the `W` possible positive gaps. -/
theorem signed_box_packing
    (A : Set ℕ) (hA : NtupleCondition A 3) (K W : ℕ) (T : Fin K → ℕ)
    (hsep : ∀ i j : Fin K, ∀ a : ℕ,
      T i < a → a ≤ 2 * T i → T j < a → a ≤ 2 * T j → i = j)
    (x y z : Fin K → ℝ)
    (hy0 : ∀ i, 0 ≤ y i) (hz0 : ∀ i, 0 ≤ z i)
    (hx : ∀ i, x i ≤ ((block A (T i) (2 * T i)).card : ℝ))
    (hy : ∀ i, y i ≤ ((block A (2 * T i) (3 * T i)).card : ℝ))
    (hz : ∀ i a b, a ∈ block A (T i) (2 * T i) →
      b ∈ block A (2 * T i) (3 * T i) →
      z i ≤ ((block A (a+b) (a+b+W)).card : ℝ)) :
    (∑ i : Fin K, x i * y i * z i) ≤ (W : ℝ) := by
  classical
  let X (i : Fin K) := {a : ℕ // a ∈ block A (T i) (2 * T i)}
  let Y (i : Fin K) := {b : ℕ // b ∈ block A (2 * T i) (3 * T i)}
  let Z (a b : ℕ) := {c : ℕ // c ∈ block A (a+b) (a+b+W)}
  let (i : Fin K) : Fintype (X i) := Finset.fintypeCoeSort _
  let (i : Fin K) : Fintype (Y i) := Finset.fintypeCoeSort _
  let (a b : ℕ) : Fintype (Z a b) := Finset.fintypeCoeSort _
  let D := Σ i : Fin K, Σ a : X i, Σ b : Y i, Z a.1 b.1
  let : Fintype D := inferInstanceAs (Fintype (Σ i : Fin K, Σ a : X i, Σ b : Y i, Z a.1 b.1))
  let gap : D → Fin W := fun ⟨_, a, b, c⟩ => ⟨c.1 - (a.1 + b.1) - 1, by
    have hc := (mem_block A _ _ _).mp c.2
    omega⟩
  have gap_inj : Function.Injective gap := by
    rintro ⟨i,a,b,c⟩ ⟨j,d,e,f⟩ he
    have hgap : c.1 - (a.1+b.1) - 1 = f.1 - (d.1+e.1) - 1 :=
      congrArg Fin.val he
    have ha := (mem_block A _ _ _).mp a.2
    have hb := (mem_block A _ _ _).mp b.2
    have hc := (mem_block A _ _ _).mp c.2
    have hd := (mem_block A _ _ _).mp d.2
    have he' := (mem_block A _ _ _).mp e.2
    have hf := (mem_block A _ _ _).mp f.2
    have hval : (a.1 : ℤ) + b.1 - c.1 = (d.1 : ℤ) + e.1 - f.1 := by omega
    have hu := Partial.signed_unique_B3 A hA a.1 b.1 c.1 d.1 e.1 f.1
      ha.2.2 hb.2.2 hc.2.2 hd.2.2 he'.2.2 hf.2.2 (by omega) (by omega) hval
    have hab : a.1 = d.1 ∧ b.1 = e.1 := by
      rcases hu.2 with h | h
      · exact h
      · omega
    have hij : i = j := hsep i j a.1 ha.1 ha.2.1 (by omega) (by omega)
    subst j
    have had : a = d := Subtype.ext hab.1
    subst d
    have hbe : b = e := Subtype.ext hab.2
    subst e
    have hcf : c = f := Subtype.ext hu.1
    subst f
    rfl
  have hcard : (Fintype.card D : ℝ) ≤ W := by
    have h := Nat.card_le_card_of_injective gap gap_inj
    rw [Nat.card_eq_fintype_card, Nat.card_fin] at h
    exact_mod_cast h
  have hcard_eq : (Fintype.card D : ℝ) =
      ∑ i : Fin K, ∑ a : X i, ∑ b : Y i, (Fintype.card (Z a.1 b.1) : ℝ) := by
    simp only [D, Fintype.card_sigma, Nat.cast_sum]
  have hterm (i : Fin K) : x i * y i * z i ≤
      ∑ a : X i, ∑ b : Y i, (Fintype.card (Z a.1 b.1) : ℝ) := by
    have hZ (a : X i) : (Fintype.card (Y i) : ℝ) * z i ≤
        ∑ b : Y i, (Fintype.card (Z a.1 b.1) : ℝ) := by
      have hh : (∑ _b : Y i, z i) ≤
          ∑ b : Y i, (Fintype.card (Z a.1 b.1) : ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        simpa [Z, Fintype.card_coe] using hz i a.1 b.1 a.2 b.2
      simpa using hh
    have hY : y i * z i ≤ (Fintype.card (Y i) : ℝ) * z i :=
      mul_le_mul_of_nonneg_right (by simpa [Y, Fintype.card_coe] using hy i) (hz0 i)
    have hsum : (Fintype.card (X i) : ℝ) * (y i * z i) ≤
        ∑ a : X i, ∑ b : Y i, (Fintype.card (Z a.1 b.1) : ℝ) := by
      have hh : (∑ _a : X i, y i * z i) ≤
          ∑ a : X i, ∑ b : Y i, (Fintype.card (Z a.1 b.1) : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        exact hY.trans (hZ a)
      simpa using hh
    have hX : x i * (y i * z i) ≤ (Fintype.card (X i) : ℝ) * (y i * z i) :=
      mul_le_mul_of_nonneg_right (by simpa [X, Fintype.card_coe] using hx i)
        (mul_nonneg (hy0 i) (hz0 i))
    nlinarith [hX, hsum]
  rw [hcard_eq] at hcard
  exact (Finset.sum_le_sum (fun i _ => hterm i)).trans hcard

/-- The bands `(8^i W, 2·8^i W]` are pairwise disjoint. -/
theorem geometric_bands_separated (W : ℕ) (i j a : ℕ)
    (hi₁ : 8^i * W < a) (hi₂ : a ≤ 2 * (8^i * W))
    (hj₁ : 8^j * W < a) (hj₂ : a ≤ 2 * (8^j * W)) : i = j := by
  have hstep (p q : ℕ) (hpq : p < q) :
      2 * (8^p * W) ≤ 8^q * W := by
    have hpow := Nat.pow_le_pow_right (n := 8) (by decide : 1 ≤ 8)
      (Nat.succ_le_iff.mpr hpq)
    have hpow' : 2 * 8^p ≤ 8^q := by
      simp only [pow_succ] at hpow
      omega
    have hmul := Nat.mul_le_mul_right W hpow'
    simpa only [Nat.mul_assoc] using hmul
  rcases lt_trichotomy i j with hij | hij | hij
  · have hh := hstep i j hij
    omega
  · exact hij
  · have hh := hstep j i hij
    omega

/-- A geometric scale is a perfect cube, which avoids rounding its cube root. -/
theorem geometric_scale_cube (M j : ℕ) : (2^j * M)^3 = 8^j * M^3 := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 3, pow_mul]
  norm_num

/-- The nonnegative real cube root of a natural number. -/
noncomputable def cubeRoot (n : ℕ) : ℝ := (n : ℝ) ^ (1/3 : ℝ)

theorem cubeRoot_nonneg (n : ℕ) : 0 ≤ cubeRoot n := by
  dsimp [cubeRoot]
  positivity

theorem cubeRoot_cubed (n : ℕ) : (cubeRoot n)^3 = (n : ℝ) := by
  dsimp [cubeRoot]
  simpa [one_div] using Real.rpow_inv_natCast_pow (x := (n : ℝ)) (n := 3)
    (by positivity) (by norm_num)

theorem cubeRoot_mono {m n : ℕ} (h : m ≤ n) : cubeRoot m ≤ cubeRoot n := by
  dsimp [cubeRoot]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

/-- A cube-root bound used uniformly for all endpoints of a scale. -/
theorem cubeRoot_le_two_mul (u n : ℕ) (hn : n ≤ 8 * u^3) :
    cubeRoot n ≤ 2 * (u : ℝ) := by
  apply (pow_le_pow_iff_left₀ (cubeRoot_nonneg n) (by positivity : 0 ≤ 2*(u:ℝ))
    (by norm_num : (3 : ℕ) ≠ 0)).mp
  have hu : (n : ℝ) ≤ 8 * (u : ℝ)^3 := by exact_mod_cast hn
  rw [cubeRoot_cubed]
  nlinarith [hu]

/-- An elementary quantitative lower bound on the increase of the cube root,
valid uniformly throughout the entire interval up to `8 u³`. -/
theorem cubeRoot_increment (u n L : ℕ) (hupper : n + L ≤ 8 * u^3) :
    (L : ℝ) ≤ 12 * (u : ℝ)^2 * (cubeRoot (n+L) - cubeRoot n) := by
  let r := cubeRoot (n+L)
  let s := cubeRoot n
  let v : ℝ := u
  have hr0 : 0 ≤ r := cubeRoot_nonneg _
  have hs0 : 0 ≤ s := cubeRoot_nonneg _
  have hsr : s ≤ r := cubeRoot_mono (by omega : n ≤ n+L)
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hrle : r ≤ 2*v := cubeRoot_le_two_mul u (n+L) hupper
  have hsle : s ≤ 2*v := hsr.trans hrle
  have hr2 := pow_le_pow_left₀ hr0 hrle 2
  have hs2 := pow_le_pow_left₀ hs0 hsle 2
  have hrs := mul_le_mul hrle hsle hs0 (show 0 ≤ 2*v by positivity)
  have hsquare : r^2 + r*s + s^2 ≤ 12*v^2 := by nlinarith [hr2, hs2, hrs]
  have hd : (L : ℝ) = (r-s) * (r^2 + r*s + s^2) := by
    have hr3 : r^3 = ((n+L : ℕ) : ℝ) := cubeRoot_cubed _
    have hs3 : s^3 = (n : ℝ) := cubeRoot_cubed _
    push_cast at hr3
    nlinarith [hr3, hs3]
  have hh := mul_le_mul_of_nonneg_left hsquare (sub_nonneg.mpr hsr)
  rw [hd]
  change (r-s) * (r^2 + r*s + s^2) ≤ 12*v^2*(r-s)
  nlinarith [hh]

/-- Multiplication by the cube root recovers the finite counting function. -/
theorem density_mul_cubeRoot (A : Set ℕ) (n : ℕ) (hn : 0 < n) :
    Partial.density A n * cubeRoot n = ((block A 0 n).card : ℝ) := by
  rw [block_zero_card]
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < cubeRoot n := by dsimp [cubeRoot]; positivity
  change (((A ∩ Icc 1 n).ncard : ℝ) / cubeRoot n) * cubeRoot n = _
  exact div_mul_cancel₀ _ (ne_of_gt hp)

/-- Uniform interval count from a relative asymptotic estimate.  The scale
parameter `C` allows the window to be as short as `u³ / C`; the quality of
the global approximation is chosen accordingly. -/
theorem block_lower_of_density_approx
    (A : Set ℕ) (α ε C : ℝ) (N₀ u n L : ℕ)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (herror : 96 * ε * C ≤ α)
    (hdensity : ∀ t ≥ N₀, α - ε ≤ Partial.density A t ∧
      Partial.density A t ≤ α + ε)
    (hn₀ : N₀ ≤ n) (hn : 0 < n) (hupper : n+L ≤ 8*u^3)
    (hscale : (u : ℝ)^3 ≤ C * (L : ℝ)) :
    α * (L : ℝ) ≤ 24 * (u : ℝ)^2 * ((block A n (n+L)).card : ℝ) := by
  let r := cubeRoot (n+L)
  let s := cubeRoot n
  let v : ℝ := u
  let B : ℝ := (block A n (n+L)).card
  have hr0 : 0 ≤ r := cubeRoot_nonneg _
  have hs0 : 0 ≤ s := cubeRoot_nonneg _
  have hsr : s ≤ r := cubeRoot_mono (by omega : n ≤ n+L)
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hrle : r ≤ 2*v := cubeRoot_le_two_mul u (n+L) hupper
  have hends : r+s ≤ 4*v := by linarith
  have hdiff := cubeRoot_increment u n L hupper
  have hαdiff := mul_le_mul_of_nonneg_left hdiff hα
  have hn' : N₀ ≤ n+L := by omega
  have hdn := hdensity n hn₀
  have hdnL := hdensity (n+L) hn'
  have hcounts : ((block A 0 (n+L)).card : ℝ) =
      ((block A 0 n).card : ℝ) + B := by
    have hh := block_card_add A 0 n (n+L) (by omega) (by omega)
    dsimp [B]
    exact_mod_cast hh.symm
  have hlower := mul_le_mul_of_nonneg_right hdnL.1 hr0
  have hupper' := mul_le_mul_of_nonneg_right hdn.2 hs0
  have heq1 := density_mul_cubeRoot A (n+L) (by omega)
  have heq2 := density_mul_cubeRoot A n hn
  have hblock : α * (r-s) ≤ B + ε*(r+s) := by
    nlinarith [hlower, hupper', heq1, heq2, hcounts]
  have herr1 := mul_le_mul_of_nonneg_left hends hε
  have herr2 := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 48*ε by positivity)
  have herr3 := mul_le_mul_of_nonneg_right herror (show 0 ≤ (L:ℝ) by positivity)
  have herrcubed : 48*ε*v^3 ≤ α*(L:ℝ)/2 := by
    nlinarith [herr2, herr3]
  have hprod : 0 ≤ 12*v^2 := by positivity
  have hblock' := mul_le_mul_of_nonneg_left hblock hprod
  have herr1' := mul_le_mul_of_nonneg_left herr1 hprod
  change α * (L:ℝ) ≤ 24*v^2*B
  nlinarith [hαdiff, hblock', herr1', herrcubed]

/-- Quantitative multiscale obstruction.  The approximation is required with
an error depending on the fixed number of scales `K`. -/
theorem multiscale_density_obstruction
    (A : Set ℕ) (hA : NtupleCondition A 3)
    (α ε : ℝ) (K N₀ : ℕ) (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (herror : 96 * ε * (8 : ℝ)^K ≤ α)
    (hdensity : ∀ t ≥ N₀, α - ε ≤ Partial.density A t ∧
      Partial.density A t ≤ α + ε) :
    (K : ℝ) * (α / 24)^3 ≤ 1 := by
  classical
  let M : ℕ := max 1 N₀
  let W : ℕ := M^3
  let C : ℝ := 8^K
  let β : ℝ := α / 24
  let q : Fin K → ℕ := fun i => 2^i.val
  let u : Fin K → ℕ := fun i => q i * M
  let T : Fin K → ℕ := fun i => (u i)^3
  have hM : 0 < M := by dsimp [M]; omega
  have hN₀M : N₀ ≤ M := by dsimp [M]; omega
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hWpos : 0 < W := by dsimp [W]; positivity
  have hMW : M ≤ W := by dsimp [W]; exact Nat.le_pow (by decide : 0 < 3)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have herr : 96 * ε * C ≤ α := herror
  have hqpos (i : Fin K) : 0 < (q i : ℝ) := by dsimp [q]; positivity
  have hupos (i : Fin K) : 0 < u i := by dsimp [u, q]; positivity
  have hT (i : Fin K) : T i = 8^i.val * W := by
    dsimp [T, u, q, W]
    exact geometric_scale_cube M i.val
  have hWT (i : Fin K) : W ≤ T i := by
    rw [hT i]
    exact Nat.le_mul_of_pos_left W (by positivity)
  have hTpos (i : Fin K) : 0 < T i := lt_of_lt_of_le hWpos (hWT i)
  have hN₀T (i : Fin K) : N₀ ≤ T i := (hN₀M.trans hMW).trans (hWT i)
  have hsep : ∀ i j : Fin K, ∀ a : ℕ,
      T i < a → a ≤ 2*T i → T j < a → a ≤ 2*T j → i = j := by
    intro i j a hi₁ hi₂ hj₁ hj₂
    apply Fin.ext
    exact geometric_bands_separated W i.val j.val a
      (by simpa only [hT i] using hi₁) (by simpa only [hT i] using hi₂)
      (by simpa only [hT j] using hj₁) (by simpa only [hT j] using hj₂)
  have hscaleW (i : Fin K) : (u i : ℝ)^3 ≤ C * (W : ℝ) := by
    have hp : (8 : ℕ)^i.val ≤ 8^K :=
      Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.le_of_lt i.isLt)
    have ht : T i ≤ 8^K * W := by
      rw [hT i]
      exact Nat.mul_le_mul_right W hp
    have ht' : (T i : ℝ) ≤ (8:ℝ)^K * (W:ℝ) := by exact_mod_cast ht
    simpa only [T, Nat.cast_pow, C] using ht'
  have hscaleT (i : Fin K) : (u i : ℝ)^3 ≤ C * (T i : ℝ) := by
    have hwt : (W : ℝ) ≤ (T i : ℝ) := by exact_mod_cast hWT i
    exact (hscaleW i).trans (mul_le_mul_of_nonneg_left hwt hC)
  have hlong (i : Fin K) (n : ℕ) (hn₀ : N₀ ≤ n) (hn : 0 < n)
      (hnupper : n + T i ≤ 8*T i) :
      β * (u i : ℝ) ≤ ((block A n (n+T i)).card : ℝ) := by
    have hloc := block_lower_of_density_approx A α ε C N₀ (u i) n (T i)
      hα hε herr hdensity hn₀ hn (by simpa only [T] using hnupper) (hscaleT i)
    have hcastT : (T i : ℝ) = (u i : ℝ)^3 := by simp only [T, Nat.cast_pow]
    rw [hcastT] at hloc
    have hsq : 0 < (u i : ℝ)^2 := by
      have : 0 < (u i : ℝ) := by exact_mod_cast hupos i
      positivity
    have hmul : (u i : ℝ)^2 * (α*(u i : ℝ)) ≤
        (u i : ℝ)^2 * (24 * ((block A n (n+T i)).card : ℝ)) := by
      nlinarith [hloc]
    have hc := (mul_le_mul_iff_right₀ hsq).mp hmul
    dsimp [β]
    linarith
  have hX (i : Fin K) : β * (u i : ℝ) ≤
      ((block A (T i) (2*T i)).card : ℝ) := by
    have hh := hlong i (T i) (hN₀T i) (hTpos i) (by omega)
    have heq : T i + T i = 2*T i := by omega
    simpa only [heq] using hh
  have hY (i : Fin K) : β * (u i : ℝ) ≤
      ((block A (2*T i) (3*T i)).card : ℝ) := by
    have hh := hlong i (2*T i) (by have := hN₀T i; omega)
      (by have := hTpos i; omega) (by omega)
    have heq : 2*T i + T i = 3*T i := by omega
    simpa only [heq] using hh
  have hZ (i : Fin K) (a b : ℕ)
      (ha : a ∈ block A (T i) (2*T i))
      (hb : b ∈ block A (2*T i) (3*T i)) :
      β * (M : ℝ) / (q i : ℝ)^2 ≤ ((block A (a+b) (a+b+W)).card : ℝ) := by
    have ha' := (mem_block A _ _ _).mp ha
    have hb' := (mem_block A _ _ _).mp hb
    have hn₀ : N₀ ≤ a+b := by have := hN₀T i; omega
    have hn : 0 < a+b := by have := hTpos i; omega
    have hupp : a+b+W ≤ 8*(u i)^3 := by
      change a+b+W ≤ 8*T i
      have := hWT i
      omega
    have hloc := block_lower_of_density_approx A α ε C N₀ (u i) (a+b) W
      hα hε herr hdensity hn₀ hn hupp (hscaleW i)
    have hloc' : α*(M:ℝ)^3 ≤ 24*((q i:ℝ)*(M:ℝ))^2 *
        ((block A (a+b) (a+b+W)).card : ℝ) := by
      simpa only [W, Nat.cast_pow, u, Nat.cast_mul] using hloc
    have hmul : (M:ℝ)^2 * (α*(M:ℝ)) ≤
        (M:ℝ)^2 * (24*(q i:ℝ)^2*((block A (a+b) (a+b+W)).card : ℝ)) := by
      nlinarith [hloc']
    have hc := (mul_le_mul_iff_right₀ (show 0 < (M:ℝ)^2 by positivity)).mp hmul
    apply (div_le_iff₀ (show 0 < (q i:ℝ)^2 by positivity)).2
    dsimp [β]
    nlinarith [hc]
  have hpacking := signed_box_packing A hA K W T hsep
    (fun i => β * (u i : ℝ)) (fun i => β * (u i : ℝ))
    (fun i => β * (M : ℝ) / (q i : ℝ)^2)
    (by intro i; positivity) (by intro i; positivity) hX hY hZ
  have hterm (i : Fin K) :
      (β * (u i : ℝ)) * (β * (u i : ℝ)) * (β * (M : ℝ) / (q i : ℝ)^2) =
        β^3 * (M : ℝ)^3 := by
    have hq : (q i : ℝ) ≠ 0 := ne_of_gt (hqpos i)
    have hu : (u i : ℝ) = (q i : ℝ) * (M : ℝ) := by simp only [u, Nat.cast_mul]
    rw [hu]
    field_simp
  have hsum : (∑ i : Fin K, (β * (u i : ℝ)) * (β * (u i : ℝ)) *
      (β * (M : ℝ) / (q i : ℝ)^2)) =
      (K : ℝ) * (β^3 * (M : ℝ)^3) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hpacking
  have hc : ((K : ℝ)*β^3)*(M : ℝ)^3 ≤ 1*(M : ℝ)^3 := by
    dsimp [W] at hpacking
    push_cast at hpacking
    nlinarith [hpacking]
  have hfinal := (mul_le_mul_iff_left₀ (show 0 < (M : ℝ)^3 by positivity)).mp hc
  simpa only [one_mul, β] using hfinal

/-- For a B₃ set, the normalized counting function cannot converge to a
strictly positive real number.  No infinitude hypothesis is needed. -/
theorem density_not_tendsto_positive (A : Set ℕ) (hA : NtupleCondition A 3)
    {α : ℝ} (hα : 0 < α) : ¬ Tendsto (Partial.density A) atTop (𝓝 α) := by
  intro hlim
  have hβ : 0 < (α / 24)^3 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ((α / 24)^3))
  let ε : ℝ := α / (96 * (8:ℝ)^K)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlower : ∀ᶠ n in atTop, α-ε < Partial.density A n :=
    (tendsto_order.mp hlim).1 (α-ε) (by linarith)
  have hupper : ∀ᶠ n in atTop, Partial.density A n < α+ε :=
    (tendsto_order.mp hlim).2 (α+ε) (by linarith)
  have hnear : ∀ᶠ n in atTop, α-ε ≤ Partial.density A n ∧
      Partial.density A n ≤ α+ε := by
    filter_upwards [hlower, hupper] with n hn hm
    exact ⟨le_of_lt hn, le_of_lt hm⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hnear
  have herr : 96 * ε * (8:ℝ)^K ≤ α := by
    dsimp [ε]
    have hnonzero : (8:ℝ)^K ≠ 0 := by positivity
    field_simp
    norm_num
  have hquant := multiscale_density_obstruction A hA α ε K N₀
    (le_of_lt hα) (le_of_lt hε) herr hN₀
  have hlarge : 1 < (K:ℝ) * (α/24)^3 := by
    have h := (div_lt_iff₀ hβ).mp hK
    simpa only [mul_comm] using h
  linarith

/-- The same statement with the counting expression written out explicitly. -/
theorem normalized_density_not_tendsto_positive
    (A : Set ℕ) (hA : NtupleCondition A 3) {α : ℝ} (hα : 0 < α) :
    ¬ Tendsto (fun N : ℕ => ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ))
      atTop (𝓝 α) :=
  density_not_tendsto_positive A hA hα

/-- If the normalized density of a B₃ set converges at all, its limit is zero. -/
theorem density_limit_eq_zero (A : Set ℕ) (hA : NtupleCondition A 3) {α : ℝ}
    (hlim : Tendsto (Partial.density A) atTop (𝓝 α)) : α = 0 := by
  have hnonneg : 0 ≤ α := ge_of_tendsto hlim (Eventually.of_forall (Partial.density_nonneg A))
  by_contra hn
  have hpos : 0 < α := lt_of_le_of_ne hnonneg (Ne.symm hn)
  exact density_not_tendsto_positive A hA hpos hlim

/-- A hypothetical B₃ set with nonzero lower density must have genuine
oscillation: its lower and upper normalized densities are distinct.  Here the
finite upper density bound from `Submission.Partial` is essential. -/
theorem density_liminf_zero_or_oscillates (A : Set ℕ) (hA : NtupleCondition A 3) :
    atTop.liminf (Partial.density A) = 0 ∨
      atTop.liminf (Partial.density A) < atTop.limsup (Partial.density A) := by
  have hbounded_above : atTop.IsBoundedUnder (· ≤ ·) (Partial.density A) := by
    refine ⟨3, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
    intro N hN
    exact Partial.density_bounded A hA N hN
  have hbounded_below : atTop.IsBoundedUnder (· ≥ ·) (Partial.density A) :=
    Filter.isBoundedUnder_of ⟨0, Partial.density_nonneg A⟩
  have hnonneg : 0 ≤ atTop.liminf (Partial.density A) :=
    Filter.le_liminf_of_le hbounded_above.isCoboundedUnder_ge
      (Eventually.of_forall (Partial.density_nonneg A))
  by_cases hzero : atTop.liminf (Partial.density A) = 0
  · exact Or.inl hzero
  · right
    have hpos : 0 < atTop.liminf (Partial.density A) :=
      lt_of_le_of_ne hnonneg (Ne.symm hzero)
    have hle := Filter.liminf_le_limsup hbounded_above hbounded_below
    apply lt_of_le_of_ne hle
    intro heq
    have hlim : Tendsto (Partial.density A) atTop
        (𝓝 (atTop.liminf (Partial.density A))) :=
      tendsto_of_liminf_eq_limsup rfl heq.symm hbounded_above hbounded_below
    exact density_not_tendsto_positive A hA hpos hlim

#print axioms signed_box_packing
#print axioms block_lower_of_density_approx
#print axioms multiscale_density_obstruction
#print axioms normalized_density_not_tendsto_positive
#print axioms density_limit_eq_zero
#print axioms density_liminf_zero_or_oscillates

end Erdos41.HelmPartial
