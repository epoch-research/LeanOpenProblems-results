import Submission.LongGaps
import Submission.Geometry

/-!
# Sparse progressions for testing mixed statistics

Each progression has scale `X=2^x`, step the primorial through `w`, and a
window of length `L`. There is a common lower bound for the nominal prime
counts in the prescribed intervals, even with a sufficiently small upper
bound for the nominal prime count in the *entire* window. The ratio `w/x`
can be taken arbitrarily small after both count bounds are fixed.
-/

open Filter Real Finset
open scoped Topology

namespace Erdos5
open Sift

structure Row where
  x : ℕ
  w : ℕ
  L : ℕ
  v : ℕ

namespace Row

variable (R : Row) {C ε : ℝ}

def X := 2^R.x
def W := primorial R.w
def M := R.X / R.W
def u := R.W * (R.M+1) + R.v % R.W
def V := live (Icc 0 R.L) R.v R.w
noncomputable def d := (1 / log R.X) / den R.w
noncomputable def count (G : Locations C ε) (i : ℕ) : ℝ :=
  (G.block R.V R.X i).card * R.d
noncomputable def sample := progression R.u R.W R.M
noncomputable def P (G : Locations C ε) (i n : ℕ) : ℝ :=
  blockCount (G.block R.V R.X i) n / R.count G i

/-- `δ` is the target for the moment errors, `c` the common lower count bound. -/
structure Ready (G : Locations C ε) (c δ : ℝ) : Prop where
  w_min : 6 ≤ R.w
  w_max : 100*R.w ≤ R.x
  length : R.L ≤ R.w^2
  small : (R.V.card : ℝ) * R.d * (2048 * 200^3) ≤ δ
  lower : ∀ i ≤ G.r, c ≤ R.count G i

/-- The remaining statistical condition is on a finite progression. -/
def HasTiers (G : Locations C ε) (δ : ℝ) : Prop :=
  ∃ (T : ℕ) (B : ℕ → ℕ → ℕ → ℝ) (η D : ℝ),
    4 * η + D / T ≤ δ ∧ R.sample.TierBounds G.r T (R.P G) B η D

lemma log_X : log R.X = R.x * log 2 := by
  unfold X
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]

lemma W_pos : 0 < R.W := primorial_pos _

lemma start : R.X ≤ R.u := by
  have := Nat.lt_mul_div_succ R.X R.W_pos
  exact this.le.trans (Nat.le_add_right _ _)

lemma live_shifts (hw : R.w < R.u) (m : ℕ) {h : ℕ} (hh : h ≤ R.L)
    (hp : (R.u + R.W*m + h).Prime) : h ∈ R.V := by
  have hmod : R.u + R.W*m ≡ R.v [MOD R.W] := by
    simp only [Nat.ModEq, u, Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_mod]
  rw [V, ← live_congr hmod]
  exact prime_live (hw.trans_le (Nat.le_add_right ..)) (mem_Icc.mpr ⟨Nat.zero_le _,hh⟩) hp

lemma W_upper : R.W ≤ 2^(2*R.w) := by
  rw [pow_mul]
  exact primorial_le_four_pow _

lemma end_point (hw : 6 ≤ R.w) (hx : 100*R.w ≤ R.x) (hl : R.L ≤ R.w^2) :
    ((R.u + R.W*R.M + R.L : ℕ) : ℝ) ≤ 3 * (R.X : ℝ) := by
  have hL : R.L ≤ 2^(2*R.w) := by
    apply hl.trans
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hX : 4 * 2^(2*R.w) ≤ R.X := by
    rw [show 4 = (2:ℕ)^2 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := R.W_upper
  have h2 : R.W*R.M ≤ R.X := Nat.mul_div_le ..
  have h3 := Nat.mod_lt R.v R.W_pos
  unfold u
  rw [Nat.mul_succ]
  exact_mod_cast (show R.W * R.M + R.W + R.v % R.W + R.W * R.M + R.L ≤ 3 * R.X by omega)

lemma samples (hx : 100*R.w ≤ R.x) : (2^(R.x/100))^48 ≤ R.M := by
  rw [M, Nat.le_div_iff_mul_le R.W_pos, ← pow_mul]
  refine (Nat.mul_le_mul_left _ R.W_upper).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma d_pos (hx : 0 < R.x) : 0 < R.d := by
  rw [d, log_X]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  exact div_pos (by positivity) (den_pos _)

lemma factor_le (hx : 200 ≤ R.x) : scaleFactor R.w (2^(R.x/100)) ≤ 200 * R.d := by
  change (1 / log (↑(2^(R.x/100) : ℕ) : ℝ)) / den R.w ≤ 200 * ((1 / log R.X) / den R.w)
  rw [← mul_div_assoc, ← mul_div_assoc, R.log_X, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  refine div_le_div_of_nonneg_right ?_ (den_pos _).le
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hx' : 0 < R.x/100 := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (R.x : ℝ) ≤ 200 * ↑(R.x / 100) := by
    exact_mod_cast (show R.x ≤ 200 * (R.x/100) by omega)
  linarith only [mul_le_mul_of_nonneg_right h h2.le]

theorem atScale {G : Locations C ε} {c δ : ℝ} (hg : R.Ready G c δ) (hc : 0 < c)
    (hδ : (2*(G.r : ℝ)^2 + 3) * δ < 1) (hs : R.HasTiers G δ) :
    AtScale C ε R.X := by
  obtain ⟨T,B,η,D,herr,hstats⟩ := hs
  have hw := hg.w_min
  have hx := hg.w_max
  have hd := R.d_pos (by omega)
  have hX : 1 < R.X := Nat.one_lt_pow (by omega) (by norm_num)
  have hu : 2^(R.x/100) < R.u := (Nat.pow_lt_pow_right (by norm_num : 1 < 2)
    (show R.x/100 < R.x by omega)).trans_le R.start
  have hr : R.w ≤ 2^(R.x/100) := le_trans (show R.w ≤ R.x/100 by omega) Nat.lt_two_pow_self.le
  refine G.atScale (V := R.V) hw hr hu (R.samples hx) R.W_pos ?_ hg.length
    (by exact_mod_cast hX : (1:ℝ) < R.X) (Nat.cast_le.mpr R.start) (R.end_point hw hx hg.length)
    (filter_subset _ _) (fun m _ _ hh => R.live_shifts (hr.trans_lt hu) m hh)
    ?_ ?_ hd hδ herr hstats
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact hp'.coprime_iff_not_dvd.mpr fun h => (mem_Ioc.mp hp).1.not_ge
      (hp'.dvd_primorial_iff.mp h)
  · have he := R.factor_le (by omega)
    have h0 := scaleFactor_pos (w := R.w) (R := 2^(R.x/100)) (by omega)
    calc
      _ ≤ R.V.card * (2048 * (200 * R.d)^3) := by gcongr
      _ = R.d^2 * (R.V.card * R.d * (2048 * 200^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg.small (sq_nonneg _)
  · intro i hi
    by_contra he
    have h := hc.trans_le (hg.lower i hi)
    simp [count, not_nonempty_iff_eq_empty.mp he] at h

end Row

namespace Row
variable (R : Row) {C ε : ℝ}

lemma d_range (hw : 6 ≤ R.w) (hx : R.w ≤ R.x) (hx' : R.x ≤ R.w^2) :
    log R.x / (2*R.x) ≤ R.d ∧ R.d ≤ 112 * log R.x / R.x := by
  have hℓ := log_pos (by exact_mod_cast (show 1 < R.w by omega) : 1 < (R.w : ℝ))
  have hl := log_le_log (Nat.cast_pos.mpr (show 0 < R.w by omega)) (Nat.cast_le.mpr hx)
  have hl' := log_le_log (Nat.cast_pos.mpr (show 0 < R.x by omega)) (Nat.cast_le.mpr hx')
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hl'
  have hl₂ : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₂ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hx0 := Nat.cast_pos (α := ℝ) |>.mpr (show 0 < R.x by omega)
  have hd := den_log (show 1 < R.w by omega)
  have hd0 := den_pos R.w
  have h1 : 1/(den R.w) ≤ 56 * log R.x := by
    refine le_trans ((div_le_iff₀ hd0).mpr hd.1) ?_
    linarith only [hl]
  have h2 : log R.x / 2 ≤ 1 / den R.w := by
    rw [le_div_iff₀ hd0]
    linarith only [hd.2, mul_le_mul_of_nonneg_right hl' hd0.le]
  have h2' : 0 < log 2 := by linarith
  have hform : R.d = 1 / den R.w / log 2 / R.x := by rw [d, R.log_X]; ring
  rw [hform, ← div_div]
  constructor
  · rw [div_le_div_iff_of_pos_right hx0, le_div_iff₀ h2']
    linarith only [h2, mul_le_mul_of_nonneg_right h₂ (hℓ.le.trans hl)]
  · rw [div_le_div_iff_of_pos_right hx0, div_le_iff₀ h2']
    linarith only [h1, mul_le_mul_of_nonneg_left hl₂ (hℓ.le.trans hl)]

private lemma cap {δ : ℝ} (hw : 6 ≤ R.w) (hx : R.w ≤ R.x) (hx' : R.x ≤ R.w^2)
    (h : (R.V.card : ℝ) ≤ δ/(112 * (2048 * 200^3)) * R.x / log R.x) :
    (R.V.card : ℝ) * R.d * (2048 * 200^3) ≤ δ := by
  have hx0 := Nat.cast_pos (α := ℝ) |>.mpr (show 0 < R.x by omega)
  have hlog := log_pos (show (1:ℝ) < R.x by exact_mod_cast (show 1 < R.x by omega))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h (R.d_range hw hx hx').2
    (R.d_pos (by omega)).le ((Nat.cast_nonneg _).trans h)) (by norm_num)).trans_eq ?_
  field_simp

private lemma population {c : ℝ} (G : Locations C ε) (i : ℕ)
    (hw : 6 ≤ R.w) (hx : R.w ≤ R.x) (hx' : R.x ≤ R.w^2) (hi : i ≤ G.r)
    (hL : G.size * log 2 * R.x ≤ R.L)
    (h : c * R.x / log R.x ≤ ((live (segment (G.left i * log 2)
      ((G.left i + G.width) * log 2) R.x) R.v R.w).card : ℝ)) : c/2 ≤ R.count G i := by
  have hx0 := Nat.cast_pos (α := ℝ) |>.mpr (show 0 < R.x by omega)
  have hlog := log_pos (show (1:ℝ) < R.x by exact_mod_cast (show 1 < R.x by omega))
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨ha,hb⟩ := G.inside i hi
  have hs : live (segment (G.left i * log 2) ((G.left i + G.width) * log 2) R.x) R.v R.w ⊆
      G.block R.V R.X i := by
    intro n hn
    obtain ⟨hn,hv⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := (mem_segment (mul_pos ha h2).le hx0.le).mp hn
    have h₃ : (n:ℝ) ≤ R.L := h₂.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb h2.le) hx0.le).trans hL)
    have hpos := mul_pos hx0 h2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.cast_le.mp h₃⟩,hv⟩,?_⟩
    rw [Set.mem_Icc, R.log_X, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith only [h₁,h₂]
  unfold count
  have h' := h.trans (Nat.cast_le.mpr (card_le_card hs))
  have hd := (R.d_range hw hx hx').1
  calc
    c/2 = c * R.x / log R.x * (log R.x / (2*R.x)) := by field_simp
    _ ≤ _ := mul_le_mul h' hd (by positivity) (Nat.cast_nonneg _)

/-- The scale bound `Y` and the desired sparseness of the primorial `W`
can be chosen *after* the uniform lower count `c` is given. -/
theorem available (G : Locations C ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y B : ℕ, ∃ R : Row, Y ≤ R.x ∧ B*R.w ≤ R.x ∧ R.Ready G c δ := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,hK⟩ := exists_nat_gt (max (G.size * log 2) 1)
  have hK' : 0 < K := Nat.cast_pos.mp ((lt_of_lt_of_le zero_lt_one (le_max_right ..)).trans hK)
  have hk := (le_max_left ..).trans hK.le
  let a (i) := G.left i * log 2
  let b (i) := (G.left i + G.width) * log 2
  have ha (i) (hi : i ≤ G.r) : 0 < a i ∧ a i < b i ∧ b i ≤ K := by
    obtain ⟨h,h'⟩ := G.inside i hi
    exact ⟨mul_pos h h2,mul_lt_mul_of_pos_right (lt_add_of_pos_right _ G.pos) h2,
      (mul_le_mul_of_nonneg_right h' h2.le).trans hk⟩
  obtain ⟨c,hc,h⟩ := sparse ha hK' (show (0:ℝ) < δ/(112 * (2048 * 200^3)) by positivity)
  refine ⟨c/2,half_pos hc,fun Y B => ?_⟩
  let A := B+100
  have hA : 0 < A := by unfold A; omega
  obtain ⟨x,hx,_,v,hcap,hpop⟩ := h A hA (max Y ((6+2*K*A)*A))
  let w := x/A
  let S : Row := ⟨x,w,K*x,v⟩
  have hlarge : 6+2*K*A ≤ w := (Nat.le_div_iff_mul_le hA).mpr (le_of_max_le_right hx)
  have hw : 6 ≤ w := by omega
  have h1 : A*w ≤ x := Nat.mul_div_le ..
  have hw' : 100*w ≤ x := (Nat.mul_le_mul_right w (by unfold A; omega : 100 ≤ A)).trans h1
  have hwx : w ≤ x := by omega
  have hl : K*x ≤ w^2 := by
    have ht : x ≤ A * (2*w) := (Nat.lt_mul_div_succ x hA).le.trans
      (Nat.mul_le_mul_left _ (show w + 1 ≤ 2*w by omega))
    calc
      _ ≤ K * (A * (2*w)) := Nat.mul_le_mul_left _ ht
      _ = (2*K*A)*w := by ring
      _ ≤ w^2 := by rw [sq]; exact Nat.mul_le_mul_right w (by omega)
  have hx' : x ≤ w^2 := (Nat.le_mul_of_pos_left _ hK').trans hl
  refine ⟨S,le_of_max_le_left hx,(Nat.mul_le_mul_right w (by unfold A; omega : B ≤ A)).trans h1,
    hw,hw',hl,S.cap hw hwx hx' hcap,fun i hi => ?_⟩
  refine S.population G i hw hwx hx' hi ?_ (hpop i hi)
  change G.size * log 2 * x ≤ (↑(K*x) : ℝ)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)

end Row

/-- A sufficient uniform estimate on mixed statistics. -/
theorem gap_limits_of_row_estimates
    (est : ∀ {a e : ℝ}, 0 < a → 0 < e → ∀ G : Locations a e, ∀ c δ : ℝ,
      0 < c → 0 < δ → ∃ Y B : ℕ, ∀ R : Row, Y ≤ R.x → B*R.w ≤ R.x →
        R.Ready G c δ → R.HasTiers G δ)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 C) := by
  refine gap_limits_of_approximations ?_ C hC
  intro a ha e he N
  obtain ⟨G⟩ := locations_exist ha he
  let δ := 1 / (2*(G.r : ℝ)^2 + 4)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : (2*(G.r : ℝ)^2+3)*δ < 1 := by
    rw [show δ = _ from rfl, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨c,hc,h⟩ := Row.available G hd
  obtain ⟨Y,B,h'⟩ := est ha he G c δ hc hd
  obtain ⟨R,hY,hB,hg⟩ := h (max Y N) B
  exact ⟨R.X, Nat.cast_le.mpr ((le_of_max_le_right hY).trans Nat.lt_two_pow_self.le),
    R.atScale hg hc hs (h' R (le_of_max_le_left hY) hB hg)⟩

end Erdos5
