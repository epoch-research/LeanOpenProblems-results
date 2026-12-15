import Submission.TwoSets
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.Pi

/-! Rounding with an arbitrary linear term. The saving is obtained recursively by
extracting independent pieces of equal mass. When no piece can be extracted we
subdivide the units, keeping the prescribed mass fraction unchanged. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w x y z : V → ℝ}

lemma indep_mean (cf : G.CliqueFree 3) (hw : 0 ≤ w) (ht : 0 < mass w) :
    ∃ x, 0 ≤ x ∧ x ≤ w ∧ E G x x = 0 ∧ E G w w = mass x * mass w := by
  have h : mass w * (E G w w / mass w) ≤ ∑ i, w i * nb G w i := by
    rw [mul_div_cancel₀ _ ht.ne']; exact le_rfl
  obtain ⟨i, hi⟩ := max_ge_mean (nb G w) hw ht h
  obtain ⟨u, hu, hu', hum⟩ := trim (near_pos G hw i) (div_nonneg (E_pos G hw hw) ht.le)
      (show E G w w / mass w ≤ mass (near G w i) from hi)
  exact ⟨u, hu, hu'.trans (near_le G hw i), E_zero_of_le hu hu' (E_near cf w i),
    by rw [hum, div_mul_cancel₀ _ ht.ne']⟩

lemma mantel (cf : G.CliqueFree 3) (hw : 0 ≤ w) : 2 * E G w w ≤ mass w ^ 2 := by
  by_cases ht : 0 < mass w
  · have := nonempty_of_mass ht
    obtain ⟨i, -, hi⟩ := exists_max_image univ (nb G w) univ_nonempty
    let u := near G w i
    have hu : 0 ≤ u := near_pos G hw i
    have hv : 0 ≤ w - u := sub_nonneg.mpr (near_le G hw i)
    have h := E_upper (G := G) (y := w) hv (a := mass u) fun j _ => hi j (mem_univ _)
    have h' := E_bound G hu hv
    have he : E G u u = 0 := E_near cf _ _
    rw [E_sub_left, mass_sub] at h
    rw [E_sub_right, mass_sub, he] at h'
    linarith only [h, h', sq_nonneg (mass w - 2 * mass u)]
  · have hz := le_antisymm (not_lt.mp ht) (mass_nonneg hw)
    have h := E_bound G hw hw
    rw [hz] at h ⊢; linarith

/-- A deterministic way to express a rounding result with fixed marginals:
for every offset and multiplier there is a choice realizing the gain. -/
def Save (G : SimpleGraph V) (w : V → ℝ) (p K : ℝ) : Prop :=
  ∀ (b : V → ℝ) (a : ℝ), ∃ u, 0 ≤ u ∧ u ≤ w ∧ mass u = p * mass w ∧
    let q := b + a • (u - p • w)
    E G q q + a^2 * p * (1-p) * K ≤ E G b b

variable {p K H : ℝ}

lemma Save.weaken (s : Save G w p K) (hp : 0 ≤ p) (hp' : p ≤ 1) (hle : H ≤ K) :
    Save G w p H := by
  intro b a
  obtain ⟨u, hu, hw, hm, he⟩ := s b a
  exact ⟨u, hu, hw, hm, le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg (sq_nonneg a) hp)
      (sub_nonneg.mpr hp')))) he⟩

lemma save_zero (G : SimpleGraph V) (hw : 0 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Save G w p 0 := by
  intro b a
  exact ⟨p • w, scale_pos hp hw, scale_le hw hp', mass_smul _ _, by simp⟩

lemma save_endpoint (G : SimpleGraph V) (hw : 0 ≤ w) (he : p = 0 ∨ p = 1) (K : ℝ) :
    Save G w p K := by
  intro b a
  rcases he with rfl | rfl
  · exact ⟨0, le_rfl, hw, by simp [mass], by simp⟩
  · exact ⟨w, hw, le_rfl, by simp, by simp⟩

lemma save_two (cf : G.CliqueFree 3) (hw : 0 ≤ w) (ht : 0 < mass w) :
    Save G w (1/2) (E G w w - (3/8) * mass w ^ 2) := by
  by_cases h : E G w w ≤ 3/8 * mass w ^ 2
  · exact (save_zero G hw (by norm_num) (by norm_num)).weaken (by norm_num) (by norm_num)
      (sub_nonpos.mpr h)
  obtain ⟨x, hx, hxw, hz, hm⟩ := indep_mean cf hw ht
  let v := w - x
  have hv : 0 ≤ v := sub_nonneg.mpr hxw
  have he : E G w w = 2 * E G v x + E G v v := by
    simp only [v, E_sub_left, E_sub_right, hz, E_comm G x w]; ring
  let d := mass x
  let t := mass w
  have hd : 0 ≤ d := mass_nonneg hx
  have hd' : 2*d ≤ t := by
    apply le_of_mul_le_mul_right _ ht
    change 2*mass x*mass w ≤ mass w*mass w
    linarith only [hm, mantel cf hw]
  let c := d / (t-d)
  have ht' : 0 < t-d := by change 0 < t at ht; linarith
  have hc : 0 ≤ c := div_nonneg hd ht'.le
  have hc' : c ≤ 1 := (div_le_iff₀ ht').mpr (by linarith)
  have hcd : c * (t-d) = d := div_mul_cancel₀ _ ht'.ne'
  let f := x - c • v
  have hf : mass f = 0 := by
    rw [show f = x - c • v from rfl, mass_sub, mass_smul, show mass v = t-d from mass_sub _ _]
    change d - _ = _; linarith
  have hf' : f ≤ w := (sub_le_self _ (scale_pos hc hv)).trans hxw
  have hf'' : 0 ≤ w + f := by
    have hh : c • v ≤ w := (scale_le hv hc').trans (sub_le_self _ hx)
    rw [show f = x - c • v from rfl, ← add_sub_assoc]
    exact sub_nonneg.mpr (hh.trans (le_add_of_nonneg_right hx))
  have hff : E G f f + (E G w w - 3/8 * mass w ^ 2) ≤ 0 := by
    have h₁ := mantel cf hv
    rw [show mass v = t - d from mass_sub _ _] at h₁
    have h₂ : (c + c^2) * (t - d)^2 = d*t := by
      linear_combination (c*(t-d)+t) * hcd
    have h₃ : 3/2*d*t - 3/8*t^2 ≤ c*d*t := by
      apply le_of_mul_le_mul_right _ ht'
      have ht₀ : 0 < t := ht
      linarith only [congrArg (fun u => u*d*t) hcd,
        mul_nonneg ht₀.le (sq_nonneg (8*d-3*t)), pow_nonneg ht₀.le 3]
    change E G w w = d*t at hm
    simp only [f, E_sub_left, E_sub_right, E_smul_left, E_smul_right, hz, E_comm G x v]
    change _ + (E G w w - 3/8*t^2) ≤ _
    linarith only [hm, h₂, h₃, congrArg (fun u => c*u) (he.symm.trans hm),
      mul_le_mul_of_nonneg_left h₁ (add_nonneg hc (sq_nonneg c))]
  intro b a
  let u := (1/2 : ℝ) • (w + f)
  have hu : 0 ≤ u := scale_pos (by norm_num) hf''
  have hu' : u ≤ w := by
    intro i; have hfi := hf' i
    simp only [u, Pi.smul_apply, smul_eq_mul, Pi.add_apply]; linarith
  have hum : mass u = 1/2 * mass w := by simp [u, hf]
  have heq : u - (1/2 : ℝ) • w = (1/2 : ℝ) • f := by funext i; simp [u]
  by_cases hg : 0 ≤ a * E G f b
  · refine ⟨w-u, sub_nonneg.mpr hu', sub_le_self _ hu, by rw [mass_sub, hum]; ring, ?_⟩
    have hq : w-u - (1/2 : ℝ) • w = (-1/2 : ℝ) • f := by funext i; simp [u]; ring
    dsimp only
    rw [hq, E_sum]
    simp only [E_smul_left, E_smul_right]
    linarith only [hg, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hff]
  · refine ⟨u, hu, hu', hum, ?_⟩
    dsimp only
    rw [heq, E_sum]
    simp only [E_smul_left, E_smul_right]
    linarith only [hg, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hff]

private lemma factors {n k : ℝ} (hn : 2 < n) (L R S : ℝ) :
    let p := k/n
    let q := k/(n-1)
    let r := (k-1)/(n-1)
    (p*r*(1-r) + (1-p)*q*(1-q)) * ((S-(n-1)*L)/(n-2)) =
    p*(1-p)*((R-n*L)/(n-1) + (-((R-S)/(n-1)) + (1/(n-1))^2*S)) := by
  have h₁ : 0 < n - 1 := by linarith
  have h₂ : 0 < n - 2 := by linarith
  have h₀ : 0 < n := by linarith
  dsimp only; field_simp; ring

set_option maxHeartbeats 800000 in
lemma save_extract {n k L h : ℝ} (hn : 2 < n) (hk : 0 ≤ k) (hk' : k ≤ n)
    (hx : 0 ≤ x) (_hxw : x ≤ w) (he : E G x x = 0)
    (hm : mass w = n*h) (hx' : mass x = h)
    (s : ∀ j ∈ ({k, k-1} : Set ℝ), Save G (w-x) (j/(n-1))
      ((E G (w-x) (w-x) - (n-1)*L)/(n-2))) :
    Save G w (k/n) ((E G w w - n*L)/(n-1)) := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  let p := k/n
  have hp : 0 ≤ p := div_nonneg hk hn₀.le
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_iff₀ hn₀).mpr (by simpa))
  let v := w-x
  let f := x - (1/(n-1)) • v
  let q := k/(n-1)
  let r := (k-1)/(n-1)
  have hmv : mass v = (n-1)*h := by simp [v, hm, hx']; ring
  have h₁ : E G w w = 2 * E G v x + E G v v := by
    simp only [v, E_sub_left, E_sub_right, he, E_comm G x w]; ring
  have hf : E G f f = -((E G w w - E G v v)/(n-1)) + (1/(n-1))^2 * E G v v := by
    simp only [f, E_sub_left, E_sub_right, E_smul_left, E_smul_right, he, E_comm G x v, h₁]
    ring
  let K := (E G w w - n*L)/(n-1)
  let H := (E G v v - (n-1)*L)/(n-2)
  have hK : (p*r*(1-r) + (1-p)*q*(1-q)) * H = p*(1-p)*(K + E G f f) := by
    rw [hf]; exact factors (k := k) hn _ _ _
  intro b a
  let b₀ := b + (-a*p) • f
  let b₁ := b + (a*(1-p)) • f
  obtain ⟨u, hu, huv, hu', he₀⟩ := s k (by simp) b₀ a
  obtain ⟨z, hz, hzv, hz', he₁⟩ := s (k-1) (by simp) b₁ a
  let F (u : V → ℝ) := E G (b+a • (u-p • w)) (b+a • (u-p • w))
  have he₀' : F u + a^2*q*(1-q)*H ≤ E G b₀ b₀ := by
    have heq : b + a • (u-p • w) = b₀ + a • (u-q • v) := by
      funext i; simp only [b₀, p, q, v, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      field_simp; ring
    unfold F; rw [heq]; exact he₀
  have he₁' : F (x+z) + a^2*r*(1-r)*H ≤ E G b₁ b₁ := by
    have heq : b + a • (x+z-p • w) = b₁ + a • (z-r • v) := by
      funext i; simp only [b₁, p, r, v, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      field_simp; ring
    unfold F; rw [heq]; exact he₁
  have avg : p * F (x+z) + (1-p) * F u + a^2*p*(1-p)*K ≤ E G b b := by
    unfold b₀ at he₀'; unfold b₁ at he₁'
    rw [E_sum] at he₀' he₁'
    simp only [E_smul_left, E_smul_right] at he₀' he₁'
    linarith only [mul_le_mul_of_nonneg_left he₁' hp, mul_le_mul_of_nonneg_left he₀' hp',
      congrArg (fun t => a^2*t) hK]
  change mass z = _ * mass v at hz'
  change mass u = _ * mass v at hu'
  by_cases hc : F (x+z) ≤ F u
  · refine ⟨x+z, add_nonneg hx hz, ?_, ?_, ?_⟩
    · rw [add_comm]; exact le_sub_iff_add_le.mp hzv
    · rw [mass_add, hz', hmv, hx', hm]; field_simp; ring
    · change F (x+z) + a^2*p*(1-p)*K ≤ E G b b
      linarith only [avg, mul_le_mul_of_nonneg_left hc hp']
  · refine ⟨u, hu, huv.trans (sub_le_self _ hx), ?_, ?_⟩
    · rw [hu', hmv, hm]; field_simp
    · change F u + a^2*p*(1-p)*K ≤ E G b b
      linarith only [avg, mul_le_mul_of_nonneg_left (not_le.mp hc).le hp]

private lemma finer {n R h e : ℝ} (hn : 3 ≤ n) (hr : R ≤ n*h^2) (he : 0 ≤ e) :
    (R - n*((3/4+e)*h^2))/(n-1) ≤
      (R - (2*n)*((3/4+2*e)*(h/2)^2))/(2*n-1) := by
  rw [div_le_div_iff₀ (by linarith : 0 < n-1) (by linarith : 0 < 2*n-1)]
  have hn₀ : 0 ≤ n := by linarith
  linarith only [mul_le_mul_of_nonneg_left hr hn₀,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) hn₀) (sq_nonneg h),
    mul_nonneg (mul_nonneg he (sq_nonneg n)) (sq_nonneg h)]

/-- Sample `k` out of `n` units of an arbitrary measure, biased by an
arbitrary linear term. No regularity is required on the residual measures. -/
theorem cells_aux (cf : G.CliqueFree 3) (l n k : ℕ) (e h : ℝ) (he : 0 ≤ e)
    (hl : 1/4 ≤ 2^l * e) (hn : 2 ≤ n) (hk : k ≤ n) (hh : 0 < h)
    (hw : 0 ≤ w) (hm : mass w = n*h) :
    Save G w (k/n) ((E G w w - n*((3/4+e)*h^2))/(n-1)) := by
  induction l using Nat.strong_induction_on generalizing n k w e h with
  | h l ih =>
  induction n using Nat.strong_induction_on generalizing k w with
  | h n jh =>
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hp : 0 ≤ (k:ℝ)/n := by positivity
  have hp' : (k:ℝ)/n ≤ 1 := (div_le_iff₀ hn₀).mpr (by rw [one_mul]; exact_mod_cast hk)
  have ht : 0 < mass w := by rw [hm]; positivity
  by_cases h₀ : k = 0
  · exact save_endpoint G hw (Or.inl (by simp [h₀])) _
  by_cases h₁ : k = n
  · exact save_endpoint G hw (Or.inr (by rw [h₁, div_self hn₀.ne'])) _
  by_cases hn₂ : n = 2
  · subst n; have hk' : k = 1 := by omega
    subst k; norm_num at hm ⊢
    apply (save_two cf hw ht).weaken (by norm_num) (by norm_num)
    rw [hm]; linarith only [mul_nonneg he (sq_nonneg h)]
  have hn₃ : 3 ≤ n := by omega
  have hn₃' : (3:ℝ) ≤ n := by exact_mod_cast hn₃
  by_cases hr : E G w w ≤ n*h^2
  · by_cases hl₀ : l = 0
    · subst l; norm_num at hl
      apply (save_zero G hw hp hp').weaken hp hp'
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      linarith only [hr, mul_nonneg (mul_nonneg hn₀.le (sub_nonneg.mpr hl)) (sq_nonneg h)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl₀
    have hl' : 1/4 ≤ 2^r * (2*e) := by rw [← mul_assoc, ← pow_succ]; exact hl
    have hm' : mass w = (↑(2*n) : ℝ) * (h/2) := by push_cast; rw [hm]; ring
    have a := ih r (Nat.lt_succ_self _) (2*n) (2*k) (2*e) (h/2) (by positivity) hl'
      (by omega) (by omega) (by positivity) hw hm'
    push_cast at a
    rw [mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num)] at a
    exact a.weaken hp hp' (finer hn₃' hr he)
  obtain ⟨u, hu, huw, h₀u, hm'⟩ := indep_mean cf hw ht
  have hmu : h ≤ mass u := by
    apply le_of_mul_le_mul_right _ ht
    rw [hm] at hm' ⊢
    linarith only [hr, hm']
  obtain ⟨x, hx, hxu, hmx⟩ := trim hu hh.le hmu
  have hxw := hxu.trans huw
  refine save_extract (by linarith : (2:ℝ) < n) (by positivity) (by exact_mod_cast hk)
    hx hxw (E_zero_of_le hx hxu h₀u) hm hmx ?_
  have hw' : 0 ≤ w-x := sub_nonneg.mpr hxw
  have hn₁ : 1 ≤ n := by omega
  have hm'' : mass (w-x) = (↑(n-1) : ℝ)*h := by
    rw [mass_sub, hm, hmx, Nat.cast_sub hn₁]; push_cast; ring
  intro i hi
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ n-1 ∧ (j : ℝ) = i := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨k-1, by omega, by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num⟩
  have a := jh (n-1) (by omega) j (by omega) hj hw' hm''
  rw [Nat.cast_sub hn₁, Nat.cast_one, show (n:ℝ) - 1 - 1 = n - 2 by ring] at a
  exact a

theorem cells (cf : G.CliqueFree 3) (n k : ℕ) (h : ℝ) (hn : 2 ≤ n) (hk : k ≤ n)
    (hh : 0 < h) (hw : 0 ≤ w) (hm : mass w = n*h) :
    Save G w (k/n) ((E G w w - n*((377/500)*h^2))/(n-1)) := by
  have a := cells_aux cf 6 n k (1/250) h (by norm_num) (by norm_num) hn hk hh hw hm
  rw [show (3:ℝ)/4+1/250 = 377/500 by norm_num] at a
  exact a

end Erdos128
