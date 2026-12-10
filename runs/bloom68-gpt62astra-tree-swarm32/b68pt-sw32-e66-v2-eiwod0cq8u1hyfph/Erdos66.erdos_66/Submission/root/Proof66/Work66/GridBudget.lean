import Submission.Proof66.Work66.Grid

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Grid
open Filter Asymptotics
variable {cost : ℕ → ℕ} (G : Grid cost)
private theorem vratio {s u r d : ℕ} (hs : s ≤ r + d) (hu : r ≤ u + d) :
    ((Nat.sqrt (2^(s+s/2)) : ℝ) + 1) / (2:ℝ)^u ≤
      (2:ℝ)^(1 + 2*d) * (2:ℝ)^(-(r:ℝ)/4) := by
  let v : ℝ := 3 * (s:ℝ) / 4
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have h₀ : (1:ℝ) ≤ 2 ^ v := Real.one_le_rpow (by norm_num) hv
  have hds : (↑(s + s/2) : ℝ) ≤ v + v := by
    have h : (2 * (s/2 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.mul_div_le s 2
    push_cast
    dsimp [v]
    linarith
  have hroot : (Nat.sqrt (2^(s+s/2)) : ℝ)^2 ≤ ((2:ℝ)^v)^2 := calc
    _ ≤ (2:ℝ) ^ (s+s/2) := by exact_mod_cast Nat.sqrt_le' (2^(s+s/2))
    _ = (2:ℝ) ^ (↑(s+s/2) : ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2:ℝ) ^ (v + v) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hds
    _ = ((2:ℝ) ^ v)^2 := by rw [Real.rpow_add (by norm_num), pow_two]
  have hroot' : (Nat.sqrt (2^(s+s/2)) : ℝ) ≤ (2:ℝ)^v := by nlinarith
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2:ℝ) * (2:ℝ)^v := by linarith
    _ = (2:ℝ)^(1+v) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ (2:ℝ)^((↑(1 + 2*d) : ℝ) + (-(r:ℝ)/4) + (u:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hs' : (s:ℝ) ≤ r + (d:ℝ) := by exact_mod_cast hs
      have hu' : (r:ℝ) ≤ u + (d:ℝ) := by exact_mod_cast hu
      dsimp [v]
      push_cast
      linarith
    _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast]

private theorem grow (C : ℝ) :
    Tendsto (fun i ↦ (G.r i : ℝ) / (2 : ℝ) ^ (C * (G.k i : ℝ))) atTop atTop := by
  have kt : Tendsto (fun i ↦ (G.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp G.k_tendsto
  have et : Tendsto (fun i ↦ (2 : ℝ) ^ G.k i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp G.k_tendsto
  apply tendsto_atTop_mono' atTop _ et
  filter_upwards [G.smallK, kt.eventually_ge_atTop C] with i hi hc
  rw [le_div_iff₀ (by positivity), ← Real.rpow_natCast (2:ℝ) (G.k i), ← Real.rpow_add (by norm_num)]
  have he : (G.k i : ℝ) + C * (G.k i : ℝ) ≤ (((G.k i + 10)^2 : ℕ) : ℝ) := by
    push_cast
    have hk : 0 ≤ (G.k i : ℝ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hk]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he).trans
  rw [Real.rpow_natCast]
  exact_mod_cast hi

private theorem linBound (A C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, A + C * (G.k i : ℝ) ≤ a * (G.r i : ℝ) := by
  have he : Tendsto (fun i ↦ (G.r i : ℝ) / (2 : ℝ) ^ G.k i) atTop atTop :=
    by simpa using G.grow 1
  filter_upwards [he.eventually_ge_atTop ((|A| + |C|) / a)] with i hi
  let p := (2:ℝ) ^ G.k i
  have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
  have hk : (G.k i : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := G.k i))
  have hr : (|A| + |C|) / a * p ≤ (G.r i : ℝ) := (le_div_iff₀ (by positivity)).mp hi
  calc
    A + C * (G.k i : ℝ) ≤ |A| * p + |C| * p := by
      gcongr
      · exact (le_abs_self A).trans (by simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg A))
      · exact le_abs_self C
    _ = a * (((|A| + |C|) / a) * p) := by field_simp
    _ ≤ a * (G.r i : ℝ) := by gcongr

private theorem smallMass {δ : ℕ → ℝ} {A q a : ℝ} (C : ℝ)
    (hA : 0 < A) (hq : 0 ≤ q) (ha : 0 < a)
    (hpos : ∀ᶠ i in atTop, 0 < δ i)
    (hs : ∀ᶠ i in atTop, δ i ≤ A * ((G.k i : ℝ) + 1)^q * (2:ℝ)^(C * (G.k i : ℝ)) *
      (2:ℝ)^(-a * (G.r i : ℝ))) :
    ∀ᶠ i in atTop, Real.log (δ i) ≤ -(a * Real.log 2 / 2) * (G.r i : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := G.linBound (Real.log A) (q + C * Real.log 2)
    (a := a * Real.log 2 / 2) (by positivity)
  filter_upwards [hpos, hs, h] with i hd hm hh
  have hl := Real.log_le_log hd hm
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hl
  repeat rw [Real.log_rpow (by positivity)] at hl
  have hln : Real.log ((G.k i : ℝ) + 1) ≤ G.k i := by
    simpa using Real.log_le_sub_one_of_pos (x := (G.k i : ℝ) + 1) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hln hq]

def nearWindow (j : ℕ) : Finset ℕ :=
  Finset.Icc (j - (2 * G.k j + 20)) (j + 2 * G.k j + 20)

theorem near_card_le (j : ℕ) {P : Finset ℕ} (hP : P ⊆ G.nearWindow j) :
    P.card ≤ 4 * G.k j + 41 := by
  apply (Finset.card_le_card hP).trans
  rw [nearWindow, Nat.card_Icc]
  omega

theorem active_subset_nearWindow (j i : ℕ) (hi₀ : j - (G.k j + 6) ≤ i) (hi₁ : i ≤ j + 6) :
    Finset.Icc (i - G.k i) i ⊆ G.nearWindow j := by
  have hk (d : ℕ) : G.k (j + d) ≤ G.k j + d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ]
      change G.k (j + d + 1) ≤ G.k j + d.succ
      have := G.k_step (j+d)
      omega
  have hki := (G.k_mono hi₁).trans (hk 6)
  intro s hs
  rcases Finset.mem_Icc.mp hs with ⟨hlo, hhi⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem nearSum {α : Type*} (j : ℕ) (P : Finset α) (s u : α → ℕ) (w : α → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ x ∈ P, s x ≤ j + 2 * G.k j + 20)
    (hu : ∀ x ∈ P, j - (2 * G.k j + 20) ≤ u x)
    (hw : ∀ x ∈ P, w x ≤ K * ((Nat.sqrt (2 ^ (G.r (s x) + G.r (s x)/2)) : ℝ) + 1)) :
    ∑ x ∈ P, w x / (2:ℝ) ^ G.r (u x) ≤
      (8*K) * P.card * (2:ℝ)^(-(G.r j:ℝ)/4) := by
  calc
    _ ≤ ∑ x ∈ P, (8*K) * (2:ℝ)^(-(G.r j:ℝ)/4) := by
      apply Finset.sum_le_sum
      intro x hx
      have hs' := G.coverWindow j j (s x) (Nat.sub_le ..) (hs x hx)
      have hu' := G.coverWindow j (u x) j (hu x hx) (by omega)
      have hv := vratio (d := 1) hs' hu'
      have hv' := mul_le_mul_of_nonneg_left hv hK
      apply (div_le_div_of_nonneg_right (hw x hx) (by positivity : (0:ℝ) ≤ 2 ^ G.r (u x))).trans
      rw [mul_div_assoc]
      norm_num at hv' ⊢
      linarith
    _ = _ := by simp; ring

noncomputable def ell (j : ℕ) : ℝ := (8:ℝ) ^ (G.k j + 1)

theorem ell_tendsto : Tendsto G.ell atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 8)).comp
    ((tendsto_add_atTop_nat 1).comp G.k_tendsto)

theorem two_pow_k_div_ell : Tendsto (fun j ↦ (2:ℝ)^(G.k j) / G.ell j) atTop (nhds 0) := by
  have h : Tendsto (fun j ↦ ((1/4:ℝ) ^ G.k j) / 8) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).comp G.k_tendsto).div_const 8
  apply h.congr
  intro i
  dsimp [ell]
  rw [pow_succ, ← div_div]
  congr 1
  rw [← div_pow]
  norm_num

theorem rpow_r_div_exp_k (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i ↦ (G.r i : ℝ)^a / (2:ℝ)^(C*(G.k i : ℝ))) atTop atTop := by
  have h := (tendsto_rpow_atTop ha).comp (G.grow (C / a))
  apply h.congr
  intro i
  simp only [Function.comp_apply]
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  field_simp

private lemma ell_eq' (i : ℕ) : G.ell i = 8 * (2:ℝ)^(3*(G.k i : ℝ)) := by
  dsimp [ell]
  rw [Real.rpow_mul_natCast (by norm_num), pow_succ]
  norm_num
  ring

theorem ell_le_half_pow {t : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (ht : ∀ᶠ (j:ℕ) in atTop, (j:ℝ) ≤ t j) :
    ∀ᶠ j in atTop, G.ell j ≤ 1/2 * (t j)^a := by
  filter_upwards [(G.rpow_r_div_exp_k 3 ha).eventually_ge_atTop 16, ht] with j hj hjt
  have hr : (G.r j:ℝ) ≤ t j := le_trans (by exact_mod_cast G.r_le j) hjt
  have h₁ := (le_div_iff₀ (by positivity)).mp hj
  have h₂ := Real.rpow_le_rpow (by positivity) hr ha.le
  rw [G.ell_eq']
  linarith

theorem exp_neg_ell_cap {δ : ℕ → ℝ} {a : ℝ} (C : ℝ) (ha : 0 < a)
    (hpos : ∀ᶠ j in atTop, 0 < δ j) (hlog : ∀ᶠ j in atTop, Real.log (δ j) ≤ -a * (G.r j:ℝ)) :
    ∀ᶠ j in atTop, δ j ≤ Real.exp (-C * G.ell j) := by
  filter_upwards [hpos, hlog, (G.grow 3).eventually_ge_atTop (8*C/a)] with j hδ hlog hc
  rw [← Real.exp_log hδ]
  apply Real.exp_le_exp.mpr
  apply hlog.trans
  rw [G.ell_eq']
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hc) ha.le
  field_simp at h₁
  linarith

theorem envelope_le_exp_neg_ell {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q) (C E : ℝ) :
    ∀ᶠ j in atTop, A * ((G.k j:ℝ)+1)^q * (2:ℝ)^(C*(G.k j:ℝ)) * (2:ℝ)^(-(G.r j:ℝ)/4) ≤
      Real.exp (-E * G.ell j) := by
  let f (j : ℕ) : ℝ := A * ((G.k j:ℝ)+1)^q * (2:ℝ)^(C*(G.k j:ℝ)) * (2:ℝ)^(-(G.r j:ℝ)/4)
  have hpos : ∀ᶠ j in atTop, 0 < f j := .of_forall (fun j ↦ by dsimp [f]; positivity)
  have he := G.smallMass (δ := f) (A := A) (q := q) (a := 1/4) C hA hq (by norm_num) hpos
    (.of_forall (fun j ↦ by dsimp [f]; apply le_of_eq; ring_nf))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact G.exp_neg_ell_cap E (by positivity) hpos he

theorem two_pow_k_isLittleO_ell : (fun j ↦ (2:ℝ)^G.k j) =o[atTop] G.ell :=
  (Asymptotics.isLittleO_iff_tendsto (fun j h ↦ ((by dsimp [ell]; positivity : 0 < G.ell j).ne' h).elim)).2 G.two_pow_k_div_ell

theorem pow_mul_width_le_ell (j : ℕ) : (2:ℝ)^G.k j * (G.k j + 5 : ℕ) ≤ G.ell j := by
  have h (n : ℕ) : 2 ^ n * (n + 5) ≤ 8 ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      calc
        _ = 2 ^ n * (2 * (n + 1 + 5)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ n * ((n + 5) * 8) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 ^ n * (n + 5)) * 8 := by ring
        _ ≤ (8 ^ (n + 1)) * 8 := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ 8 (n + 1)]
  dsimp [ell]
  exact_mod_cast h (G.k j)

theorem ell_isLittleO_pow {t : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (ht : ∀ᶠ (j : ℕ) in atTop, (j:ℝ) ≤ t j) : G.ell =o[atTop] (fun j ↦ (t j)^a) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(G.rpow_r_div_exp_k 3 ha).eventually_ge_atTop (8/c), ht] with j hj h
  have hr : (G.r j:ℝ) ≤ t j := le_trans (by exact_mod_cast G.r_le j) h
  have hm := Real.rpow_le_rpow (by positivity) hr ha.le
  have hs := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hj) hc.le
  field_simp at hs
  have h₄ := mul_le_mul_of_nonneg_left hm hc.le
  have ht0 : 0 ≤ t j := (by positivity : (0:ℝ) ≤ j).trans h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 _), G.ell_eq',
    abs_of_nonneg (by positivity)]
  linarith

theorem pow_mul_width_isLittleO_pow {t : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (ht : ∀ᶠ (j : ℕ) in atTop, (j:ℝ) ≤ t j) :
    (fun j ↦ (2:ℝ)^G.k j * (G.k j + 5 : ℕ)) =o[atTop] (fun j ↦ (t j)^a) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(G.ell_isLittleO_pow ha ht).bound hc] with j h
  apply le_trans _ h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by dsimp [ell]; positivity)]
  exact G.pow_mul_width_le_ell j

theorem threequarter_le_sqrt_virtual (r : ℕ) :
    ((2:ℝ)^r)^(3/4:ℝ) ≤ 2 * ((Nat.sqrt (2^(r + r/2)) : ℝ) + 1) := by
  let u := 3 * (r:ℝ)/4 - 1
  have hdiv : (r:ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show r ≤ 2*(r/2)+1 by omega)
  have he : u + u ≤ (↑(r + r/2) : ℝ) := by dsimp [u]; push_cast; linarith
  have h₂ : ((2:ℝ)^u)^2 < ((Nat.sqrt (2^(r+r/2)) : ℝ) + 1)^2 := calc
    _ = (2:ℝ)^(u+u) := by rw [Real.rpow_add (by norm_num), pow_two]
    _ ≤ (2:ℝ)^(↑(r + r/2) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = (2:ℝ)^(r + r/2) := Real.rpow_natCast ..
    _ < _ := by exact_mod_cast Nat.lt_succ_sqrt' (2^(r + r/2))
  have hu : (2:ℝ)^u ≤ (Nat.sqrt (2^(r+r/2)) : ℝ) + 1 := by nlinarith
  rw [← Real.rpow_natCast (2:ℝ) r, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = (2:ℝ)^(u+1) := by congr 1; dsimp [u]; ring
    _ = (2:ℝ)*2^u := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := by gcongr

theorem degree_bound_of_threequarter (r : ℕ) {d A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : d ≤ A + C * ((2:ℝ)^r)^(3/4:ℝ)) :
    d ≤ (A + 2*C) * ((Nat.sqrt (2^(r+r/2)) : ℝ) + 1) := by
  have h₁ := mul_le_mul_of_nonneg_left (threequarter_le_sqrt_virtual r) hC
  have h₂ : 0 ≤ A * (Nat.sqrt (2^(r+r/2)) : ℝ) := by positivity
  linarith

theorem standard_bad_sum_max (c E : ℝ) (hc : 0 < c) (H : ℕ → Finset ℕ) (bad : ℕ → ℕ)
    {K : ℝ} (hK : 0 < K) (hH : ∀ᶠ j in atTop, H j ⊆ G.nearWindow j)
    (hw : ∀ᶠ j in atTop, ∀ s ∈ H j, (bad s:ℝ) ≤
      K * ((Nat.sqrt (2 ^ (G.r s + G.r s/2)) : ℝ) + 1)) :
    ∀ᶠ j in atTop,
      (c * (2:ℝ)^G.k j * (∑ s ∈ H j, bad s : ℕ) / (2:ℝ)^G.r j ≤ Real.exp (-E*G.ell j)) ∧
      (c * (G.k j:ℝ) * (2:ℝ)^G.k j * ((H j).sup bad) / (2:ℝ)^G.r j ≤ Real.exp (-E*G.ell j)) := by
  have ht := G.envelope_le_exp_neg_ell (A := 328*K*c) (q := 2) (by positivity) (by norm_num) 1 E
  filter_upwards [ht, hH, hw, G.k_tendsto.eventually_ge_atTop 1] with j hj hHj hwj hk
  have hsum := G.nearSum j (H j) id (fun _ ↦ j) (fun s ↦ (bad s : ℝ)) hK.le
    (fun s hs ↦ (Finset.mem_Icc.mp (hHj hs)).2) (fun _ _ ↦ Nat.sub_le ..) hwj
  rw [← Finset.sum_div, ← Nat.cast_sum] at hsum
  have hcard : ((H j).card : ℝ) ≤ 4 * (G.k j:ℝ) + 41 := by exact_mod_cast G.near_card_le j hHj
  have hk' : (1:ℝ) ≤ G.k j := by exact_mod_cast hk
  have hkb : (G.k j:ℝ) * (H j).card ≤ 41 * ((G.k j:ℝ)+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcard (show 0 ≤ (G.k j:ℝ) by positivity)]
  have hle : c * (G.k j:ℝ) * (2:ℝ)^G.k j * (∑ s ∈ H j, bad s : ℕ) / (2:ℝ)^G.r j ≤
      Real.exp (-E * G.ell j) := by
    apply le_trans _ hj
    norm_num
    rw [mul_div_assoc]
    calc
      _ ≤ c * (G.k j:ℝ) * 2^G.k j * (8*K*(H j).card*(2:ℝ)^(-(G.r j:ℝ)/4)) := by gcongr; simpa using hsum
      _ = 8*K*c * ((G.k j:ℝ)*(H j).card) * 2^G.k j * (2:ℝ)^(-(G.r j:ℝ)/4) := by ring
      _ ≤ 8*K*c * (41*((G.k j:ℝ)+1)^2) * 2^G.k j * (2:ℝ)^(-(G.r j:ℝ)/4) := by gcongr
      _ = _ := by ring
  have hmax : (H j).sup bad ≤ ∑ s ∈ H j, bad s :=
    Finset.sup_le (fun s hs ↦ Finset.single_le_sum (f := bad) (fun i _ ↦ Nat.zero_le _) hs)
  constructor
  · apply le_trans _ hle
    gcongr
    simpa using mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ G.k j by exact_mod_cast hk) hc.le
  · apply le_trans _ hle
    gcongr

end E66.Grid
