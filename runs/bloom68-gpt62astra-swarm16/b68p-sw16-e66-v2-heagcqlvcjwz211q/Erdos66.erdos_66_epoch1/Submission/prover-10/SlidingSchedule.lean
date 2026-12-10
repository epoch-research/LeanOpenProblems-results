import FormalConjecturesUtil

/-!
# A sequence of physical radices with arbitrarily slowly growing complexity

Each block has logarithmic size comparable to `log(prefix)/rank`.  The ranks are allowed to
grow arbitrarily slowly to accommodate ineffective thresholds in arithmetic constructions.
-/

namespace Erdos66.Sliding

open Filter Topology

/-- `B i` is the radix in the physical slot between the prefixes `Q i` and `Q (i+1)`. -/
structure Chain (Good : ℕ → ℕ → Prop) (F : ℕ → ℝ) where
  Q : ℕ → ℕ
  B : ℕ → ℕ
  r : ℕ → ℕ
  posQ : ∀ i, 1 < Q i
  posB : ∀ i, 1 < B i
  posr : ∀ i, 0 < r i
  step : ∀ i, Q (i+1) = Q i * B i
  good : ∀ i, Good (r i) (B i)
  bound : ∀ i, Real.log (Q i) / r i ≤ Real.log (B i) ∧
    Real.log (B i) ≤ 64 * (Real.log (Q i) / r i)
  rank_mono : Monotone r
  rank_step : ∀ i, r (i+1) ≤ r i + 1
  rank_tendsto : Tendsto r atTop atTop
  rx : ∀ i, (r i:ℝ) ≤ Real.log (Q i) / r i
  dom : ∀ i, F (r i) ≤ Real.log (Q i) / r i
  slowly : ∀ {i j}, Real.log (Q i) / r i ≤ Real.log (Q j) → r i ≤ r j + 1

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private def thresh (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => G 1 + 1
  | n+1 => (n+2) * 4096 * thresh G n + G (n+2) + 1

private lemma thresh_pos (G : ℕ → ℕ) (n : ℕ) : 0 < thresh G n := by
  cases n <;> simp [thresh]

private lemma thresh_gap (G : ℕ → ℕ) (n : ℕ) :
    (n+2) * 4096 * thresh G n < thresh G (n+1) := by simp [thresh]

private lemma thresh_ge (G : ℕ → ℕ) (n : ℕ) : G (n+1) < thresh G n := by
  cases n <;> simp [thresh]

private lemma thresh_strictMono (G : ℕ → ℕ) : StrictMono (thresh G) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply lt_of_le_of_lt _ (thresh_gap G i)
  exact Nat.le_mul_of_pos_left _ (by positivity)

private lemma ex_above (G : ℕ → ℕ) (x : ℝ) : ∃ n, x < (thresh G n : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt x
  exact ⟨m, hm.trans_le <| by exact_mod_cast (thresh_strictMono G).id_le m⟩

private def rank (G : ℕ → ℕ) (x : ℝ) : ℕ := Nat.find (ex_above G x)

private lemma above (G : ℕ → ℕ) (x : ℝ) : x < (thresh G (rank G x) : ℝ) :=
  Nat.find_spec (ex_above G x)

private lemma le_of_below {G : ℕ → ℕ} {x : ℝ} {n : ℕ} (hn : n < rank G x) :
    (thresh G n : ℝ) ≤ x := le_of_not_gt (Nat.find_min (ex_above G x) hn)

private lemma rk_mono (G : ℕ → ℕ) : Monotone (rank G) := by
  intro x y h
  exact Nat.find_min' (ex_above G x) (lt_of_le_of_lt h (above G y))

private lemma lt_rk {G : ℕ → ℕ} {x : ℝ} {n : ℕ} (h : (thresh G n : ℝ) ≤ x) : n < rank G x := by
  by_contra! hn
  have ht : (thresh G (rank G x) : ℝ) ≤ thresh G n := by exact_mod_cast (thresh_strictMono G).monotone hn
  linarith [above G x]

private lemma rank_works {G : ℕ → ℕ} {x : ℝ} (hx : (thresh G 0 : ℝ) ≤ x) :
    (G (rank G x) : ℝ) ≤ x := by
  have hp := lt_rk hx
  obtain ⟨k,hk⟩ : ∃ k, rank G x = k+1 := ⟨rank G x - 1, by omega⟩
  rw [hk]
  exact le_trans (by exact_mod_cast (thresh_ge G k).le) (le_of_below (by omega) : (thresh G k : ℝ) ≤ x)

private lemma slowly' {G : ℕ → ℕ} {x y : ℝ} (hx : (thresh G 0 : ℝ) ≤ x)
    (hy : x / rank G x ≤ y) : rank G x ≤ rank G y + 1 := by
  have hp := lt_rk hx
  obtain ⟨k,hk⟩ : ∃ k, rank G x = k+1 := ⟨rank G x - 1, by omega⟩
  cases k with
  | zero => omega
  | succ j =>
    have hprev := (le_of_below (G:=G) (x:=x) (n:=j+1) (by omega))
    have htt : (thresh G j : ℝ) * (j+2) ≤ thresh G (j+1) := by
      have hle := calc
        (j+2)*thresh G j ≤ ((j+2)*4096)*thresh G j := by gcongr; omega
        _ ≤ thresh G (j+1) := (thresh_gap G j).le
      exact_mod_cast (by simpa [mul_comm] using hle : thresh G j * (j+2) ≤ thresh G (j+1))
    have hy' : x / ((j:ℝ)+2) ≤ y := by simpa [hk, add_assoc] using hy
    have hlt := lt_rk (le_trans ((le_div_iff₀ (by positivity : 0 < (j:ℝ)+2)).mpr (htt.trans hprev)) hy')
    omega

/-- Existence of a sliding chain, given good radices in every power window for each
**fixed** rank. The threshold and all finite-rank constants `F` may be arbitrarily large. -/
theorem exists_chain (Good : ℕ → ℕ → Prop) (F : ℕ → ℝ)
    (hg : ∀ k : ℕ, ∀ᶠ X : ℝ in atTop,
      ∃ b : ℕ, 1 < b ∧ Good k b ∧ X ≤ Real.log b ∧ Real.log b ≤ 64*X) :
    Nonempty (Chain Good F) := by
  classical
  choose T hT using fun k ↦ (hg k).exists_forall_of_atTop
  let G (k : ℕ) : ℕ := ⌈(k:ℝ) * max (k:ℝ) (max (F k) (T k))⌉₊ + 2
  let k (a : ℕ) := rank G (Real.log a)
  let P (a : ℕ) : Prop := (thresh G 0 : ℝ) ≤ Real.log a
  have hkpos {a : ℕ} (ha : P a) : 0 < k a := lt_rk ha
  have hx {a : ℕ} (ha : P a) : max (k a : ℝ) (max (F (k a)) (T (k a))) ≤ Real.log a / (k a) := by
    apply (le_div_iff₀ (show 0 < (k a : ℝ) by exact_mod_cast hkpos ha)).mpr
    apply le_trans _ (rank_works ha)
    have h := Nat.le_ceil ((k a:ℝ)*max (k a : ℝ) (max (F (k a)) (T (k a))))
    dsimp [G]
    push_cast
    linarith
  let step (a : ℕ) (ha : P a) := hT (k a) (Real.log a / k a) ((le_max_right ..).trans ((le_max_right ..).trans (hx ha)))
  let f (a : ℕ) := if h : P a then (step a h).choose else 2
  have spec {a : ℕ} (h : P a) : 1 < f a ∧ Good (k a) (f a) ∧
      Real.log a / k a ≤ Real.log (f a) ∧ Real.log (f a) ≤ 64*(Real.log a / k a) := by
    simpa [f, dif_pos h] using (step a h).choose_spec
  obtain ⟨a₀,ha₀⟩ := exists_nat_gt (Real.exp (thresh G 0))
  have h0p : 0 < (a₀:ℝ) := (Real.exp_pos _).trans ha₀
  have ha0 : P a₀ := ((Real.lt_log_iff_exp_lt h0p).mpr ha₀).le
  let Q : ℕ → ℕ := Nat.rec a₀ (fun _ a ↦ a * f a)
  have qs (i : ℕ) : Q (i+1) = Q i * f (Q i) := rfl
  have hh (i : ℕ) : P (Q i) ∧ 1 < Q i := by
    induction i with
    | zero =>
      refine ⟨ha0,?_⟩
      have hlog : 0 < Real.log a₀ := lt_of_lt_of_le (by exact_mod_cast thresh_pos G 0) ha0
      change 1 < a₀
      exact Nat.one_lt_cast.mp (by simpa using (Real.lt_log_iff_exp_lt h0p).mp hlog : (1:ℝ) < a₀)
    | succ i ih =>
      have H := spec ih.1
      have hv : Q i < Q i * f (Q i) := lt_mul_of_one_lt_right (by omega : 0 < Q i) H.1
      have hv' : Q i < Q (i+1) := (qs i).symm ▸ hv
      refine ⟨?_, ih.2.trans hv'⟩
      apply ih.1.trans
      apply Real.log_le_log
      · exact Nat.cast_pos.mpr (by omega : 0 < Q i)
      · exact Nat.cast_le.mpr hv'.le
  let r (i : ℕ) := k (Q i)
  have mono : StrictMono Q := strictMono_nat_of_lt_succ fun i ↦ by
    rw [qs]; exact lt_mul_of_one_lt_right (by have := (hh i).2; omega : 0 < Q i) (spec (hh i).1).1
  have hm (i j : ℕ) (h : i ≤ j) : Real.log (Nat.cast (R := ℝ) (Q i)) ≤ Real.log (Nat.cast (R := ℝ) (Q j)) := by
    apply Real.log_le_log
    · exact Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (hh i).2)
    · exact Nat.cast_le.mpr (mono.monotone h)
  have HR (i : ℕ) : Real.log (Nat.cast (R:=ℝ) (Q (i+1))) ≤ 65 * Real.log (Nat.cast (R:=ℝ) (Q i)) := by
    rw [qs, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by have := (hh i).2; omega : Q i ≠ 0))
      (by exact_mod_cast (by have := (spec (hh i).1).1; omega : f (Q i) ≠ 0))]
    have hk : (1:ℝ) ≤ k (Q i) := by exact_mod_cast hkpos (hh i).1
    linarith [div_le_self (Real.log_natCast_nonneg (Q i)) hk, (spec (hh i).1).2.2.2]
  refine ⟨⟨Q, fun i ↦ f (Q i), r, fun i ↦ (hh i).2,
      fun i ↦ (spec (hh i).1).1, fun i ↦ hkpos (hh i).1,
      qs, fun i ↦ (spec (hh i).1).2.1, fun i ↦ (spec (hh i).1).2.2,
      fun i j h ↦ rk_mono G (hm i j h), ?_, ?_,
      fun i ↦ (le_max_left ..).trans (hx (hh i).1),
      fun i ↦ (le_max_left ..).trans ((le_max_right ..).trans (hx (hh i).1)), fun {i j} h ↦ slowly' (hh i).1 h ⟩⟩
  · intro i
    apply Nat.find_min' (ex_above G (Real.log (Nat.cast (R:=ℝ) (Q (i+1)))))
    have hprev := above G (Real.log (Nat.cast (R:=ℝ) (Q i)))
    have hgap : (65:ℝ)*thresh G (r i) ≤ thresh G (r i+1) := by
      exact_mod_cast ((thresh_gap G (r i)).le.trans' (Nat.mul_le_mul_right _ (by omega : 65 ≤ (r i+2)*4096)))
    calc Real.log (Nat.cast (R:=ℝ) (Q (i+1))) ≤ _ := HR i
         _ < 65*thresh G (r i) := by gcongr
         _ ≤ _ := hgap
  · apply tendsto_atTop.mpr
    intro n
    have hQ : Tendsto (fun i : ℕ ↦ Nat.cast (R:=ℝ) (Q i)) atTop atTop := tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
    have hlog := Real.tendsto_log_atTop.comp hQ
    filter_upwards [hlog.eventually_ge_atTop (thresh G n : ℝ)] with i hi
    exact (lt_rk hi).le

namespace Chain
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

def L (i : ℕ) : ℝ := Real.log (s.Q i)
def X (i : ℕ) : ℝ := s.L i / s.r i

theorem rpos (i : ℕ) : 0 < (s.r i : ℝ) := Nat.cast_pos.mpr (s.posr i)

theorem Lpos (i : ℕ) : 0 < s.L i := Real.log_pos (Nat.one_lt_cast.mpr (s.posQ i))

theorem Xpos (i : ℕ) : 0 < s.X i := div_pos (s.Lpos i) (s.rpos i)

theorem Lstep (i : ℕ) : s.L (i+1) = s.L i + Real.log (s.B i) := by
  dsimp [L]; rw [s.step i, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast (by first | have := s.posQ i; omega | have := s.posB i; omega)

theorem X_tendsto : Tendsto s.X atTop atTop :=
  tendsto_atTop_mono (fun i ↦ s.rx i) (tendsto_natCast_atTop_atTop.comp s.rank_tendsto)

theorem Lmono : StrictMono s.L := strictMono_nat_of_lt_succ fun i ↦ by
  rw [s.Lstep]; exact lt_add_of_pos_right _ (Real.log_pos (Nat.one_lt_cast.mpr (s.posB i)))

theorem Xmono : Monotone s.X := by
  apply monotone_nat_of_le_succ
  intro i
  apply (le_div_iff₀ (s.rpos (i+1))).mpr
  have h1 : (s.r (i+1):ℝ) ≤ s.r i+1 := by exact_mod_cast s.rank_step i
  have h2 : s.X i * s.r i = s.L i := div_mul_cancel₀ _ (s.rpos i).ne'
  calc s.X i * s.r (i+1) ≤ s.X i * (s.r i + 1) := mul_le_mul_of_nonneg_left h1 (s.Xpos i).le
       _ = s.L i + s.X i := by rw [mul_add, h2,mul_one]
       _ ≤ s.L (i+1) := by rw [s.Lstep]; exact add_le_add_right (s.bound i).1 _

theorem span_lower {a b : ℕ} (hab : a ≤ b) : (b-a : ℕ) * s.X a ≤ s.L b - s.L a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      have h := (s.Xmono hab).trans (s.bound b).1
      rw [show b+1-a = b-a+1 by omega, Nat.cast_add_one, s.Lstep]
      linarith

theorem span_upper {a b : ℕ} (hab : a ≤ b) : s.L b - s.L a ≤ (b-a : ℕ) * (64 * s.X b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      have h : Real.log (s.B b) ≤ 64 * s.X b := (s.bound b).2
      have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.Xmono (Nat.le_succ b)) (by norm_num : (0:ℝ) ≤ 64))
        (Nat.cast_nonneg (b - a) (α := ℝ))
      have hu' := s.Xmono (Nat.le_succ b)
      rw [show b+1-a = b-a+1 by omega, Nat.cast_add_one, s.Lstep]
      change s.L b + Real.log (s.B b) - s.L a ≤ (↑(b-a) + 1) * (64 * s.X (b+1))
      linarith only [h, ih, hu, hu']

def lo (i : ℕ) : ℕ :=
  Nat.findGreatest (fun j ↦ s.L j ≤ 256 * s.X i) i

def hi (_s : Chain Good F) (i : ℕ) : ℕ := i - 2048

theorem lo_le (i : ℕ) : s.lo i ≤ i := Nat.findGreatest_le _

theorem lo_mono : Monotone s.lo := by
  intro i j hij
  apply Nat.findGreatest_mono (fun k (hk : s.L k ≤ 256*s.X i) ↦ hk.trans ?_) hij
  exact mul_le_mul_of_nonneg_left (s.Xmono hij) (by norm_num)

/-- The free prefix has logarithmic size within constant factors of `X`, and the active
number of slots is at most quadratic in the rank. -/
theorem prefix_bounds : ∀ᶠ i : ℕ in atTop,
    192 * s.X i ≤ s.L (s.lo i) ∧ s.L (s.lo i) ≤ 256 * s.X i ∧
    s.r i ≤ s.r (s.lo i) + 1 ∧ i - s.lo i ≤ (s.r i)^2 := by
  filter_upwards [s.X_tendsto.eventually_ge_atTop (s.L 0), s.rank_tendsto.eventually_ge_atTop 257] with i hX hr
  have hxg := s.Xpos i
  have hl0 : s.L 0 ≤ 256 * s.X i := by linarith
  have hlo : s.L (s.lo i) ≤ 256 * s.X i := Nat.findGreatest_spec (P:=fun j ↦ s.L j ≤ 256*s.X i) (Nat.zero_le i) hl0
  have hL : s.X i * s.r i = s.L i := div_mul_cancel₀ _ (s.rpos i).ne'
  have hir : (256:ℝ) < s.r i := by exact_mod_cast (by omega : 256 < s.r i)
  have hli : s.lo i < i := lt_of_le_of_ne (s.lo_le i) fun hh ↦ by
    rw [hh, ← hL] at hlo; nlinarith
  have hmax := Nat.findGreatest_is_greatest (P:=fun k ↦ s.L k ≤ 256*s.X i)
    (show s.lo i < s.lo i + 1 by omega) (show s.lo i+1 ≤ i by omega)
  have hinc := (s.bound (s.lo i)).2.trans <| mul_le_mul_of_nonneg_left (s.Xmono (s.lo_le i)) (by norm_num : (0:ℝ) ≤ 64)
  rw [s.Lstep] at hmax
  have hmin : 192 * s.X i ≤ s.L (s.lo i) := by linarith
  have hmin' : s.X i ≤ s.L (s.lo i) := by linarith
  refine ⟨hmin,hlo,s.slowly hmin',?_⟩
  have hrlo : (s.r (s.lo i):ℝ) ≤ s.r i := Nat.cast_le.mpr (s.rank_mono (s.lo_le i))
  have hxa : s.X i / s.r i ≤ s.X (s.lo i) := by
    change s.X i / s.r i ≤ s.L (s.lo i) / s.r (s.lo i)
    gcongr <;> first | exact hmin' | exact hrlo | exact (s.Xpos i).le | exact (s.Lpos _).le | exact s.rpos _
  have hbound := calc
    ((i - s.lo i : ℕ):ℝ) * (s.X i / s.r i) ≤ ((i - s.lo i : ℕ):ℝ) * s.X (s.lo i) := by gcongr
    _ ≤ s.L i - s.L (s.lo i) := s.span_lower (s.lo_le i)
    _ ≤ s.X i * s.r i := by rw [hL]; linarith [s.Lpos (s.lo i)]
  rw [← mul_div_assoc, div_le_iff₀ (s.rpos i)] at hbound
  have : ((i - s.lo i : ℕ):ℝ) * s.X i ≤ (s.r i:ℝ)^2 * s.X i := by linarith only [hbound]
  exact_mod_cast le_of_mul_le_mul_right this hxg

/-- The free top suffix includes many times the largest single slot. -/
theorem suffix_bounds : ∀ᶠ i : ℕ in atTop,
    (1024 : ℝ) * s.X i ≤ s.L i - s.L (s.hi i) ∧
    s.L i - s.L (s.hi i) ≤ (2048 * 64) * s.X i ∧ s.lo i ≤ s.hi i := by
  filter_upwards [eventually_ge_atTop 2048, s.rank_tendsto.eventually_ge_atTop 262145, s.prefix_bounds] with i hii hir hp
  have hpos := s.Xpos i
  have hxrr : s.X i * s.r i = s.L i := div_mul_cancel₀ _ (s.rpos i).ne'
  have hs0 : s.hi i ≤ i := Nat.sub_le ..
  have he : i - s.hi i = 2048 := by unfold hi; omega
  have h := s.span_upper hs0
  rw [he] at h
  have hthr : (262145:ℝ) ≤ s.r i := by exact_mod_cast hir
  have hm : s.L i ≤ 2*s.L (s.hi i) := by norm_num at h; linarith only [h,hxrr,mul_nonneg hpos.le (sub_nonneg.mpr hthr),hpos]
  have hx : s.X i ≤ 2*s.X (s.hi i) := by
    have hh : s.L i / s.r i ≤ (2*s.L (s.hi i)) / s.r (s.hi i) := by
      exact div_le_div₀ (mul_nonneg (by norm_num) (s.Lpos _).le) hm (s.rpos _) (Nat.cast_le.mpr (s.rank_mono hs0))
    simpa [X, mul_div_assoc] using hh
  have h' := s.span_lower hs0
  rw [he] at h'
  norm_num at h h'
  refine ⟨by linarith only [h',hx], by linarith only [h],?_⟩
  apply s.Lmono.le_iff_le.mp
  have hpre := hp.2.1
  linarith only [hp.2.1, hm, hxrr, mul_nonneg hpos.le (sub_nonneg.mpr hthr), hpos]

/-- Only logarithmically many epochs need be considered for a given target, besides a
slowly growing factor of `rank`. -/
theorem index_bound (i : ℕ) : (i:ℝ) ≤
    (s.r i + 1 : ℝ) * (Real.log (s.L i) - Real.log (s.L 0)) := by
  have step (j : ℕ) (hj : j ≤ i) : 1 / ((s.r i:ℝ)+1) ≤ Real.log (s.L (j+1)) - Real.log (s.L j) := by
    rw [← Real.log_div (s.Lpos _).ne' (s.Lpos _).ne']
    let x := ((s.r i:ℝ) + 1) / s.r i
    have hri := s.rpos i
    have hxi : 0 < x := div_pos (by positivity) hri
    have hx : 1 / ((s.r i:ℝ)+1) = 1 - x⁻¹ := by dsimp [x]; field_simp; ring
    rw [hx]
    refine (Real.one_sub_inv_le_log_of_pos hxi).trans (Real.log_le_log hxi ?_)
    apply (le_div_iff₀ (s.Lpos _)).mpr
    rw [s.Lstep]
    have hL : s.L j / s.r i ≤ s.X j := div_le_div_of_nonneg_left (s.Lpos j).le (s.rpos _) (Nat.cast_le.mpr (s.rank_mono hj))
    have heq : x * s.L j = s.L j + s.L j / s.r i := by dsimp [x]; field_simp
    rw [heq]
    exact add_le_add_right (hL.trans (s.bound j).1) _
  have hh (j : ℕ) (hj : j ≤ i) : j * (1 / ((s.r i:ℝ)+1)) ≤ Real.log (s.L j) - Real.log (s.L 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hji : j ≤ i := by omega
      simpa only [Nat.cast_add_one, add_mul, one_mul, sub_add_sub_cancel'] using add_le_add (ih hji) (step j hji)
  have hx := hh i le_rfl
  rw [mul_one_div, div_le_iff₀ (by positivity : 0 < (s.r i:ℝ)+1)] at hx
  simpa [mul_comm] using hx

/-- The product of all radices up to `i` divides later prefix periods. -/
theorem prefix_dvd {i j : ℕ} (h : i ≤ j) : s.Q i ∣ s.Q j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hj ih => rw [s.step]; exact dvd_mul_of_dvd_left ih _

/-- A target number is assigned the last prefix which fits into it. -/
def epoch (n : ℕ) : ℕ := Nat.findGreatest (fun i ↦ s.Q i ≤ n) n

theorem Qmono : StrictMono s.Q := strictMono_nat_of_lt_succ fun i ↦ by
  rw [s.step]; exact lt_mul_of_one_lt_right (lt_trans Nat.zero_lt_one (s.posQ _)) (s.posB i)

theorem prefix_lt_index (j : ℕ) : j < s.Q j := by
  induction j with
  | zero => exact lt_trans Nat.zero_lt_one (s.posQ _)
  | succ i ih => exact (Nat.succ_le_of_lt ih).trans_lt (s.Qmono (Nat.lt_succ_self i))

theorem epoch_bounds {n : ℕ} (hn : s.Q 0 ≤ n) : s.Q (s.epoch n) ≤ n ∧ n < s.Q (s.epoch n + 1) := by
  have heq : s.Q (s.epoch n) ≤ n := Nat.findGreatest_spec (P:=fun i ↦ s.Q i ≤ n) (Nat.zero_le n) hn
  refine ⟨heq,lt_of_not_ge ?_⟩
  intro he
  have hh := (s.prefix_lt_index (s.epoch n + 1)).trans_le he
  exact Nat.findGreatest_is_greatest (P:=fun i ↦ s.Q i ≤ n) (show s.epoch n < s.epoch n+1 by omega) hh.le he

theorem epoch_tendsto : Tendsto s.epoch atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (s.Q k)] with n hn
  apply Nat.le_findGreatest ((s.prefix_lt_index k).le.trans hn) hn

end Chain

end

end Erdos66.Sliding
