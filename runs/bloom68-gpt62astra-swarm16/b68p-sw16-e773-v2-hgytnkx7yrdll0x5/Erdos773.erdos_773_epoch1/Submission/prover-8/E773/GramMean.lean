import Submission.E773.GramMeanGrid
/-!
# Major-arc row mean of a lifted ordered pair

First snap `y` to `m*z`. On these samples the two roots are `a=m*x+z`,
`c=m*x-z`. At fixed `a`, write `c=2*k-a`: this parametrizes *all* same-parity
roots, and the image of the samples is exactly `m ∣ k`. A second snap in `k`
uses the identities `4*α₂ = 2*sig - tau` and `2*β₂ = linP - linH`.
Both snaps are finite, including the cutoffs at zero. -/
noncomputable section
namespace E773.Gram.Mean
open Finset Complex MeanGrid

def errA (b : Pair) (r : Rat3) : ℝ := sig b - r.A/(r.q:ℝ)
def errP (b : Pair) (r : Rat3) : ℝ := linP b - r.B/(r.q:ℝ)
def errH (b : Pair) (r : Rat3) : ℝ := linH b - r.C/(r.q:ℝ)

def slowPhase (b : Pair) (r : Rat3) (θ u v : ℝ) : ℝ :=
  errA b r*v^2 + (errH b r+θ*u)*v + (errA b r*u^2+errP b r*u)

def slow (Y m : ℕ) (b : Pair) (r : Rat3) (θ : ℝ) (x y : ℤ) : ℂ :=
  let u : ℝ := m*(x:ℝ)
  let v : ℝ := (y:ℝ)/m
  mask Y u v * e (slowPhase b r θ u v)

def fast (m q : ℕ) (r : Rat3) (t x y : ℤ) : ℂ := rowRat m r x y * ratWave q (t*x*y)

theorem lift_factor (Y m q : ℕ) (hm : 0 < m) (b : Pair) (r : Rat3) (t x y : ℤ) :
    liftAt Y m b r x y = slow Y m b r (tau b - t/(q:ℝ)) x y * fast m q r t x y := by
  let u : ℝ := m*(x:ℝ)
  let v : ℝ := (y:ℝ)/m
  have huv : u*v = (x:ℝ)*y := by
    dsimp [u,v]; have hm' : (m:ℝ) ≠ 0 := by positivity
    field_simp
  have h : e (residual b r u v) * e (tau b*(x:ℝ)*(y:ℝ)) =
      e (slowPhase b r (tau b-t/(q:ℝ)) u v) * ratWave q (t*x*y) := by
    rw [← e_add, ratWave, ← e_add]; congr 1
    push_cast; unfold slowPhase errA errP errH MeanGrid.residual
    linear_combination -(tau b-t/(q:ℝ))*huv
  rw [liftAt_eq]
  change mask Y u v * e _ * rowRat m r x y * e _ = mask Y u v * e _ * (rowRat m r x y * _)
  linear_combination mask Y u v * rowRat m r x y * h

theorem fast_norm (m q : ℕ) (r : Rat3) (t x y : ℤ) : ‖fast m q r t x y‖ = 1 := by
  simp [fast,rowRat,ratWave,e_norm]

theorem fast_congr {m q : ℕ} (hq : 0 < q) (r : Rat3) (t x : ℤ) {y z : ℤ}
    (h : y ≡ z [ZMOD ((r.q*q:ℕ):ℤ)]) : fast m q r t x y = fast m q r t x z := by
  have hr := h.of_dvd (show (r.q:ℤ) ∣ ((r.q*q:ℕ):ℤ) by push_cast; apply dvd_mul_right)
  have hq' := h.of_dvd (show (q:ℤ) ∣ ((r.q*q:ℕ):ℤ) by push_cast; apply dvd_mul_left)
  unfold fast rowRat
  rw [ratPoly_congr r _ (hr.mul_left _), ratWave_congr hq (hq'.mul_left (t*x))]

theorem slow_norm (Y m : ℕ) (b : Pair) (r : Rat3) (θ : ℝ) (x y : ℤ) :
    ‖slow Y m b r θ x y‖ ≤ 1 := by
  simpa only [slow,norm_mul,e_norm,mul_one] using mask_norm Y (m*(x:ℝ)) ((y:ℝ)/m)

/-- Only the residual coefficients (and two cutoffs with a hole at zero) cost variation. -/
theorem slow_tv {Y H H' m : ℕ} {b : Pair} {r : Rat3} {θ : ℝ}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hθ : |θ| * (rootN Y:ℝ)^2 ≤ H')
    {x : ℤ} (hx : x ∈ paramBox Y) (z : ℕ → ℤ) (L : ℕ) (hz : Monotone z)
    (hbox : ∀ i ≤ L, z i ∈ bigBox Y) :
    tv (fun i => slow Y m b r θ x (z i)) L ≤ 8 + 160*(H:ℝ) + 64*(H':ℝ) := by
  let N : ℝ := rootN Y
  let u : ℝ := m*(x:ℝ)
  let v : ℕ → ℝ := fun i => (z i:ℝ)/m
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hm' : (0:ℝ) < m := by exact_mod_cast (palette_spec hm).1.pos
  have hmY : (m:ℝ) ≤ Y := by exact_mod_cast (palette_spec hm).2.1
  have hYm : (Y:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (palette_spec hm).2.2
  have hx' := abs_intBox hx
  rw [Nat.cast_mul, Nat.cast_ofNat] at hx'
  have hu : |u| ≤ 2*N := by
    dsimp only [u]; rw [abs_mul, abs_of_pos hm']
    calc
      _ ≤ (Y:ℝ)*(2*(longU Y:ℝ)) := mul_le_mul hmY hx' (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by
        have hn : (longU Y:ℝ)*Y = N := by dsimp only [N]; exact_mod_cast (rfl : longU Y*Y = rootN Y)
        linarith only [show (Y:ℝ)*(2*(longU Y:ℝ)) = 2*((longU Y:ℝ)*Y) by ring, hn]
  have hv : Monotone v := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast hz h) hm'.le
  have hv' (i : ℕ) (hi : i ≤ L) : |v i| ≤ 2*N := by
    have h := abs_intBox (hbox i hi); rw [Nat.cast_mul] at h
    rw [show v i = (z i:ℝ)/m from rfl, abs_div, abs_of_pos hm', div_le_iff₀ hm']
    change |(z i:ℝ)| ≤ 2*N*m
    change |(z i:ℝ)| ≤ N*Y at h
    nlinarith [mul_le_mul_of_nonneg_left hYm hN]
  have hA : |errA b r| * N^2 ≤ H := hb.2.1
  have hH : |errH b r| * N ≤ H := hb.2.2.2
  have hB : |errH b r+θ*u| * (2*N) ≤ 2*(H:ℝ)+4*(H':ℝ) := by
    calc
      _ ≤ (|errH b r| + |θ*u|) * (2*N) := mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity)
      _ ≤ (|errH b r| + |θ| * (2*N)) * (2*N) := by rw [abs_mul]; gcongr
      _ ≤ _ := by change |θ| * N^2 ≤ H' at hθ; nlinarith only [hθ,hH]
  change tv (fun i => mask Y u (v i) * e (slowPhase b r θ u (v i))) L ≤ _
  apply (tv_mul _ _ L (fun _ => mask_norm ..) (fun _ => (e_norm _).le)).trans
  apply (add_le_add (mask_tv Y u v L hv) (quadratic_tv (errA b r) (errH b r+θ*u)
    (errA b r*u^2+errP b r*u) (2*N) v L hv hv')).trans
  nlinarith only [hA,hB]

/-- Snap the long coordinate to `m ℤ` at a fixed short coordinate. -/
theorem first_snap {Y H H' m q : ℕ} {b : Pair} {r : Rat3} {t x : ℤ}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hq : 0 < q) (hcop : (r.q*q).Coprime m)
    (hτ : |tau b - t/(q:ℝ)| * (rootN Y:ℝ)^2 ≤ H') (hx : x ∈ paramBox Y) :
    ‖(m:ℂ) * (∑ y ∈ bigBox Y, if (m:ℤ) ∣ y then liftAt Y m b r x y else 0) -
        ∑ y ∈ bigBox Y, liftAt Y m b r x y‖ ≤
      ((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1)*(9+160*(H:ℝ)+64*(H':ℝ)) := by
  let K := rootN Y*Y
  let θ : ℝ := tau b - t/(q:ℝ)
  have hmp := (palette_spec hm).1.pos
  have hs := box_unthin K (r.q*q) m (Nat.mul_pos r.q_pos hq) hmp hcop 0
    (fast m q r t x) (slow Y m b r θ x) (fun _ => (fast_norm ..).le) (fun _ _ h => fast_congr hq r t x h)
  apply le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (slow_norm Y m b r θ x (K:ℤ))
    (slow_tv hm hb hτ hx (boxPoint K) (2*K) (boxPoint_mono K) (fun _ hi => boxPoint_mem K hi))) (by positivity : 0 ≤ ((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1))) |>.trans ?_
  · simpa only [Int.modEq_zero_iff_dvd, θ, ← lift_factor Y m q hmp b r t, bigBox] using hs
  · ring_nf; rfl


def actual (Y m : ℕ) (b : Pair) (x z : ℤ) : ℂ :=
  val Y b.1 ((m:ℤ)*x+z)*val Y b.2 ((m:ℤ)*x-z)

def centered (Y : ℕ) (b : Pair) (a k : ℤ) : ℂ := val Y b.1 a * val Y b.2 (2*k-a)

private theorem root_mem_of_ne {Y : ℕ} {a : Atom} {z : ℤ} (h : val Y a z ≠ 0) : z ∈ rootBox Y := by
  have hc := left_ne_zero_of_mul h
  simp only [cut, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hc
  have h0 : z ≠ 0 := by exact_mod_cast hc.1
  have hN : |z| ≤ (rootN Y:ℤ) := by exact_mod_cast hc.2
  exact mem_erase.mpr ⟨h0,mem_Icc.mpr (abs_le.mp hN)⟩

private theorem support_parts {Y m : ℕ} {b : Pair} {x z : ℤ} (h : actual Y m b x z ≠ 0) :
    (m:ℤ)*x+z ∈ rootBox Y ∧ z ∈ intBox (rootN Y) ∧ (m:ℤ)*x ∈ intBox (rootN Y) := by
  have ha := root_mem_of_ne (left_ne_zero_of_mul h)
  have hc := root_mem_of_ne (right_ne_zero_of_mul h)
  have ha' := mem_Icc.mp (mem_erase.mp ha).2
  have hc' := mem_Icc.mp (mem_erase.mp hc).2
  exact ⟨ha, mem_Icc.mpr ⟨by linarith, by linarith⟩, mem_Icc.mpr ⟨by linarith, by linarith⟩⟩

private theorem param_of_center {Y m : ℕ} {x : ℤ} (hm : m ∈ palette Y)
    (h : (m:ℤ)*x ∈ intBox (rootN Y)) : x ∈ paramBox Y := by
  obtain ⟨hp, -, hYm⟩ := palette_spec hm
  have hp' : (0:ℤ) < m := by exact_mod_cast hp.pos
  have h' : |(m:ℤ)*x| ≤ (rootN Y:ℤ) := abs_le.mpr (mem_Icc.mp h)
  rw [abs_mul, abs_of_pos hp'] at h'
  have hN : (rootN Y:ℤ) = (longU Y:ℤ)*Y := by exact_mod_cast (rfl : rootN Y = longU Y*Y)
  have hY : (Y:ℤ) ≤ 2*(m:ℤ) := by exact_mod_cast hYm
  have h'' : (rootN Y:ℤ) ≤ m*((2:ℤ)*longU Y) := by
    rw [hN]; nlinarith [mul_le_mul_of_nonneg_left hY (Int.natCast_nonneg (longU Y))]
  simpa [paramBox,intBox] using abs_le.mp ((le_of_mul_le_mul_left (h'.trans h'') hp') : |x| ≤ _)

/-- On `m ℤ` the real and modular divisions agree in the rational phase. Neither
rectangle clips a nonzero term. -/
theorem sample_row {Y m : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hc : m.Coprime r.q) (x : ℤ) :
    (∑ z ∈ intBox (rootN Y), actual Y m b x z) =
      ∑ y ∈ bigBox Y, if (m:ℤ) ∣ y then liftAt Y m b r x y else 0 := by
  obtain ⟨hp, hmY, -⟩ := palette_spec hm
  have hmp : (0:ℤ) < m := by exact_mod_cast hp.pos
  apply sum_bij_ne_zero (fun z _ _ => (m:ℤ)*z)
  · intro z hz _
    have hb : |z| ≤ (rootN Y:ℤ) := abs_le.mpr (mem_Icc.mp hz)
    have h' : |(m:ℤ)*z| ≤ (rootN Y:ℤ)*Y := by
      rw [abs_mul, abs_of_pos hmp, mul_comm (rootN Y:ℤ)]
      exact mul_le_mul (by exact_mod_cast hmY) hb (abs_nonneg _) (Int.natCast_nonneg _)
    simpa [bigBox,intBox] using abs_le.mp h'
  · intro _ _ _ _ _ _ h; exact mul_left_cancel₀ hmp.ne' h
  · intro y _ hy
    split_ifs at hy with h
    · obtain ⟨z,rfl⟩ := h
      rw [liftAt_mul _ _ _ _ _ _ hp.pos hc] at hy
      exact ⟨z, (support_parts hy).2.1, hy, rfl⟩
    · contradiction
  · intro z _ _
    rw [if_pos (dvd_mul_right _ _), liftAt_mul _ _ _ _ _ _ hp.pos hc]; rfl

/-- `a=m*x+z`, `k=m*x` gives the second root `2*k-a=m*x-z`. The
midpoint divisibility is the only restriction beyond common parity. -/
theorem center_image {Y m : ℕ} {b : Pair} (hm : m ∈ palette Y) :
    (∑ x ∈ paramBox Y, ∑ z ∈ intBox (rootN Y), actual Y m b x z) =
    ∑ a ∈ rootBox Y, ∑ k ∈ intBox (rootN Y), if (m:ℤ) ∣ k then centered Y b a k else 0 := by
  let f : ℤ × ℤ → ℂ := fun p => actual Y m b p.1 p.2
  let g : ℤ × ℤ → ℂ := fun p => if (m:ℤ) ∣ p.2 then centered Y b p.1 p.2 else 0
  rw [← sum_product (paramBox Y) (intBox (rootN Y)) f, ← sum_product (rootBox Y) (intBox (rootN Y)) g]
  have hmp : (m:ℤ) ≠ 0 := by exact_mod_cast (palette_spec hm).1.ne_zero
  apply sum_bij_ne_zero (fun p _ _ => ((m:ℤ)*p.1+p.2, (m:ℤ)*p.1))
  · rintro ⟨x,z⟩ _ h
    exact mem_product.mpr ⟨(support_parts h).1, (support_parts h).2.2⟩
  · rintro ⟨x,z⟩ _ _ ⟨x',z'⟩ _ _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    exact Prod.ext (mul_left_cancel₀ hmp h₂) (by linarith)
  · rintro ⟨a,k⟩ hk hg
    change (if (m:ℤ) ∣ k then centered Y b a k else 0) ≠ 0 at hg
    obtain ⟨-,hbox⟩ := mem_product.mp hk
    split_ifs at hg with h
    · obtain ⟨x,rfl⟩ := h
      let z : ℤ := a-(m:ℤ)*x
      have ha : (m:ℤ)*x+z=a := by dsimp [z]; ring
      have hc : (m:ℤ)*x-z=2*((m:ℤ)*x)-a := by dsimp [z]; ring
      have h' : actual Y m b x z ≠ 0 := by simpa only [actual,ha,hc,centered] using hg
      exact ⟨(x,z),mem_product.mpr ⟨param_of_center hm hbox,(support_parts h').2.1⟩, h',Prod.ext ha rfl⟩
    · contradiction
  · rintro ⟨x,z⟩ _ _
    simp only [f,g,actual,centered,dvd_mul_right,if_true]
    rw [show 2*((m:ℤ)*x)-((m:ℤ)*x+z)=(m:ℤ)*x-z by ring]

/-- After unthinning the midpoint, the inner sum is the complete sum on the
same parity. The outer root and the second root both retain the puncture at zero. -/
theorem center_parity {Y : ℕ} {b : Pair} {a : ℤ} (ha : a ∈ rootBox Y) :
    (∑ k ∈ intBox (rootN Y), centered Y b a k) =
    ∑ c ∈ rootBox Y, if a % 2 = c % 2 then val Y b.1 a * val Y b.2 c else 0 := by
  apply sum_bij_ne_zero (fun k _ _ => 2*k-a)
  · intro k _ h; exact root_mem_of_ne (right_ne_zero_of_mul h)
  · intro _ _ _ _ _ _ h; omega
  · intro c hc h
    split_ifs at h with he
    · let k : ℤ := (a+c)/2
      have hk : 2*k-a=c := by dsimp [k]; omega
      have h₁ := mem_Icc.mp (mem_erase.mp ha).2
      have h₂ := mem_Icc.mp (mem_erase.mp hc).2
      have hbox : k ∈ intBox (rootN Y) := mem_Icc.mpr ⟨by linarith, by linarith⟩
      exact ⟨k,hbox,by simpa only [centered,hk] using h,hk⟩
    · contradiction
  · intro k _ _; rw [if_pos (by omega : a % 2 = (2*k-a) % 2)]; rfl


def midA (b : Pair) (r : Rat3) (θ : ℝ) : ℝ := 2*errA b r - θ
def midB (b : Pair) (r : Rat3) : ℝ := errP b r - errH b r

def midSlow (Y : ℕ) (b : Pair) (r : Rat3) (θ : ℝ) (a k : ℤ) : ℂ :=
  cut Y ((2:ℝ)*k-a) * e (midA b r θ*(k:ℝ)^2 + (midB b r-a*midA b r θ)*(k:ℝ) +
    (b.2.1*(a:ℝ)^2-b.2.2*(a:ℝ)))

def midFast (r : Rat3) (q : ℕ) (t a k : ℤ) : ℂ :=
  ratWave (r.q*q) ((2*r.A*(q:ℤ)-t*(r.q:ℤ))*(k^2-a*k) + (r.B-r.C)*(q:ℤ)*k)

theorem val_norm (Y : ℕ) (b : Atom) (a : ℤ) : ‖val Y b a‖ ≤ 1 := by
  simpa only [val, chirp, norm_mul, e_norm, mul_one] using cut_norm Y (a:ℝ)

/-- Splitting the second atom on the parity progression does not require the
original atoms to come with individual rational approximants. In the midpoint
coordinate the nonconstant part of its phase is `4*α₂*(k²-a*k)+2*β₂*k`.
Thus the rational period divides `r.q*q`, with no division by 2 or 4 mod `m`. -/
theorem center_factor (Y : ℕ) (b : Pair) (r : Rat3) {q : ℕ} (hq : 0 < q) (t a k : ℤ) :
    centered Y b a k = midSlow Y b r (tau b - t/(q:ℝ)) a k * (val Y b.1 a * midFast r q t a k) := by
  have hr' : (r.q:ℝ) ≠ 0 := by exact_mod_cast r.q_pos.ne'
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have he : e (b.2.1*(2*(k:ℝ)-a)^2+b.2.2*(2*(k:ℝ)-a)) =
      e (midA b r (tau b-t/(q:ℝ))*(k:ℝ)^2+(midB b r-a*midA b r (tau b-t/(q:ℝ)))*(k:ℝ)+
        (b.2.1*(a:ℝ)^2-b.2.2*(a:ℝ))) * midFast r q t a k := by
    unfold midFast ratWave
    rw [← e_add]; congr 1; unfold midA midB errA errP errH sig tau linP linH
    push_cast; field_simp; ring
  unfold centered midSlow val chirp
  push_cast
  rw [he]; ring

theorem midFast_congr (r : Rat3) {q : ℕ} (hq : 0 < q) (t a : ℤ) {k l : ℤ}
    (h : k ≡ l [ZMOD ((r.q*q:ℕ):ℤ)]) : midFast r q t a k = midFast r q t a l := by
  apply ratWave_congr (Nat.mul_pos r.q_pos hq)
  exact (((h.pow 2).sub (h.mul_left a)).mul_left _).add (h.mul_left _)

/-- Weighted residual bounds for `4*α₂` and `2*β₂` on the midpoint progression. -/
theorem mid_coef_bounds {Y H H' : ℕ} {b : Pair} {r : Rat3} {θ : ℝ}
    (hb : fits Y H b r) (hθ : |θ| * (rootN Y:ℝ)^2 ≤ H') :
    |midA b r θ| * (rootN Y:ℝ)^2 ≤ 2*(H:ℝ)+H' ∧ |midB b r| * (rootN Y:ℝ) ≤ 2*(H:ℝ) := by
  let N : ℝ := rootN Y
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have ha : |errA b r| * N^2 ≤ H := hb.2.1
  have hp : |errP b r| * N ≤ H := hb.2.2.1
  have hh : |errH b r| * N ≤ H := hb.2.2.2
  change |θ| * N^2 ≤ H' at hθ
  constructor
  · calc
      _ ≤ (|2*errA b r|+|θ|)*N^2 := mul_le_mul_of_nonneg_right (abs_sub ..) (sq_nonneg _)
      _ ≤ _ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; nlinarith only [ha,hθ]
  · calc
      _ ≤ (|errP b r|+|errH b r|)*N := mul_le_mul_of_nonneg_right (abs_sub ..) hn
      _ ≤ _ := by linarith only [show (|errP b r|+|errH b r|)*N=|errP b r| * N+|errH b r| * N by ring,hp,hh]

theorem midSlow_norm (Y : ℕ) (b : Pair) (r : Rat3) (θ : ℝ) (a k : ℤ) :
    ‖midSlow Y b r θ a k‖ ≤ 1 := by
  simpa only [midSlow,norm_mul,e_norm,mul_one] using cut_norm Y (2*(k:ℝ)-a)

theorem midSlow_tv {Y H H' : ℕ} {b : Pair} {r : Rat3} {θ : ℝ}
    (hb : fits Y H b r) (hθ : |θ| * (rootN Y:ℝ)^2 ≤ H') {a : ℤ} (ha : a ∈ rootBox Y)
    (z : ℕ → ℤ) (L : ℕ) (hz : Monotone z) (hbox : ∀ i ≤ L, z i ∈ intBox (rootN Y)) :
    tv (fun i => midSlow Y b r θ a (z i)) L ≤ 4 + 128*(H:ℝ) + 48*(H':ℝ) := by
  let N : ℝ := rootN Y
  let v (i : ℕ) : ℝ := z i
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have ha' : |(a:ℝ)| ≤ N := abs_intBox (mem_erase.mp ha).2
  have hv : Monotone v := fun i j h => by dsimp only [v]; exact_mod_cast hz h
  have hv' (i : ℕ) (hi : i ≤ L) : |v i| ≤ N := abs_intBox (hbox i hi)
  obtain ⟨hA,hB⟩ := mid_coef_bounds hb hθ
  change |midA b r θ| * N^2 ≤ 2*(H:ℝ)+H' at hA
  change |midB b r| * N ≤ 2*(H:ℝ) at hB
  have hB' : |midB b r-(a:ℝ)*midA b r θ| * N ≤ 4*(H:ℝ)+H' := by
    calc
      _ ≤ (|midB b r| + |(a:ℝ)*midA b r θ|) * N := mul_le_mul_of_nonneg_right (abs_sub ..) hn
      _ ≤ (|midB b r| + N*|midA b r θ|) * N := by rw [abs_mul]; gcongr
      _ ≤ _ := by nlinarith only [hA,hB]
  unfold midSlow
  apply (tv_mul _ _ L (fun _ => cut_norm ..) (fun _ => (e_norm _).le)).trans
  apply (add_le_add (cut_tv Y (fun i => 2*v i-a) L (fun i j h => by have := hv h; linarith))
    (quadratic_tv (midA b r θ) (midB b r-a*midA b r θ) (b.2.1*(a:ℝ)^2-b.2.2*(a:ℝ)) N v L hv hv')).trans
  nlinarith only [hA,hB']

/-- At a fixed first root, unthin the single midpoint residue modulo `m` to all
midpoints. The frozen first atom is only charged its sup norm. -/
theorem second_snap {Y H H' m q : ℕ} {b : Pair} {r : Rat3} {t a : ℤ}
    (hm : 0 < m) (hb : fits Y H b r) (hq : 0 < q) (hcop : (r.q*q).Coprime m)
    (hτ : |tau b - t/(q:ℝ)| * (rootN Y:ℝ)^2 ≤ H') (ha : a ∈ rootBox Y) :
    ‖(m:ℂ) * (∑ k ∈ intBox (rootN Y), if (m:ℤ) ∣ k then centered Y b a k else 0) -
        ∑ k ∈ intBox (rootN Y), centered Y b a k‖ ≤
      ((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1)*(5+128*(H:ℝ)+48*(H':ℝ)) := by
  let N := rootN Y
  let θ : ℝ := tau b - t/(q:ℝ)
  have hs := box_unthin N (r.q*q) m (Nat.mul_pos r.q_pos hq) hm hcop 0
    (fun k => val Y b.1 a * midFast r q t a k) (midSlow Y b r θ a)
    (fun k => by simpa only [norm_mul,midFast,ratWave,e_norm,mul_one] using val_norm Y b.1 a)
    (fun _ _ h => congrArg (val Y b.1 a * ·) (midFast_congr r hq t a h))
  apply le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (midSlow_norm Y b r θ a (N:ℤ))
    (midSlow_tv hb hτ ha (boxPoint N) (2*N) (boxPoint_mono N) (fun _ hi => boxPoint_mem N hi)))
    (by positivity : 0 ≤ ((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1))) |>.trans ?_
  · simpa only [Int.modEq_zero_iff_dvd, θ, ← center_factor Y b r hq t] using hs
  · ring_nf; rfl


private theorem sum_rows {ι : Type*} (I : Finset ι) (f g : ι → ℂ) (m : ℕ) (B : ℝ)
    (h : ∀ i ∈ I, ‖(m:ℂ)*f i-g i‖ ≤ B) :
    ‖(m:ℂ)*(∑ i ∈ I, f i) - ∑ i ∈ I, g i‖ ≤ (I.card:ℝ)*B := by
  rw [mul_sum, ← sum_sub_distrib]
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le I h

/-- The comparison at the actual two rational denominators. It is only their
coprimality to the palette prime, not smallness of their product, that is needed. -/
theorem rowMean_of_coprime {Y m H H' q : ℕ} {b : Pair} {r : Rat3} {t : ℤ}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hq : 0 < q) (hcop : (r.q*q).Coprime m)
    (hτ : |tau b - t/(q:ℝ)| * (rootN Y:ℝ)^2 ≤ H') :
    ‖rowMean Y m b r - parityTarget Y b‖ ≤
      (((paramBox Y).card:ℝ)+((rootBox Y).card:ℝ))*(((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1))*
        (9+160*(H:ℝ)+64*(H':ℝ))/(rootN Y:ℝ)^2 := by
  let N := rootN Y
  let I := paramBox Y
  let R := rootBox Y
  let G (x : ℤ) := ∑ y ∈ bigBox Y, liftAt Y m b r x y
  let F (x : ℤ) := ∑ y ∈ bigBox Y, if (m:ℤ) ∣ y then liftAt Y m b r x y else 0
  let J (a : ℤ) := ∑ k ∈ intBox N, if (m:ℤ) ∣ k then centered Y b a k else 0
  let L (a : ℤ) := ∑ k ∈ intBox N, centered Y b a k
  let S : ℝ := ((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1)
  let V : ℝ := 9+160*(H:ℝ)+64*(H':ℝ)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hr : m.Coprime r.q := (hcop.coprime_dvd_left (dvd_mul_right _ _)).symm
  have hf : (∑ x ∈ I, F x) = ∑ a ∈ R, J a := by
    calc
      _ = ∑ x ∈ I, ∑ z ∈ intBox N, actual Y m b x z := sum_congr rfl (fun x _ => (sample_row hm hr x).symm)
      _ = _ := center_image hm
  have hl : parityTarget Y b = (∑ a ∈ R, L a)/(N:ℂ)^2 := by
    unfold parityTarget; congr 1; exact sum_congr rfl (fun _ ha => (center_parity ha).symm)
  have error₁ := sum_rows I F G m (S*V) (fun _ hx => first_snap hm hb hq hcop hτ hx)
  rw [hf,norm_sub_rev] at error₁
  have error₂ := sum_rows R J L m (S*V) (fun a ha => (second_snap (palette_spec hm).1.pos hb hq hcop hτ ha).trans
    (mul_le_mul_of_nonneg_left (by dsimp only [V]; linarith) hS))
  have trg := dist_triangle (∑ x ∈ I, G x) ((m:ℂ)*(∑ a ∈ R, J a)) (∑ a ∈ R, L a)
  simp only [dist_eq_norm] at trg
  rw [hl]
  change ‖(∑ x ∈ I,G x)/(N:ℂ)^2 - (∑ a ∈ R,L a)/(N:ℂ)^2‖ ≤ _
  rw [← sub_div,norm_div]
  simp only [norm_pow, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply trg.trans ((add_le_add error₁ error₂).trans_eq ?_)
  change (I.card:ℝ)*(S*V)+(R.card:ℝ)*(S*V) = (I.card+R.card:ℝ)*S*V
  ring


private theorem box_card_le (K : ℕ) (hK : 0 < K) : (intBox K).card ≤ 3*K := by
  simp only [intBox,Int.card_Icc]; omega

theorem root_card_le (Y : ℕ) (hY : 0 < Y) : ((rootBox Y).card:ℝ) ≤ 3*(rootN Y:ℝ) := by
  have hN : 0 < rootN Y := pow_pos hY _
  exact_mod_cast (Finset.card_erase_le.trans (box_card_le _ hN) : (rootBox Y).card ≤ 3*rootN Y)

theorem param_card_le (Y : ℕ) (hY : 0 < Y) : ((paramBox Y).card:ℝ) ≤ 5*(longU Y:ℝ) := by
  have hU : 0 < longU Y := pow_pos hY _
  exact_mod_cast (by simp only [paramBox,intBox,Int.card_Icc]; omega : (paramBox Y).card ≤ 5*longU Y)

private theorem norm_double_sum {ι κ : Type*} (I : Finset ι) (J : Finset κ) (f : ι → κ → ℂ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, ‖f i j‖ ≤ 1) :
    ‖∑ i ∈ I, ∑ j ∈ J, f i j‖ ≤ (I.card:ℝ)*(J.card:ℝ) := by
  have hj (i : ι) (hi : i ∈ I) : ‖∑ j ∈ J, f i j‖ ≤ (J.card:ℝ) := by
    simpa using norm_sum_le_of_le J (hf i hi)
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le I hj

/-- No denominator assumptions. This uniform bound handles the case where one
conductor is already comparable to `Y`. -/
theorem rowMean_trivial {Y m : ℕ} (hY : 0 < Y) (b : Pair) (r : Rat3) :
    ‖rowMean Y m b r - parityTarget Y b‖ ≤ 24 := by
  have hN : 0 < rootN Y := pow_pos hY _
  have hB : (bigBox Y).card ≤ 3*(rootN Y*Y) := box_card_le _ (Nat.mul_pos hN hY)
  have hV : ((bigBox Y).card:ℝ) ≤ 3*((rootN Y:ℝ)*Y) := by exact_mod_cast hB
  have hnum (x y : ℤ) : ‖liftAt Y m b r x y‖ ≤ 1 := by
    simpa only [liftAt_eq, rowRat, ratWave, norm_mul, e_norm, mul_one] using mask_norm Y (m*(x:ℝ)) ((y:ℝ)/m)
  have hrow : ‖rowMean Y m b r‖ ≤ 15 := by
    rw [rowMean,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    apply (norm_double_sum (paramBox Y) (bigBox Y) _ (fun x _ y _ => hnum x y)).trans
    calc
      _ ≤ (5*(longU Y:ℝ))*(3*((rootN Y:ℝ)*Y)) :=
        mul_le_mul (param_card_le Y hY) hV (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        have hn : (longU Y:ℝ)*Y = (rootN Y:ℝ) := by exact_mod_cast (rfl : longU Y*Y = rootN Y)
        linear_combination 15*(rootN Y:ℝ)*hn
  have hroot := root_card_le Y hY
  have hpair : ‖parityTarget Y b‖ ≤ 9 := by
    rw [parityTarget,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    apply (norm_double_sum (rootBox Y) (rootBox Y) _ ?_).trans
    · calc
        _ ≤ (3*(rootN Y:ℝ))*(3*(rootN Y:ℝ)) := mul_le_mul hroot hroot (by positivity) (by positivity)
        _ = _ := by ring
    · intro a _ c _; split_ifs
      · rw [norm_mul]; exact (mul_le_mul (val_norm Y b.1 a) (val_norm Y b.2 c) (norm_nonneg _) zero_le_one).trans_eq (by ring)
      · simp
  linarith only [norm_sub_le_of_le hrow hpair]

end E773.Gram.Mean

namespace E773.Gram
open Finset Complex

/-- **Major-arc parity transfer, with the full saving.** Any retained row whose
carrier `tau` is major compares to the independent same-parity dot product.
Only the two conductor budgets, not their product, must be below `Y/2`. -/
theorem rowMean_major_strong {Y m H H' : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hτ : Maj Y H' 2 (tau b))
    (hH : 2*H < Y) (hH' : 2*H' < Y) :
    ‖rowMean Y m b r - parityTarget Y b‖ ≤
      4096 * (((max H H' : ℕ) : ℝ) + 1)^3 / (Y:ℝ)^98 := by
  obtain ⟨q,hq,hqH,t,hτ'⟩ := hτ
  let D : ℝ := (max H H' : ℕ)+1
  have hr := MeanGrid.palette_coprime hm r.q_pos (by have := hb.1; omega)
  have hcop := hr.symm.mul_left (MeanGrid.palette_coprime hm hq (by omega)).symm
  have hg := Mean.rowMean_of_coprime hm hb hq hcop hτ'
  have hY : 0 < Y := by omega
  have hY' : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hmY : (m:ℝ) ≤ Y := by exact_mod_cast (MeanGrid.palette_spec hm).2.1
  have hm' : (m:ℝ)+1 ≤ 2*Y := by linarith
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hd : (H:ℝ)+1 ≤ D := by
    have := (by exact_mod_cast Nat.le_max_left H H' : (H:ℝ) ≤ (max H H' : ℕ)); dsimp only [D]; linarith
  have hd' : (H':ℝ)+1 ≤ D := by
    have := (by exact_mod_cast Nat.le_max_right H H' : (H':ℝ) ≤ (max H H' : ℕ)); dsimp only [D]; linarith
  have hQ : ((r.q*q:ℕ):ℝ) ≤ D^2 := by
    have h₁ : (r.q:ℝ) ≤ H := by exact_mod_cast hb.1
    have h₂ : (q:ℝ) ≤ H' := by exact_mod_cast hqH
    rw [Nat.cast_mul,sq]; exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) hD
  have hB : ((r.q*q:ℕ):ℝ)*m*((m:ℝ)+1) ≤ D^2*Y*(2*Y) := by gcongr
  have hV : 9+160*(H:ℝ)+64*(H':ℝ) ≤ 256*D := by linarith
  have hU : (longU Y:ℝ) ≤ rootN Y := by
    exact_mod_cast (pow_le_pow_right₀ (show 1 ≤ Y by omega) (by decide : 99 ≤ 100))
  have hc : ((paramBox Y).card:ℝ)+((rootBox Y).card:ℝ) ≤ 8*(rootN Y:ℝ) := by
    linarith only [Mean.param_card_le Y hY, Mean.root_card_le Y hY, hU]
  calc
    _ ≤ _ := hg
    _ ≤ 8*(rootN Y:ℝ)*(D^2*Y*(2*Y))*(256*D)/(rootN Y:ℝ)^2 := by gcongr
    _ = _ := by
      change 8*((Y^100:ℕ):ℝ)*(D^2*Y*(2*Y))*(256*D)/((Y^100:ℕ):ℝ)^2 = 4096*D^3/(Y:ℝ)^98
      push_cast; field_simp; ring

/-- The convenient single-`Y` saving requires **no** size restrictions at all:
outside the coprime snapping regime the uniform absolute bound suffices. -/
theorem rowMean_major {Y m H H' : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hτ : Maj Y H' 2 (tau b)) :
    ‖rowMean Y m b r - parityTarget Y b‖ ≤
      4096 * (((max H H' : ℕ) : ℝ) + 1)^3 / (Y:ℝ) := by
  have hY : 0 < Y := (MeanGrid.palette_spec hm).1.pos.trans_le (MeanGrid.palette_spec hm).2.1
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  by_cases h : 2*H < Y ∧ 2*H' < Y
  · apply (rowMean_major_strong hm hb hτ h.1 h.2).trans
    apply div_le_div_of_nonneg_left (by positivity) hY'
    simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hY : (1:ℝ) ≤ Y) (by decide : 1 ≤ 98)
  · have hB : Y ≤ 2*max H H' := by omega
    have hB' : (Y:ℝ) ≤ 2*(max H H' : ℕ) := by exact_mod_cast hB
    let D : ℝ := (max H H' : ℕ)+1
    have hD : 1 ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg (α:=ℝ) (max H H')]
    have hpow : D ≤ D^3 := by simpa only [pow_one] using pow_le_pow_right₀ hD (by decide : 1 ≤ 3)
    apply (Mean.rowMean_trivial (m:=m) hY b r).trans ((le_div_iff₀ hY').mpr ?_)
    change 24*(Y:ℝ) ≤ 4096*D^3
    have hyD : (Y:ℝ) ≤ 2*D := by dsimp only [D]; linarith
    linarith

/-- The equal-budget statement, with the conductor exponent and constant explicit. -/
theorem rowMean_major_same {Y m H : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hτ : Maj Y H 2 (tau b)) :
    ‖rowMean Y m b r - parityTarget Y b‖ ≤ 4096 * ((H:ℝ)+1)^3 / (Y:ℝ) := by
  simpa only [max_self] using rowMean_major hm hb hτ

end E773.Gram
