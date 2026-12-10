import Mathlib

/-! Elementary height lemmas for the pair-sum prime-factor bound. -/

namespace E126Core

noncomputable def hgt (x y : ℕ) : ℝ :=
  Real.log (max (x / x.gcd y) (y / x.gcd y) : ℕ)

theorem hgt_self (x : ℕ) : hgt x x = 0 := by
  by_cases hx : x = 0
  · simp [hx, hgt]
  simp [hgt, Nat.div_self (Nat.pos_of_ne_zero hx)]

theorem hgt_comm (x y : ℕ) : hgt x y = hgt y x := by
  simp only [hgt, Nat.gcd_comm y x, max_comm]

private theorem hgt_rat (x y : ℕ) (hy : y ≠ 0) :
    hgt x y = Height.logHeight₁ ((x : ℚ) / y) := by
  rw [Rat.logHeight₁_eq_log_max]
  have heq : (x : ℚ) / y = mkRat (x : ℤ) y := by simp [Rat.mkRat_eq_div]
  simp [-Int.natCast_ediv, heq, Rat.num_mkRat, Rat.den_mkRat, hy, Int.ofNat_ediv_ofNat, hgt, Nat.gcd_comm y x]

theorem hgt_triangle (x y z : ℕ) (hy : y ≠ 0) (hz : z ≠ 0) :
    hgt x z ≤ hgt x y + hgt y z := by
  rw [hgt_rat x z hz, hgt_rat x y hy, hgt_rat y z hz]
  suffices (x : ℚ) / z = ((x : ℚ) / y) * (y / z) from this ▸ Height.logHeight₁_mul_le ..
  field_simp

private theorem card_le_small_diameter (A : Finset ℕ) (x : ℕ) (hx : x ≠ 0)
    (h : ∀ y ∈ A, max (x / x.gcd y) (y / x.gcd y) < 16) : A.card ≤ 256 := by
  let f : ℕ → ℕ × ℕ := fun y => (x / x.gcd y, y / x.gcd y)
  have hmap : Set.MapsTo f A (Finset.range 16 ×ˢ Finset.range 16 : Finset (ℕ × ℕ)) := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (h y hy)
    simpa [f] using And.intro h₁ h₂
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro y hy z hz heq
    have h₁ : x / x.gcd y = x / x.gcd z := congrArg Prod.fst heq
    have h₂ : y / x.gcd y = z / x.gcd z := congrArg Prod.snd heq
    have hm (v : ℕ) := Nat.div_mul_cancel (Nat.gcd_dvd_left x v)
    have hd : x / x.gcd y ≠ 0 := by intro e; have hmy := hm y; simp [e, hx.symm] at hmy
    have hg : x.gcd y = x.gcd z := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
      calc
        (x / x.gcd y) * x.gcd y = x := hm y
        _ = (x / x.gcd y) * x.gcd z := by rw [h₁, hm]
    calc
      y = y / x.gcd y * x.gcd y := (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm
      _ = z / x.gcd z * x.gcd z := by rw [h₂,hg]
      _ = z := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  simpa using Finset.card_le_card_of_injOn f hmap hinj

theorem height_setup (A : Finset ℕ) (hpos : ∀ x ∈ A, x ≠ 0) (hbig : 300 ≤ A.card) :
    ∃ H : ℝ, 4 * Real.log 2 ≤ H ∧ (∀ x ∈ A, ∀ y ∈ A, hgt x y ≤ H) ∧
        ∃ c ∈ A, ∃ d ∈ A, ∀ y ∈ A, H / 2 ≤ hgt c y ∨ H / 2 ≤ hgt d y := by
  classical
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨c,d⟩, hcd, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun z => hgt z.1 z.2) (hne.product hne)
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  have hm (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) := hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  refine ⟨hgt c d, ?_, hm, c,hc,d,hd,?_⟩
  · by_contra! hsmall
    have hlog : Real.log 16 = 4 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
    have hle := card_le_small_diameter A c (hpos c hc) (by
      intro y hy
      have hxy := (hm c hc y hy).trans_lt hsmall
      rw [← hlog] at hxy
      change Real.log ((max _ _ : ℕ) : ℝ) < Real.log 16 at hxy
      by_contra! h'
      apply hxy.not_ge
      exact Real.log_le_log (by norm_num) (by exact_mod_cast h'))
    omega
  · intro y hy
    have htri := hgt_triangle c y d (hpos y hy) (hpos d hd)
    rw [hgt_comm y d] at htri
    rcases le_total (hgt c y) (hgt d y) with h|h
    · right; linarith
    · left; linarith

theorem hgt_le_log_sum (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    hgt x y ≤ Real.log (x + y : ℕ) - Real.log (x.gcd y : ℕ) := by
  have hg : 0 < x.gcd y := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)
  have hfrac : 0 < x / x.gcd y := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.gcd_dvd_left ..)) hg
  have hm : 0 < max (x / x.gcd y) (y / x.gcd y) := hfrac.trans_le (le_max_left ..)
  have hs : x.gcd y ∣ x+y := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hs' : max (x / x.gcd y) (y / x.gcd y) ≤ (x+y)/x.gcd y :=
    max_le (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
  calc
    hgt x y ≤ Real.log (((x+y)/x.gcd y : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hs')
    _ = _ := by rw [Nat.cast_div hs (by exact_mod_cast hg.ne'), Real.log_div] <;> positivity

noncomputable def cutoff (H : ℝ) (p : ℕ) : ℕ := ⌊(H + Real.log 2) / Real.log p⌋₊

theorem cutoff_mul_log_le (H : ℝ) (hH : 0 ≤ H) (p : ℕ) (hp : p.Prime) :
    (cutoff H p : ℝ) * Real.log p ≤ H + Real.log 2 := by
  have hp' : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact (le_div_iff₀ hp').mp (Nat.floor_le (by positivity : 0 ≤ (H + Real.log 2) / Real.log p))

private theorem cutoff_bound_for (H : ℝ) (p x y z : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hd : x.gcd y ∣ z) (hzle : z ≤ x+y) (hH : hgt x y ≤ H) :
    z.factorization p ≤ min (x.factorization p) (y.factorization p) + cutoff H p := by
  let g := x.gcd y
  let r := z/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd) hg
  have hrle : r ≤ 2 * max (x/g) (y/g) := by
    calc
      r ≤ (x+y)/g := Nat.div_le_div_right hzle
      _ = x/g + y/g := Nat.add_div_of_dvd_left (Nat.gcd_dvd_right ..)
      _ ≤ _ := by omega
  have hf : z.factorization p ≤ min (x.factorization p) (y.factorization p) + r.factorization p := by
    have e := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hr.ne' hg.ne' (a := r) (b := g))
    have eg := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_gcd hx hy)
    simp only [Finsupp.add_apply] at e
    simp only [Finsupp.inf_apply] at eg
    change (z/g * g).factorization p = r.factorization p + g.factorization p at e
    rw [Nat.div_mul_cancel hd] at e
    rw [e, add_comm, eg]
  have hm : 0 < max (x/g) (y/g) := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ r.factorization p)
      (show (p : ℝ) ^ r.factorization p ≤ 2 * ((max (x/g) (y/g) : ℕ) : ℝ) by
        exact_mod_cast (Nat.ordProj_le p hr.ne').trans hrle)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast hm.ne')] at hlog
  have hp' : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  change Real.log ((max (x/g) (y/g) : ℕ) : ℝ) ≤ H at hH
  have hc : r.factorization p ≤ cutoff H p :=
    Nat.le_floor ((le_div_iff₀ hp').mpr (by linarith))
  omega

theorem valuation_cutoff (H : ℝ) (p x y : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : x ≠ y) (hH : hgt x y ≤ H) :
    (Nat.dist x y).factorization p ≤ min (x.factorization p) (y.factorization p) + cutoff H p ∧
    (x+y).factorization p ≤ min (x.factorization p) (y.factorization p) + cutoff H p := by
  apply And.intro
  · apply cutoff_bound_for H p x y _ hp hx hy (hne ∘ Nat.eq_of_dist_eq_zero) _ _ hH
    · rcases le_total x y with h|h
      · rw [Nat.dist_eq_sub_of_le h]; exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
      · rw [Nat.dist_eq_sub_of_le_right h]; exact Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    · unfold Nat.dist; omega
  · exact cutoff_bound_for H p x y _ hp hx hy (by omega) (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) le_rfl hH

end E126Core
