import Submission.ShadowMomentDirty

/-! # Clean three-path moment and first-mass tail for the split-root tester

* `Moment.clean_moment_side` bounds the oriented moment with the degree sum
  on the pole side only. `Moment.clean_moment` counts all ordered ends.
* `Moment.tail3_power` gives a finite power saving for the dirty-path term
  in the tail of all simple three-paths, not just clean ones.
* `Moment.tail3_uniform` gives the order-uniform first-mass tail at a fixed
  cube-root degree cap. The cutoffs precede the host, including its type.

The actual vertices, including all middles, were kept distinct even across
parities. Thus the all-ends statements work for ordinary hosts as well.
-/

namespace Shadow713.Moment
open Finset SimpleGraph Filter
noncomputable section
universe u

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The finite ε-free rescaling, for order at most `k³` and degree at most
`D*k`. A fixed tolerance `δ` controls the coefficient of the dirty paths;
the other dirty term grows only as `k⁴` with that tolerance fixed. -/
theorem tail3_cube (hG : J.Free G) (D k δ : ℝ) (s : ℕ) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hn : (Fintype.card V : ℝ) ≤ k^3) (hd : ∀ v, (deg G v : ℝ) ≤ D*k) :
    (tail3 G s : ℝ) ≤ ((4/s)*momentConstant*(1+D^3) + 4*δ*D^3)*k^6 + 4*D*(starCut δ)^2*k^4 := by
  refine (tail3_finite hG δ (D*k) s hs hδ (mul_nonneg hD hk) hd).trans ?_
  calc
    _ ≤ (4/s)*momentConstant*((k^3)^2 + k^3*(D*k)^3) + 4*k^3 * ((D*k)*(δ*(D*k)^2+(starCut δ)^2)) := by
      have hC := momentConstant_pos.le
      gcongr
    _ = _ := by ring

/-- An explicit (non-optimized) rate in the finite tail bound. Choosing
`δ = n^(-1/195)` balances the star-density error against the small stars. -/
theorem tail3_power (hG : J.Free G) (n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (D : ℝ) (hD : 0 ≤ D) (hcard : Fintype.card V ≤ n)
    (hd : ∀ v, (deg G v : ℝ) ≤ D * (n : ℝ)^(1/3 : ℝ)) :
    (tail3 G s : ℝ) ≤ (4/s)*momentConstant*(1+D^3)*(n:ℝ)^2 +
      (4*D^3 + 4*D*(16^2*64)^2)*(n:ℝ)^(2-1/195 : ℝ) := by
  let q := (n : ℝ)^(1/195 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have powq (r : ℕ) : q^r = (n : ℝ)^((r:ℝ)/195) := by
    rw [← Real.rpow_natCast q r]; dsimp only [q]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  have hk : q^65 = (n:ℝ)^(1/3 : ℝ) := by rw [powq]; norm_num
  have hkc : (q^65)^3 = (n:ℝ) := by rw [← pow_mul,powq]; norm_num
  have ht := tail3_cube hG D (q^65) (1/q) s hD (by positivity) hs (by positivity)
    (by rw [hkc]; exact_mod_cast hcard) (by rwa [hk])
  have hstar : starCut (1/q) = (16^2*64)*q^64 := by simp [starCut,div_eq_mul_inv]
  rw [hstar] at ht
  let A := (4/s)*momentConstant*(1+D^3)
  let B := 4*D*(16^2*64)^2
  have hlow : B * q^388 ≤ B * q^389 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by dsimp [B]; positivity)
  calc
    _ ≤ _ := ht
    _ = A*q^390 + 4*D^3*q^389 + B*q^388 := by
      change (A + _)*(q^65)^6 + _ = _; dsimp only [B]; field_simp
    _ ≤ A*q^390 + (4*D^3+B)*q^389 := by linarith only [hlow]
    _ = _ := by
      rw [show q^390 = (n:ℝ)^2 by rw [show (390:ℕ) = (65*3)*2 by decide,pow_mul,pow_mul,hkc],powq]
      congr 2; norm_num

/-- Uniform integrability of the *first mass* of the actual simple-path
counts. This is simultaneous for all orders at most `n`, and all cutoffs
`s ≥ s₀`. No assumption about the number of dirty paths is required. -/
theorem tail3_uniform (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ s₀ n₀ : ℕ, ∀ (s n : ℕ), s₀ ≤ s → n₀ ≤ n →
    ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), J.Free H → Fintype.card W ≤ n →
    (∀ v, (deg H v : ℝ) ≤ D * (n : ℝ)^(1/3 : ℝ)) → (tail3 H s : ℝ) ≤ ε * n^2 := by
  let δ := ε / (16 * (1+D^3))
  have hden : 0 < 16 * (1+D^3) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  let s₀ := ⌈16 * momentConstant * (1+D^3) / ε⌉₊ + 1
  let m := ⌈16 * D * (starCut δ)^2 / ε⌉₊ + 1
  refine ⟨s₀,m^3,?_⟩
  intro s n hs hn W _ H hH hcard hdeg
  let k := (n : ℝ)^(1/3 : ℝ)
  have hk : 0 ≤ k := Real.rpow_nonneg (by positivity) _
  have hk3 : k^3 = (n : ℝ) := by rw [← Real.rpow_natCast k 3]; dsimp only [k]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hmk : (m : ℝ) ≤ k := le_of_pow_le_pow_left₀ (n := 3) (by decide) hk (by rw [hk3]; exact_mod_cast hn)
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hk1 : 1 ≤ k := (by exact_mod_cast hm1 : (1:ℝ) ≤ m).trans hmk
  have hspos : 0 < s := (Nat.zero_lt_succ _).trans_le hs
  have hs' : (0:ℝ) < s := by exact_mod_cast hspos
  have hs₀ : 16*momentConstant*(1+D^3)/ε ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hs)
  have hm₀ : 16*D*(starCut δ)^2/ε ≤ k^2 := (Nat.le_ceil _).trans <|
    (by exact_mod_cast Nat.le_succ _ : (⌈16*D*(starCut δ)^2/ε⌉₊ : ℝ) ≤ m).trans (hmk.trans (by nlinarith [mul_nonneg hk (sub_nonneg.mpr hk1)]))
  have hcost : (4/s)*momentConstant*(1+D^3) ≤ ε/4 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hs' (by norm_num)]
    linarith only [(div_le_iff₀ hε).mp hs₀]
  have htol : 4*δ*D^3 ≤ ε/4 := by
    unfold δ; field_simp; nlinarith
  have hlow : 4*D*(starCut δ)^2 ≤ ε/4*k^2 := by linarith only [(div_le_iff₀ hε).mp hm₀]
  have ht := tail3_cube hH D k δ s hD hk hspos hδ (by rw [hk3]; exact_mod_cast hcard) hdeg
  calc
    _ ≤ _ := ht
    _ ≤ (ε/4 + ε/4)*k^6 + (ε/4*k^2)*k^4 := add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add hcost htol) (by positivity)) (mul_le_mul_of_nonneg_right hlow (by positivity))
    _ ≤ ε*k^6 := by nlinarith only [mul_nonneg hε.le (pow_nonneg hk 6)]
    _ = _ := by rw [show (6:ℕ) = 3*2 by decide,pow_mul,hk3]

/-- The uniform quantifiers in filter form, useful for passing to host
sequences without choosing a threshold separately for each sequence. -/
theorem eventually_tail3 (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {W : Type u} [Fintype W] (H : SimpleGraph W), J.Free H → Fintype.card W ≤ n →
      (∀ v, (deg H v : ℝ) ≤ D * (n : ℝ)^(1/3 : ℝ)) → (tail3 H s : ℝ) ≤ ε * n^2 := by
  obtain ⟨s₀,n₀,h⟩ := tail3_uniform.{u} D ε hD hε
  exact eventually_atTop.mpr ⟨s₀,fun s hs ↦ eventually_atTop.mpr ⟨n₀,fun n hn ↦ h s n hs hn⟩⟩

end
end Shadow713.Moment
