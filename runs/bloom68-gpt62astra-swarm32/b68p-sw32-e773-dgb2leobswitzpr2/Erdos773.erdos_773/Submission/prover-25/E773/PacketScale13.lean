import Submission.E773.PrimeFrames
/-! Positive arithmetic and quadrature scales for the finite frequency packets. -/
namespace E773.PacketScale13

variable {d u v N c m p K : ℕ}

/-- Three minors as positive natural numbers, their three dual periods and the
single frequency-grid offset count. Use `floor + 1` (always positive) in the finite probe. -/
def baseCount (N u v : ℕ) : ℕ := 8*N/(u*v)+1

def totalDen (d u v : ℕ) : ℕ := d*u*v

def slot (d u v c m : ℕ) : Prop :=
  (c=d ∧ m=u*v) ∨ (c=u ∧ m=d*v) ∨ (c=v ∧ m=d*u)

/-- A slot stride times its local period is the full (common) arithmetic denominator. -/
theorem slot_eq (hc : slot d u v c m) : c*m = totalDen d u v := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [totalDen, mul_comm,mul_left_comm]

theorem slot_coprime (hdu : d.Coprime u) (hdv : d.Coprime v) (huv : u.Coprime v)
    (hc : slot d u v c m) : c.Coprime m := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [hdu.mul_right hdv, hdu.symm.mul_right huv, hdv.symm.mul_right huv.symm]

theorem slot_height (hu : 0<u) (hv : 0<v) (hud : u≤d) (hvd : v≤d)
    (hc : slot d u v c m) : 0<c ∧ c≤d ∧ 0 < m := by
  have hd : 0<d := hu.trans_le hud
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega,by positivity⟩

/-- Two distinct bounded slots determine the full frequency: common factors with p are allowed. -/
theorem lcm_DU (p v : ℕ) (hc : d.Coprime u) :
    Nat.lcm (p*(u*v)) (p*(d*v)) = p*totalDen d u v := by
  rw [Nat.lcm_mul_left, Nat.lcm_mul_right,hc.symm.lcm_eq_mul]
  simp [totalDen,mul_comm]

theorem base_bounds (huv : 0<u*v) (hbox : u*v≤N) :
    8*N ≤ baseCount N u v * (u*v) ∧ baseCount N u v * (u*v) ≤ 9*N := by
  have h := Nat.lt_mul_div_succ (8*N) huv
  have h' := Nat.div_mul_le_self (8*N) (u*v)
  unfold baseCount
  constructor
  · rw [mul_comm (_ / _ + 1) (u*v)]; exact h.le
  · rw [add_mul,one_mul]; omega

theorem total_bounds (huv : 0<u*v) (hbox : u*v≤N) :
    8*N*d ≤ baseCount N u v * totalDen d u v ∧ baseCount N u v * totalDen d u v ≤ 9*N*d := by
  obtain ⟨h,h'⟩ := base_bounds huv hbox
  rw [totalDen,show baseCount N u v*(d*u*v) = (baseCount N u v*(u*v))*d by ring]
  exact ⟨Nat.mul_le_mul_right d h,Nat.mul_le_mul_right d h'⟩

/-- On the trimmed frames the local quadrature on *each* slot has enough samples, but only
polynomially more samples than the physical interval length. -/
theorem slot_bounds (huv : 0<u*v) (hbox : u*v≤N) (hpos : 0<c) (hcd : c≤d)
    (hdc : d≤K*c) (hcm : c*m=totalDen d u v) :
    8*N ≤ baseCount N u v*m ∧ baseCount N u v*m ≤ 9*K*N := by
  obtain ⟨h,h'⟩ := total_bounds (d:=d) huv hbox
  have hId : baseCount N u v*totalDen d u v = baseCount N u v*m*c := by rw [← hcm]; ring
  rw [hId] at h h'
  exact ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hcd).trans h) hpos,
    Nat.le_of_mul_le_mul_right (h'.trans (by calc
      _ ≤ (9*N)*(K*c) := Nat.mul_le_mul_left _ hdc
      _ = _ := by ring)) hpos⟩

theorem ratios (hN : 0<N) (hc : 0<c) (hd : 0<d) (hTot₁ : 8*N*d ≤ p*totalDen d u v)
    (hTot₂ : p*totalDen d u v ≤ 9*N*d) (hdc : d≤K*c) (hm : p*m ≤ 9*K*N) :
    (1:ℝ)/9 ≤ ((d:ℝ)*N)/(p*totalDen d u v) ∧ ((d:ℝ)*N)/(p*totalDen d u v) ≤ (1:ℝ)/8 ∧
    (((p*m:ℕ):ℝ)/N ≤ 9*K) ∧ ((d:ℝ)/c)*(((p*m:ℕ):ℝ)/N) ≤ 9*(K:ℝ)^2 := by
  have hp : 0 < p*totalDen d u v := (by positivity : 0 < 8*N*d).trans_le hTot₁
  have C : (0:ℝ) < c := by exact_mod_cast hc
  have T : (0:ℝ) < p*(totalDen d u v:ℝ) := by exact_mod_cast hp
  have Npos : (0:ℝ) < N := by exact_mod_cast hN
  have kR : ((d:ℝ)/c) ≤ K := (div_le_iff₀ C).2 (by exact_mod_cast hdc)
  have mR : (((p*m:ℕ):ℝ)/N) ≤ 9*K := (div_le_iff₀ Npos).2 (by exact_mod_cast hm)
  refine ⟨(le_div_iff₀ T).2 ?_,(div_le_iff₀ T).2 ?_,mR,?_⟩
  · have hh : (p:ℝ) * totalDen d u v ≤ 9*N*d := by exact_mod_cast hTot₂
    linarith
  · have hh : (8:ℝ)*N*d ≤ p*(totalDen d u v:ℝ) := by exact_mod_cast hTot₁
    linarith
  · calc
      _ ≤ (K:ℝ)*(9*K) := mul_le_mul kR mR (by positivity) (by positivity)
      _ = _ := by ring

/-- Frame numerical data needed to apply the preceding generic finite estimates. -/
structure FrameData (N d u v : ℕ) : Prop where
  pos_u : 0<u
  pos_v : 0<v
  le_ud : u≤d
  le_vd : v≤d
  uv_le : u*v≤N
  du : d.Coprime u
  dv : d.Coprime v
  uv : u.Coprime v

set_option exponentiation.threshold 101000 in
lemma height_sq_le_bigN (l : ℕ) : height l^2 ≤ bigN l := by
  rcases eq_or_ne l 0 with rfl|hl
  · norm_num [height,bigN]
  · rw [height,bigN,← pow_mul]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hl) (by decide)

lemma frameData {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a∈B.angles) :
    FrameData (bigN l) (D a).toNat (U a).toNat (V a).toNat := by
  let H := B.frame_spec ha
  have hD : 0<D a := H.pos_U.trans H.lt_UD
  have hu : (((U a).toNat:ℕ):ℤ) = U a := Int.toNat_of_nonneg H.pos_U.le
  have hv : (((V a).toNat:ℕ):ℤ) = V a := Int.toNat_of_nonneg H.pos_V.le
  have hd : (((D a).toNat:ℕ):ℤ) = D a := Int.toNat_of_nonneg hD.le
  refine ⟨by have := H.pos_U; omega,by have := H.pos_V; omega,by have := H.lt_UD; omega,by have := H.lt_VD; omega,?_,?_,?_,?_⟩
  · have hh : (D a).toNat ≤ height l := by have := H.ub_norm; omega
    apply le_trans _ (height_sq_le_bigN l)
    rw [sq]
    exact Nat.mul_le_mul (by have := H.lt_UD; omega) (by have := H.lt_VD; omega)
  all_goals apply Nat.isCoprime_iff_coprime.mp
  · rw [hd,hu]; exact H.coprime_DU
  · rw [hd,hv]; exact H.coprime_DV
  · rw [hu,hv]; exact H.coprime_UV

lemma height_dvd_bigN (l : ℕ) : height l ∣ bigN l :=
  pow_dvd_pow _ (by decide : 4 ≤ 100000)

/-- All physical nonzero CS lags lie in the common `kBox` even before trimming. -/
lemma mem_kBox {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles)
    {k : ℤ} (hk : |D a * k| < (bigN l : ℤ)) : k ∈ kBox l := by
  have h := B.frame_spec ha
  have hd : 0 < D a := h.pos_U.trans h.lt_UD
  have hN : 0 < bigN l := by have := abs_nonneg (D a*k); omega
  have hl : 0 < l := by
    by_contra! hl
    have hz : l = 0 := by omega
    simp [bigN,hz] at hN
  have hH : (0 : ℤ) < height l := by exact_mod_cast pow_pos hl 4
  have hprod : (height l : ℤ) * ((bigN l / height l:ℕ):ℤ) = (bigN l:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (height_dvd_bigN l)
  rw [abs_mul,abs_of_pos hd] at hk
  have hL : |k| ≤ (16 : ℤ) * (bigN l / height l : ℕ) := by
    apply le_of_mul_le_mul_left _ hH
    calc
      _ ≤ (16*D a)*|k| := mul_le_mul_of_nonneg_right h.lb_norm (abs_nonneg _)
      _ ≤ 16 * bigN l := by nlinarith
      _ = _ := by rw [← hprod]; ring
  change k ∈ Finset.Icc _ _
  rw [Finset.mem_Icc]; push_cast
  have hh : 0 ≤ ((bigN l / height l:ℕ):ℤ) := by positivity
  exact ⟨by have := (abs_le.mp hL).1; omega, by have := (abs_le.mp hL).2; omega⟩


/-- Uniform finite-mass bound for summing over the lags of a frame. `S` may already enforce
nonzero lag, angular trim or any other restrictions. -/
lemma lag_weight_le (D : ℤ) {N : ℕ} (hD : 0 < D) (hDN : D ≤ (N:ℤ))
    (S : Finset ℤ) (hS : ∀ k ∈ S, |D*k| ≤ (N:ℤ)) : (D:ℝ)*S.card ≤ 3*(N:ℝ) := by
  have ht : (D.toNat:ℤ) = D := Int.toNat_of_nonneg hD.le
  have hd : 0 < D.toNat := by omega
  have hn : D.toNat ≤ N := by omega
  let L := N / D.toNat
  have hs : S ⊆ Finset.Icc (-(L:ℤ)) (L:ℤ) := by
    intro k hk
    have hh := hS k hk
    rw [abs_mul, abs_of_pos hD, ← ht, ← Int.natCast_natAbs k] at hh
    have hc : D.toNat*k.natAbs ≤ N := by exact_mod_cast hh
    have hkL : k.natAbs ≤ L := (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hc)
    have hg : |k| ≤ (L:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hkL
    exact Finset.mem_Icc.mpr (abs_le.mp hg)
  have hsC : S.card ≤ 2*L+1 := by
    apply (Finset.card_le_card hs).trans_eq
    rw [Int.card_Icc]; omega
  have hle := Nat.mul_le_mul_left (D.toNat) hsC
  have hdl : D.toNat*L ≤ N := by simpa [mul_comm,L] using Nat.div_mul_le_self N D.toNat
  have hh : D.toNat*S.card ≤ 3*N := by nlinarith
  rw [← ht]
  exact_mod_cast hh

end E773.PacketScale13
