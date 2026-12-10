import FormalConjecturesUtil

/-! Simultaneous gap, mark and room tolerances for the final embedding criterion. -/

namespace E713.Scale

structure Frozen (R E k q K X Y Z Γ s₀ e : ℕ) (a p C γ δ θ n Δ : ℝ) : Prop where
  gap :
    let Bnear := 1 + ⌈(s₀ : ℝ)/θ⌉₊
    γ+(R:ℝ)^2/n + ((E:ℝ)*R*(4*(k:ℝ)*q*Bnear*C/n) + (R:ℝ)^2*(2*(q:ℝ)*Bnear/n))/δ < (p/C)^e
  marks :
    let Bnear := 1 + ⌈(s₀ : ℝ)/θ⌉₊
    let h := ⌈θ * Δ⌉₊
    let σ := 1 / Δ
    let τ := (h:ℝ) / Δ
    let ρ := ((h:ℝ) + Bnear) / Δ
    let cslot := (k:ℝ)*C*((1+3*(K:ℝ))*σ+σ)
    let mmark := (k:ℝ)*C*2*K*(max τ ρ + ρ)
    (R:ℝ)*δ+(X:ℝ)*cslot+(Y:ℝ)*mmark < γ*C
  room :
    let Bnear := 1 + ⌈(s₀ : ℝ)/θ⌉₊
    let Kr := Z + R*Bnear + Γ + 2*q
    (R:ℝ)*(⌊δ*Δ⌋₊:ℝ) + Z*(1+2*(s₀:ℝ)*(Kr+1)) + Z*(⌈θ*Δ⌉₊:ℝ) + Γ + Z < a*Δ
  width : 2*s₀+2 ≤ ⌈θ*Δ⌉₊
  near : ∀ d : ℕ, (d:ℝ) ≤ Δ → 1+s₀*d/⌈θ*Δ⌉₊ ≤ 1+⌈(s₀:ℝ)/θ⌉₊

end E713.Scale

namespace E713.Scale

theorem near_cutoff (s : ℕ) {θ : ℝ} (hθ : 0 < θ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ Δ ≥ A,
    2*s+2 ≤ ⌈θ*Δ⌉₊ ∧ ∀ d : ℕ, (d:ℝ) ≤ Δ → 1 + s*d/⌈θ*Δ⌉₊ ≤ 1+⌈(s:ℝ)/θ⌉₊ := by
  refine ⟨max 1 ((2*(s:ℝ)+2)/θ), le_max_left .., ?_⟩
  intro Δ hΔ
  have hΔ' := (le_max_left (1:ℝ) _).trans hΔ
  have hh := Nat.le_ceil (θ*Δ)
  have hsz : 2*(s:ℝ)+2 ≤ θ*Δ := by
    simpa only [mul_comm Δ θ] using (div_le_iff₀ hθ).mp ((le_max_right _ _).trans hΔ)
  constructor
  · exact_mod_cast hsz.trans hh
  · intro d hd
    apply Nat.add_le_add_left
    apply Nat.cast_le (α := ℝ) |>.1
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    push_cast
    refine le_trans ?_ (Nat.le_ceil ((s:ℝ)/θ))
    have hhpos : 0 < (⌈θ*Δ⌉₊:ℝ) := (mul_pos hθ (by linarith only [hΔ'])).trans_le hh
    apply (div_le_div_iff₀ hhpos hθ).mpr
    have hcom := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hθ.le) (Nat.cast_nonneg s)).trans
      (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg s))
    linarith only [hcom]

end E713.Scale

namespace E713.Scale
open Filter
open scoped Topology

theorem marks_eventually (k K X Y Bnear R : ℕ) {γ δ θ C : ℝ} (hθ : 0 < θ) (_hC : 0 < C)
    (hu : (R:ℝ)*δ+(Y:ℝ)*(k:ℝ)*C*2*(K:ℝ)*(θ+θ) < γ*C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ Δ : ℝ, A ≤ Δ →
      let σ := 1 / Δ
      let h := ⌈θ*Δ⌉₊
      let τ := (h:ℝ)/Δ
      let ρ := ((h:ℝ)+(Bnear:ℝ))/Δ
      let cslot := (k:ℝ)*C*((1+3*(K:ℝ))*σ+σ)
      let mmark := (k:ℝ)*C*2*(K:ℝ)*(max τ ρ + ρ)
      (R:ℝ)*δ+(X:ℝ)*cslot+(Y:ℝ)*mmark < γ*C := by
  let σ (d : ℝ) := 1/d
  let τ (d : ℝ) := (⌈θ*d⌉₊:ℝ)/d
  let ρ (d : ℝ) := ((⌈θ*d⌉₊:ℝ)+(Bnear:ℝ))/d
  have hs : Tendsto σ atTop (𝓝 0) := by simpa [σ] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ht : Tendsto τ atTop (𝓝 θ) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => θ) (h := fun d => θ+σ d)
      tendsto_const_nhds (by simpa using hs.const_add θ)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with d hD
      have hd : 0 < d := by linarith
      exact (le_div_iff₀ hd).mpr (Nat.le_ceil _)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with d hD
      have hd : 0 < d := by linarith
      have hc := (Nat.ceil_lt_add_one (mul_nonneg hθ.le hd.le)).le
      exact (div_le_div_of_nonneg_right hc hd.le).trans (by simp [σ,add_div,hd.ne'])
  have hr : Tendsto ρ atTop (𝓝 θ) := by
    simpa [ρ,τ,σ,div_eq_mul_inv,add_mul] using ht.add (hs.const_mul (Bnear:ℝ))
  have hctr (d : ℝ) : (R:ℝ)*δ+(X:ℝ)*((k:ℝ)*C*((1+3*(K:ℝ))*d+d))+
      (Y:ℝ)*((k:ℝ)*C*2*(K:ℝ)* (θ+θ)) =
      (R:ℝ)*δ+(X:ℝ)*((k:ℝ)*C*((1+3*(K:ℝ))*d+d))+
      (Y:ℝ)*(k:ℝ)*C*2*(K:ℝ)*(θ+θ) := by ring
  have hall := (((hs.const_mul (1+3*(K:ℝ))).add hs).const_mul ((k:ℝ)*C)).const_mul (X:ℝ)
  have hb := (((ht.max hr).add hr).const_mul ((k:ℝ)*C*2*(K:ℝ))).const_mul (Y:ℝ)
  have hfinal := (hall.const_add ((R:ℝ)*δ)).add hb
  have hlim : (R:ℝ)*δ + (X:ℝ)*((k:ℝ)*C*((1+3*(K:ℝ))*(0:ℝ)+0)) +
      (Y:ℝ)*((k:ℝ)*C*2*(K:ℝ)*(max θ θ+θ)) < γ*C := by
    simp only [max_self, hctr]; simpa using hu
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hfinal.eventually_lt_const hlim)
  exact ⟨max 1 A, le_max_left _ _, fun d hd => hA d ((le_max_right _ _).trans hd)⟩

end E713.Scale

namespace E713.Scale

theorem room_cutoff (R Z Γ s0 Kr : ℕ) {a δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hgap : (R : ℝ) * δ + Z * θ < a) : ∃ A : ℝ, 1 ≤ A ∧ ∀ Δ ≥ A,
      (R : ℝ) * (⌊δ * Δ⌋₊ : ℝ) + Z * (1 + 2 * (s0 : ℝ) * (Kr + 1)) +
      Z * (⌈θ * Δ⌉₊ : ℝ) + Γ + Z < a * Δ := by
  let C : ℝ := Z * (1 + 2 * (s0 : ℝ) * (Kr + 1)) + Γ + Z + Z
  let g := a - ((R : ℝ) * δ + Z * θ)
  have hg : 0 < g := sub_pos.mpr hgap
  refine ⟨max 1 (C / g + 1), le_max_left _ _, fun Δ hΔ ↦ ?_⟩
  have hd : 0 ≤ Δ := (by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left _ _).trans hΔ)
  have hf := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hδ.le hd)) (R.cast_nonneg (α:=ℝ))
  have hc := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (mul_nonneg hθ.le hd)).le
    (Z.cast_nonneg (α:=ℝ))
  have hlt : C < Δ * g := (div_lt_iff₀ hg).1 <| lt_of_lt_of_le
    (lt_add_one _) ((le_max_right _ _).trans hΔ)
  dsimp [C,g] at hlt
  linarith only [hf, hc, hlt]

end E713.Scale

namespace E713.Scale

theorem gap_cutoff (R E k q Bnear : ℕ) (C γ δ T : ℝ)
    (hδ : 0 < δ) (hT : γ < T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℝ, A ≤ n →
      γ + (R : ℝ)^2 / n +
        ((E : ℝ)*R*(4*(k : ℝ)*q*Bnear*C/n) + (R : ℝ)^2*(2*(q : ℝ)*Bnear/n))/δ < T := by
  let K : ℝ := (R : ℝ)^2 +
    ((E : ℝ)*R*(4*(k : ℝ)*q*Bnear*C) + (R : ℝ)^2*(2*(q : ℝ)*Bnear))/δ
  refine ⟨1 + max 0 (K/(T-γ)), by linarith [le_max_left 0 (K/(T-γ))], ?_⟩
  intro n hn
  have hn0 : 0 < n := by linarith [le_max_left 0 (K/(T-γ))]
  have hx : K/(T-γ) < n := by linarith [le_max_right 0 (K/(T-γ))]
  have hK := (div_lt_iff₀ (sub_pos.mpr hT)).mp hx
  have small : K/n < T - γ := (div_lt_iff₀ hn0).mpr (by linarith)
  calc
    _ = γ + K/n := by dsimp [K]; field_simp; ring
    _ < T := by linarith

end E713.Scale

namespace E713.Scale

theorem choose_slacks (R Y k K Z : ℕ) {T C a : ℝ} (hT : 0 < T)
    (hC : 0 < C) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ γ < T ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ θ0 : ℝ, 0 < θ0 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ0 →
        (R:ℝ)*δ+(Y:ℝ)*(k:ℝ)*C*2*K*(θ+θ)<γ*C ∧ (R:ℝ)*δ+(Z:ℝ)*θ<a := by
  let γ := T/2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let b := min (γ*C) a
  have hb : 0 < b := lt_min (mul_pos hγ hC) ha
  let U := (Y:ℝ)*k*C*4*K
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have h1 : 0 < 4*((R:ℝ)+1) := by positivity
  have h2 : 0 < 4*(U+(Z:ℝ)+1) := by positivity
  let δ := b/(4*((R:ℝ)+1))
  let θ0 := b/(4*(U+(Z:ℝ)+1))
  have hδ : 0 < δ := div_pos hb h1
  have hθ0 : 0 < θ0 := div_pos hb h2
  refine ⟨γ,hγ,by dsimp [γ]; linarith,δ,hδ,θ0,hθ0,?_⟩
  intro θ hθ hh
  have hr : δ*(4*((R:ℝ)+1)) ≤ b := (le_div_iff₀ h1).mp (le_refl δ)
  have he : θ*(4*(U+(Z:ℝ)+1)) ≤ b := (le_div_iff₀ h2).mp hh
  have hgc : b ≤ γ*C := min_le_left _ _
  have hac : b ≤ a := min_le_right _ _
  have huz := mul_nonneg hθ.le hU
  have hzz := mul_nonneg hθ.le (show 0 ≤ (Z:ℝ) by positivity)
  constructor
  · calc
      _ = (R:ℝ)*δ + U*θ := by dsimp [U]; ring
      _ < γ*C := by nlinarith
  · nlinarith

end E713.Scale

namespace E713.Scale

/-- For each fixed outer scale and all its associated combinatorial constants, choose
positive tolerances in order. Once any sufficiently small positive `θ` has been picked,
both the size and degree parameters can increase without changing `γ,δ,θ`. -/
theorem frozen (R E k q K X Y Z Γ s₀ e : ℕ) (a p C : ℝ) (ha : 0 < a) (hp : 0 < p) (hc : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ A : ℝ, 1 ≤ A ∧ ∀ n Δ : ℝ, A ≤ n → A ≤ Δ →
      Frozen R E k q K X Y Z Γ s₀ e a p C γ δ θ n Δ := by
  let T := (p/C)^e
  have hT : 0 < T := pow_pos (div_pos hp hc) _
  obtain ⟨γ,hγ,hγT,δ,hδ,θ₀,hθ₀,hslacks⟩ := choose_slacks R Y k K Z hT hc ha
  refine ⟨γ,hγ,δ,hδ,θ₀,hθ₀,?_⟩
  intro θ hθ hθ'
  obtain ⟨hw,hr⟩ := hslacks θ hθ hθ'
  let Bnear := 1+⌈(s₀:ℝ)/θ⌉₊
  let Kr := Z + R*Bnear + Γ + 2*q
  obtain ⟨A₁,hA₁,hgap⟩ := gap_cutoff R E k q Bnear C γ δ T hδ hγT
  obtain ⟨A₂,_,hmarks⟩ := marks_eventually k K X Y Bnear R hθ hc hw
  obtain ⟨A₃,_,hroom⟩ := room_cutoff R Z Γ s₀ Kr hδ hθ hr
  obtain ⟨A₄,_,hwidth⟩ := near_cutoff s₀ hθ
  let A := max (max A₁ A₂) (max A₃ A₄)
  have h₁ : A₁ ≤ A := (le_max_left A₁ A₂).trans (le_max_left ..)
  have h₂ : A₂ ≤ A := (le_max_right A₁ A₂).trans (le_max_left ..)
  have h₃ : A₃ ≤ A := (le_max_left A₃ A₄).trans (le_max_right ..)
  have h₄ : A₄ ≤ A := (le_max_right A₃ A₄).trans (le_max_right ..)
  refine ⟨A,hA₁.trans h₁,?_⟩
  intro n Δ hn hd
  obtain ⟨hsize,hnear⟩ := hwidth Δ (h₄.trans hd)
  exact ⟨hgap n (h₁.trans hn),hmarks Δ (h₂.trans hd),hroom Δ (h₃.trans hd),hsize,hnear⟩

end E713.Scale
