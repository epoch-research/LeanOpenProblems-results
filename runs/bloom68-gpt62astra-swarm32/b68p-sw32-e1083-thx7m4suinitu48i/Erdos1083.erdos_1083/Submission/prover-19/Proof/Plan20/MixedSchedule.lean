import Submission.Proof.Work.PolarClaims5

/-!
.                                

                                                                                       
                                                                                           
                                                                                       
                                                                 
-/

namespace Erdos1083.MixedSchedule

open PolarClaims5

/-- .                                                                                 
                                                                  -/
structure ScheduleData (A B : ℕ) where
  k : ℕ
  k_pos : 0 < k

namespace ScheduleData

variable {A B : ℕ} (s : ScheduleData A B)

abbrev H (_ : ScheduleData A B) : ℕ := A+B-1
abbrev u := s.k * (A-1)
abbrev v := s.k * (B-1)
abbrev U : ℕ := 2^s.u
abbrev V : ℕ := 2^s.v
abbrev T := s.U * s.V
abbrev M := s.T
abbrev Rmin := s.T

def radius (c0 R : ℕ) : ℕ := (c0+1) * (R / s.T + 1)

theorem T_pos : 0 < s.T := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

/-- .                                                                -/
theorem balance (hA : 2 ≤ A) (hAB : A ≤ B) :
    s.U^s.H * s.V = s.T^A ∧ s.U * s.V^s.H = s.T^B := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show A ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show B ≠ 0 by omega)
  simp only [T, U, V, u, v, H, Nat.succ_sub_one, Nat.add_succ_sub_one, ← pow_mul, ← pow_add]
  constructor <;> congr 1 <;> simp only [Nat.succ_eq_add_one] <;> ring

/-- .                                                                                 -/
private theorem absorb {T R c n x : ℕ} (hT : 0 < T) (hn : n ≠ 0)
    (hx : T^n * x ≤ c * R^n + T^n) : x ≤ ((c+1) * (R/T+1))^n := by
  let q := R/T+1
  have hR : R ≤ T*q := (Nat.lt_mul_div_succ R hT).le
  have ht : T ≤ T*q := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hT n)
  calc T^n * x ≤ c * R^n + T^n := hx
    _ ≤ c * (T*q)^n + (T*q)^n := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)) (Nat.pow_le_pow_left ht _)
    _ = (c+1) * (T*q)^n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (c+1)^n * (T*q)^n := Nat.mul_le_mul_right _ (Nat.le_self_pow hn _)
    _ = T^n * ((c+1)*q)^n := by simp only [mul_pow]; ring

/-- .                                                                                -/
theorem size_bounds (hA : 2 ≤ A) (hAB : A ≤ B) {c0 R nx ny sx sy : ℕ}
    (hnx : s.U^s.H * nx ≤ c0 * R^A) (hny : s.U * ny ≤ c0 * R^B)
    (hsx : s.V * sx ≤ nx + s.V) (hsy : s.V^s.H * sy ≤ ny) :
    sx ≤ (s.radius c0 R)^A ∧ sy ≤ (s.radius c0 R)^B := by
  obtain ⟨hx,hy⟩ := s.balance hA hAB
  constructor
  · apply absorb s.T_pos (by omega : A ≠ 0)
    calc s.T^A * sx = s.U^s.H * (s.V*sx) := by rw [← hx, Nat.mul_assoc]
      _ ≤ s.U^s.H * (nx + s.V) := Nat.mul_le_mul_left _ hsx
      _ = s.U^s.H * nx + s.T^A := by rw [Nat.mul_add, hx]
      _ ≤ _ := Nat.add_le_add_right hnx _
  · apply absorb s.T_pos (by omega : B ≠ 0)
    calc s.T^B * sy = s.U * (s.V^s.H * sy) := by rw [← hy, Nat.mul_assoc]
      _ ≤ s.U * ny := Nat.mul_le_mul_left _ hsy
      _ ≤ c0 * R^B := hny
      _ ≤ _ := Nat.le_add_right ..

/-- .                                                      -/
theorem mul_radius_le (c0 R : ℕ) (hR : s.Rmin ≤ R) :
    s.T * s.radius c0 R ≤ 2*(c0+1)*R := by
  have ht : s.T * (R/s.T+1) ≤ R+R := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_div_le R _) hR
  calc s.T * s.radius c0 R = (c0+1) * (s.T * (R/s.T+1)) := by unfold radius; ac_rfl
    _ ≤ (c0+1) * (R+R) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

/-- .                                                         -/
theorem radius_le (c0 R : ℕ) (hR : s.Rmin ≤ R) :
    s.radius c0 R ≤ 2*(c0+1)*R / s.T := by
  apply (Nat.le_div_iff_mul_le s.T_pos).mpr
  rw [Nat.mul_comm]
  exact s.mul_radius_le c0 R hR

/-- .                                                                                -/
private theorem price_bound {c0 cFan R : ℕ} {ε η : ℝ} (hε : 0 < ε)
    (hR : s.Rmin ≤ R)
    (hgain : (cFan:ℝ) * price A B (2*(c0+1)) ε ≤ η * (s.T:ℝ)^ε) :
    (↑(cFan * s.T^s.H) : ℝ) * price A B (s.radius c0 R) ε ≤ η * price A B R ε := by
  let T : ℝ := s.T
  let r : ℝ := s.radius c0 R
  let F : ℝ := (2*(c0+1) : ℕ)
  let p : ℝ := (s.H:ℝ) + ε
  have hT : 0 < T := Nat.cast_pos.mpr s.T_pos
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hp : 0 ≤ p := add_nonneg (Nat.cast_nonneg _) hε.le
  have hTr : T*r ≤ F*R := by dsimp only [T, r, F]; exact_mod_cast s.mul_radius_le c0 R hR
  have hTp : T^p = T^s.H * T^ε := by simp only [p, Real.rpow_add hT, Real.rpow_natCast]
  change (cFan:ℝ) * F^p ≤ η * T^ε at hgain
  rw [Nat.cast_mul, Nat.cast_pow]
  change (cFan:ℝ) * T^s.H * r^p ≤ η * (R:ℝ)^p
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hT ε)
  calc ((cFan:ℝ) * T^s.H * r^p) * T^ε = cFan * (T*r)^p := by
          rw [Real.mul_rpow hT.le hr, hTp]; ring
    _ ≤ cFan * (F*R)^p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hT.le hr) hTr hp) (Nat.cast_nonneg _)
    _ = ((cFan:ℝ) * F^p) * (R:ℝ)^p := by rw [Real.mul_rpow hF (Nat.cast_nonneg _)]; ring
    _ ≤ (η * T^ε) * (R:ℝ)^p := mul_le_mul_of_nonneg_right hgain
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (η * (R:ℝ)^p) * T^ε := by ring

/-- .                                                                               
                                                                                         -/
abbrev AtScale (c0 cFan : ℕ) (ε η : ℝ) (R r : ℕ) : Prop :=
  1 ≤ r ∧ 2*r ≤ R ∧ R ≤ s.M*r ∧
  (∀ nx ny sx sy : ℕ, s.U^s.H * nx ≤ c0 * R^A → s.U * ny ≤ c0 * R^B →
    s.V * sx ≤ nx + s.V → s.V^s.H * sy ≤ ny → sx ≤ r^A ∧ sy ≤ r^B) ∧
  (↑(cFan * s.T^s.H) : ℝ) * price A B r ε ≤ η * price A B R ε

end ScheduleData

/-- .                                                               -/
noncomputable def target (A B c0 cFan : ℕ) (ε η : ℝ) : ℕ :=
  max (4*(c0+1)) ⌈((cFan:ℝ) * price A B (2*(c0+1)) ε / η) ^ ε⁻¹⌉₊

/-- .                                                                          -/
noncomputable def schedule (A B c0 cFan : ℕ) (ε η : ℝ) : ScheduleData A B :=
  ⟨(target A B c0 cFan ε η).log2 / ((A-1)+(B-1)) + 1, Nat.zero_lt_succ _⟩

/-- .                                                                                      -/
theorem schedule_gain {A B : ℕ} (hA : 2 ≤ A) (c0 cFan : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    let s := schedule A B c0 cFan ε η
    4*(c0+1) ≤ s.T ∧ (cFan:ℝ) * price A B (2*(c0+1)) ε / η < (s.T:ℝ)^ε := by
  let n := target A B c0 cFan ε η
  let s := schedule A B c0 cFan ε η
  let K := (cFan:ℝ) * price A B (2*(c0+1)) ε / η
  have h₁ : 4*(c0+1) ≤ n := le_max_left ..
  have h₂ : ⌈K ^ ε⁻¹⌉₊ ≤ n := le_max_right ..
  have hn : n < s.T := by
    change n < 2^(s.k*(A-1)) * 2^(s.k*(B-1))
    rw [← pow_add, ← Nat.mul_add]
    apply (Nat.log2_lt (show n ≠ 0 by omega)).mp
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ n.log2 (by omega)
  refine ⟨h₁.trans hn.le, ?_⟩
  have hK : 0 ≤ K := by dsimp [K, price]; positivity
  apply (Real.rpow_inv_lt_iff_of_pos hK (Nat.cast_nonneg s.T) hε).mp
  exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h₂.trans_lt hn)

/-- .                                                                                 
                                                                                           -/
theorem active {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (c0 cFan : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    let s := schedule A B c0 cFan ε η
    ∀ R ≥ s.Rmin, s.AtScale c0 cFan ε η R (s.radius c0 R) := by
  intro s
  obtain ⟨hroom,hgain⟩ := schedule_gain (B := B) hA c0 cFan hε hη
  intro R hR
  have hhalf : 2 * s.radius c0 R ≤ R := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*(c0+1))
    calc 2*(c0+1) * (2 * s.radius c0 R) = 4*(c0+1) * s.radius c0 R := by ring
      _ ≤ s.T * s.radius c0 R := Nat.mul_le_mul_right _ hroom
      _ ≤ _ := s.mul_radius_le c0 R hR
  have hcover : R ≤ s.M * s.radius c0 R := (Nat.lt_mul_div_succ R s.T_pos).le.trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ c0)))
  refine ⟨Nat.mul_pos (Nat.zero_lt_succ c0) (Nat.zero_lt_succ _), hhalf, hcover,
    fun _ _ _ _ => s.size_bounds hA hAB, s.price_bound hε hR ?_⟩
  simpa only [mul_comm η] using ((div_lt_iff₀ hη).mp hgain).le

/-- .                                                                                   
                                                                                    -/
theorem exists_scale {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (c0 cFan : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ s : ScheduleData A B, ∀ R ≥ s.Rmin, ∃ r, s.AtScale c0 cFan ε η R r := by
  let s := schedule A B c0 cFan ε η
  exact ⟨s, fun R hR => ⟨s.radius c0 R, active hA hAB c0 cFan hε hη R hR⟩⟩

end Erdos1083.MixedSchedule
