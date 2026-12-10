import Submission.RollCore

/-!
# Entropy of full near profiles

Within one target epoch, apart from the joint common-cell profile, a pair of neighboring
charts needs only one lower residue and one upper quotient. The two ends can belong to
different charts. Express the logarithm of the largest target as the logarithm of the
smallest chart top plus the balanced margin and at most two mesh increments.
-/

open Filter Finset
namespace Erdos66.Roll.NearEntropy3
variable (M : Model)

def outer (nMax t s : ℕ) : ℕ := M.L (max t s) * (nMax / M.U (min t s) + 1)

/-- Two consecutive mesh increments account for at most one lower margin. -/
lemma N_le_U_mul_sq (hl : Monotone M.left) (u : ℕ)
    (h0 : Real.log (M.N (u+1)) - Real.log (M.N u) ≤ Real.log (M.L u)/4)
    (h1 : Real.log (M.N (u+2)) - Real.log (M.N (u+1)) ≤ Real.log (M.L (u+1))/4) :
    M.N (u+2) ≤ M.U u * M.L (u+1)^2 := by
  have hlpos : 0 < (M.L u : ℝ) := Nat.cast_pos.mpr (M.L_pos u)
  have hl1pos : 0 < (M.L (u+1):ℝ) := Nat.cast_pos.mpr (M.L_pos _)
  have hup : 0 < (M.U u:ℝ) := Nat.cast_pos.mpr (M.U_pos _)
  have hbase : Real.log (M.N u) = Real.log (M.U u) + Real.log (M.L u) := by
    rw [Model.N, Nat.cast_mul, Real.log_mul hup.ne' hlpos.ne']
  have hls : Real.log (M.L u) ≤ Real.log (M.L (u+1)) :=
    Real.log_le_log hlpos (by exact_mod_cast M.L_mono hl (Nat.le_succ u))
  have hL : 0 ≤ Real.log (M.L (u+1)) := Real.log_nonneg (by exact_mod_cast (M.L_pos (u+1) : 1 ≤ M.L (u+1)))
  have h : Real.log (M.N (u+2)) ≤ Real.log ((M.U u : ℝ) * (M.L (u+1):ℝ)^2) := by
    rw [Real.log_mul hup.ne' (pow_ne_zero _ hl1pos.ne'),Real.log_pow]
    push_cast
    linarith
  have h' := (Real.log_le_log_iff (Nat.cast_pos.mpr (M.N_pos _)) (by positivity)).mp h
  exact_mod_cast h'

/-- Total allowed lower residues times total allowed upper quotients on adjacent slices. -/
lemma outer_le (hl : Monotone M.left) {u t s nMax : ℕ}
    (hmin : u ≤ min t s) (hmax : max t s ≤ u+1) (hn : nMax ≤ M.N (u+2))
    (hL : 2 ≤ M.L (u+1)) (hmesh : M.N (u+2) ≤ M.U u * M.L (u+1)^2) :
    outer M nMax t s ≤ M.L (u+1)^4 := by
  have hdiv : nMax / M.U (min t s) ≤ M.L (u+1)^2 :=
    Nat.div_le_of_le_mul ((hn.trans hmesh).trans (Nat.mul_le_mul_right _ (M.U_mono hmin)))
  have hp : 0 < M.L (u+1)^2 := pow_pos (M.L_pos _) _
  have hstep : M.L (u+1)^2 + 1 ≤ M.L (u+1)^3 := by
    calc
      _ ≤ M.L (u+1)^2 * 2 := by omega
      _ ≤ M.L (u+1)^2 * M.L (u+1) := Nat.mul_le_mul_left _ hL
      _ = _ := (pow_succ _ 2).symm
  calc
    outer M nMax t s ≤ M.L (u+1) * M.L (u+1)^3 :=
      Nat.mul_le_mul (M.L_mono hl hmax) (le_trans (by omega) hstep)
    _ = _ := by ring

/-- Sharp enough for all four ordered slices, using only the schedule's mesh and seed. -/
lemma eventually_outer (hl : Monotone M.left) (hseed : 1 < M.seed)
    (mesh : ∀ᶠ t : ℕ in atTop,
      Real.log (M.N (t+1)) - Real.log (M.N t) ≤ Real.log (M.L t)/4) :
    ∀ᶠ u : ℕ in atTop, ∀ t s nMax, u ≤ min t s → max t s ≤ u+1 → nMax ≤ M.N (u+2) →
      outer M nMax t s ≤ M.L (u+1)^4 := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp mesh
  filter_upwards [eventually_ge_atTop i] with u hu t s nMax h1 h2 h3
  have hL : 2 ≤ M.L (u+1) :=
    hseed.trans_le (show M.seed ≤ M.L (u+1) from M.U_mono (Nat.zero_le _))
  exact outer_le M hl h1 h2 h3 hL (N_le_U_mul_sq M hl u (hi _ hu) (hi _ (by omega)))

/-- The per-ordered-slice case, no product over the four neighboring slices required. -/
lemma profile_card_at {v t s nMax size micro : ℕ}
    (houter : outer M nMax t s ≤ M.L v ^ 4)
    (hsmall : Real.log micro ≤ Real.log (M.L v))
    (hcard : size ≤ M.L (max t s) * (nMax / M.U (min t s)+1) * micro) :
    (size:ℝ) ≤ Real.exp (16 * Real.log (M.L v)) := by
  have hm : micro ≤ M.L v := by
    by_cases h : micro = 0
    · omega
    · exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
        (Nat.cast_pos.mpr (M.L_pos _))).mp hsmall
  have hsz : size ≤ M.L v ^ 16 := calc
    _ ≤ outer M nMax t s * micro := hcard
    _ ≤ M.L v ^ 4 * M.L v := Nat.mul_le_mul houter hm
    _ = M.L v ^ 5 := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (M.L_pos _) (by decide)
  have he : Real.exp (16*Real.log (M.L v)) = (M.L v : ℝ)^16 := by
    change Real.exp ((16:ℕ)*Real.log (M.L v)) = _
    rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (M.L_pos _))]
  rw [he]
  exact_mod_cast hsz

/-- Convert the micro-logarithm from the uniform stage entropy estimate to the actual margin. -/
lemma micro_le_of_bounds {v : ℕ} (d : ℕ) {micro : ℕ}
    (hmicro : Real.log micro ≤ Real.log (M.N v) / (200*((d:ℝ)+2)^10))
    (hmargin : Real.log (M.N v) / (256*((d:ℝ)+2)^2) ≤ Real.log (M.L v)) :
    Real.log micro ≤ Real.log (M.L v) := by
  have hd : 2 ≤ (d:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hden : 256*((d:ℝ)+2)^2 ≤ 200*((d:ℝ)+2)^10 := by
    have hw : (2:ℝ)^8 ≤ ((d:ℝ)+2)^8 := pow_le_pow_left₀ (by positivity) hd _
    rw [show (10:ℕ)=2+8 by decide,pow_add]
    nlinarith [mul_nonneg (show 0 ≤ ((d:ℝ)+2)^8 - 2^8 by linarith) (sq_nonneg ((d:ℝ)+2))]
  exact hmicro.trans ((div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity) hden).trans hmargin)

/-- A single uniform numerical implication over an epoch, all sub-intervals and both orders.
The local-stage micro-log estimate can be provided independently of the mesh argument. -/
theorem eventually_profile_card (hl : Monotone M.left) (hseed : 1 < M.seed)
    (mesh : ∀ᶠ t : ℕ in atTop,
      Real.log (M.N (t+1)) - Real.log (M.N t) ≤ Real.log (M.L t)/4)
    (d : ℕ→ℕ) (hmargin : ∀ᶠ v : ℕ in atTop,
      Real.log (M.N v) / (256*((d v:ℝ)+2)^2) ≤ Real.log (M.L v)) :
    ∀ᶠ v : ℕ in atTop, ∀ t s nMax size micro : ℕ, v-1 ≤ min t s → max t s ≤ v → nMax ≤ M.N (v+1) →
      Real.log micro ≤ Real.log (M.N v) / (200*((d v:ℝ)+2)^10) →
      size ≤ M.L (max t s) * (nMax / M.U (min t s)+1) * micro →
      (size:ℝ) ≤ Real.exp (16 * Real.log (M.L v)) := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp (eventually_outer M hl hseed mesh)
  filter_upwards [eventually_ge_atTop (i+1), hmargin] with v hv hm t s nMax size micro hmin hmax hn hs hc
  have h := hi (v-1) (by omega)
  have : v-1+1 = v := by omega
  have hh : v-1+2 = v+1 := by omega
  rw [this,hh] at h
  exact profile_card_at M (h t s nMax hmin hmax hn) (micro_le_of_bounds M _ hs hm) hc

end Erdos66.Roll.NearEntropy3
