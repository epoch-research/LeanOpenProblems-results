import Submission.Proof.W31.Paths
import Submission.Proof.W31.SupportBase
import Submission.Proof.W31.Barrier

/-!
# Upper bound for the number of passed paths

Use the full smooth-support bound on the base of a *fixed* slab, the elementary
endpoint count at tiny endpoints, and only the upper half of transport elsewhere.
The unscaled slack absorbs one before the multiplier is chosen. In particular
the base multiplier is allowed to depend on the chosen slab scale.

For the final cardinality estimate even global boundedness of the profile is
unnecessary. Enlarging both the level and the endpoint to `⌈s.E⌉₊` preserves
all passed paths, and the enlarged root has parameter exactly one.
-/

namespace Pass31

open Finset Real

/-- Each node is counted once, including the empty path. -/
theorem paths_card_eq_transfer_add_one (s : State) :
    (s.paths.card : ℝ) = s.transfer (fun v ↦ (v.paths.card : ℝ)) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, State.transfer, add_comm] using
    congrArg (fun n : ℕ ↦ (n : ℝ)) (paths_card s)

/-- Elementary bound, valid in particular below the endpoint onset for quadrature. -/
theorem paths_card_le_two_pow {s : State} (hs : s.Good) :
    (s.paths.card : ℝ) ≤ (2 : ℝ)^s.w := by
  refine (tiny_support_bounds (W0 := s.w+1) (F := fun v ↦ (v.paths.card : ℝ)) ?_
    s hs (Nat.lt_succ_self _)).2
  intro v _ _
  have h := paths_card_eq_transfer_add_one v
  exact ⟨by linarith only [h], h.le⟩

/-- No multiplicities are lost when the ordinary integers in the smooth support
are used to count paths: `card_pathProducts` identifies the two cardinalities. -/
theorem pathProducts_subset_smoothCountSet {s : State} (hs : s.Good) :
    s.pathProducts ⊆ s.smoothCountSet s.E := by
  have hE : 1 ≤ s.E := (show (1 : ℝ) ≤ s.w by exact_mod_cast one_le_two.trans hs.1).trans hs.2
  intro n hn
  obtain ⟨hn₀, hpass⟩ := mem_pathProducts.mp hn
  refine mem_smoothCountSet.mpr ⟨?_, ?_, ?_⟩
  · simpa [Nat.prod_primeFactorsList hn₀] using hpass.prod_le hE
  · simpa [Nat.prod_primeFactorsList hn₀] using hpass.squarefree_prod
  · intro p hp hpn
    exact hpass.lt_w p (List.mem_reverse.mpr ((Nat.mem_primeFactorsList_iff_dvd hn₀ hp).mpr hpn))

theorem exists_paths_card_smooth_bound : ∃ M > (0 : ℝ), ∀ {s : State}, s.Good →
    (s.paths.card : ℝ) ≤ M * s.E * b s.param := by
  obtain ⟨M, hM, h⟩ := exists_smoothCountSet_full_bound
  refine ⟨M, hM, fun {s} hs ↦ ?_⟩
  rw [← card_pathProducts]
  exact (Nat.cast_le.mpr (card_le_card (pathProducts_subset_smoothCountSet hs))).trans (h hs)

variable {H J : Bool → ℝ → ℝ} {C c E0 K0 : ℝ} {W0 : ℕ}

/-- First choose the transport and tiny-endpoint onsets with *unit* multiplier.
Only after `t` is fixed choose `d ≥ 1`. The upper estimate then propagates,
without losses per generation. Neither a lower barrier nor a tail bound is used. -/
theorem QBounds.exists_paths_card_upper_barrier (q : QBounds H J C c E0 W0)
    (law : ProfileLaw H J K0) (hc : 0 < c) (A : ℝ) (hA : 0 < A) (hK : 4*K0 ≤ A) :
    ∃ T ≥ (1 : ℝ), ∀ t ≥ T, ∃ d ≥ (1 : ℝ), ∀ s : State, s.Good →
      A*t/2 ≤ s.ell → (s.paths.card : ℝ) ≤ d * barrier H J (-t) s := by
  obtain ⟨M, hM, hsupport⟩ := exists_paths_card_smooth_bound
  obtain ⟨T₁, hT₁, htrans⟩ := q.transport_above_slab hc hA 1
  obtain ⟨L, hL⟩ := exists_poly_floor_gt floorCoeff_pos ((2 : ℝ)^W0)
  obtain ⟨T₂, _, hlev⟩ := exists_moving_onset hA 1 L
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left ..), fun t ht ↦ ?_⟩
  have ht₁ := hT₁.trans ((le_max_left ..).trans ht)
  have ht₀ := zero_le_one.trans ht₁
  have hLt := (hlev t ((le_max_right ..).trans ht)).2
  let d := max 1 (M*A^3*t^2)
  have hd : 1 ≤ d := le_max_left ..
  have hd₀ := zero_le_one.trans hd
  refine ⟨d, hd, ?_⟩
  apply slab_induction (A*t) (P := fun s ↦ (s.paths.card : ℝ) ≤ d * barrier H J (-t) s)
  · intro s hs hlo hhi
    have he := Good.E_pos hs
    have hl := Good.ell_pos hs
    have hb := b_pos_of_one_le (Good.one_le_param hs)
    have hK' := mul_le_mul_of_nonneg_right (by linarith only [hK, law.K_nonneg] : K0 ≤ A/2) ht₀
    have hfloor := law.upper_b hs (by linarith only [hK', hlo] : K0*t ≤ s.ell)
    calc
      _ ≤ M*s.E*b s.param := hsupport hs
      _ = M*s.E*b s.param * s.ell^3 / s.ell^3 := (mul_div_cancel_right₀ _ (pow_ne_zero _ hl.ne')).symm
      _ ≤ M*s.E*b s.param * (A*t)^3 / s.ell^3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hhi 3) (by positivity)) (by positivity)
      _ = (M*A^3*t^2) * (t*s.E*b s.param / s.ell^3) := by ring
      _ ≤ d * (t*s.E*b s.param / s.ell^3) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor hd₀
  · intro s hs hhi ih
    by_cases hw : W0 ≤ s.w
    · obtain ⟨hslack, _, hdefect⟩ := htrans t ((le_max_left ..).trans ht) s hs hhi.le hw
      have hunit : 1 ≤ barrier H J (-t) s - s.transfer (barrier H J (-t)) := hslack.le.trans hdefect
      have hkids : s.transfer (fun v ↦ (v.paths.card : ℝ)) ≤ d * s.transfer (barrier H J (-t)) := by
        rw [State.mul_transfer]; exact s.transfer_mono_on_kids ih
      calc
        _ = s.transfer (fun v ↦ (v.paths.card : ℝ)) + 1 := paths_card_eq_transfer_add_one s
        _ ≤ d * s.transfer (barrier H J (-t)) + d*1 := add_le_add hkids (by simpa using hd)
        _ = d * (s.transfer (barrier H J (-t)) + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hunit]) hd₀
    · have h2Kt := (mul_le_mul_of_nonneg_right
          (by linarith only [hK, law.K_nonneg] : 2*K0 ≤ A) ht₀).trans hhi.le
      have htiny : (2 : ℝ)^W0 ≤ barrier H J (-t) s :=
        (hL s hs (hLt.trans hhi.le) t ht₁).le.trans (law.upper_floor hs ht₀ h2Kt)
      calc
        _ ≤ (2 : ℝ)^s.w := paths_card_le_two_pow hs
        _ ≤ (2 : ℝ)^W0 := pow_le_pow_right₀ (by norm_num) (le_of_not_ge hw)
        _ ≤ barrier H J (-t) s := htiny
        _ ≤ _ := le_mul_of_one_le_left ((by positivity : 0 ≤ (2 : ℝ)^W0).trans htiny) hd

/-- If `H` is bounded at the root, the bracket in the upper barrier is bounded
by that same bound plus one whenever `t ≤ ell`. No upper bound on `J` is needed. -/
theorem ProfileLaw.upper_le_of_H_le (law : ProfileLaw H J K0) {B t : ℝ} {s : State}
    (hs : s.Good) (ht : 0 ≤ t) (htl : t ≤ s.ell) (hH : H s.σ s.param ≤ B) :
    barrier H J (-t) s ≤ (B+1) * (s.E/s.ell^2) := by
  have hl := Good.ell_pos hs
  have hu := Good.one_le_param hs
  have hj : -J s.σ s.param ≤ 1 := by
    rw [law.J_eq _ _ hu]
    linarith only [mul_nonneg law.K_nonneg (law.H_nonneg s.σ _ hu), b_le_one_of_one_le hu]
  have hpert := mul_le_mul_of_nonneg_left hj (div_nonneg ht hl.le)
  rw [mul_one] at hpert
  rw [barrier, mul_comm (B+1)]
  apply mul_le_mul_of_nonneg_left _ (Good.scale_pos hs).le
  rw [show -t / s.ell * J s.σ s.param = t / s.ell * (-J s.σ s.param) by ring]
  exact add_le_add hH (hpert.trans ((div_le_one hl).mpr htl))

/-- Enlarging both cutoffs preserves passage; every test in a fixed path has the
same phase as before. This also handles paths with no edges. -/
theorem Passes.mono {s r : State} {ps : List ℕ} (h : Passes s ps)
    (he : s.E ≤ r.E) (hw : s.w ≤ r.w) (hσ : s.σ = r.σ) : Passes r ps := by
  induction ps generalizing s r with
  | nil => exact passes_nil _
  | cons p ps ih =>
    obtain ⟨hk, htail⟩ := passes_cons.mp h
    obtain ⟨hpw, hp, hpE⟩ := mem_kids.mp hk
    refine ⟨mem_kids.mpr ⟨hpw.trans_le hw, hp, by rw [← hσ]; exact hpE.trans he⟩, ?_⟩
    exact ih htail (div_le_div_of_nonneg_right he (Nat.cast_nonneg p)) le_rfl (congrArg Bool.not hσ)

theorem paths_mono {s r : State} (he : s.E ≤ r.E) (hw : s.w ≤ r.w) (hσ : s.σ = r.σ) :
    s.paths ⊆ r.paths := fun _ hp ↦ mem_paths.mpr ((mem_paths.mp hp).mono he hw hσ)

/-- Global upper for the support count at all sufficiently large energies. There
is no restriction on `param`. The rounding argument needs only the two profile
values at `1`, so in particular no separate compact bound or rapid tail is needed. -/
theorem QBounds.exists_paths_card_upper (q : QBounds H J C c E0 W0)
    (law : ProfileLaw H J K0) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∃ X ≥ (1 : ℝ), ∀ s : State, s.Good → X ≤ s.E →
      (s.paths.card : ℝ) ≤ B*s.E/s.ell^2 := by
  let A := 4*K0+2
  have hA₂ : 2 ≤ A := by dsimp [A]; linarith only [law.K_nonneg]
  have hA := zero_lt_two.trans_le hA₂
  obtain ⟨t, ht, run⟩ := q.exists_paths_card_upper_barrier law hc A hA (by dsimp [A]; linarith)
  obtain ⟨d, hd, hbound⟩ := run t le_rfl
  let B := max (H false 1) (H true 1)
  have hB : 0 ≤ B := (law.H_nonneg false 1 le_rfl).trans (le_max_left ..)
  have hd₀ := zero_lt_one.trans_le hd
  have ht₀ := zero_lt_one.trans_le ht
  have hfloor : t ≤ A*t/2 := by linarith only [mul_le_mul_of_nonneg_right hA₂ ht₀.le]
  refine ⟨2*d*(B+1), by positivity, exp (A*t/2), one_le_exp (ht₀.le.trans hfloor), ?_⟩
  intro s hs hX
  let n := ⌈s.E⌉₊
  let r : State := ⟨n, n, s.σ⟩
  have hn : s.E ≤ (n : ℝ) := Nat.le_ceil _
  have hw : s.w ≤ n := Nat.cast_le.mp (hs.2.trans hn)
  have hr : r.Good := ⟨hs.1.trans hw, le_rfl⟩
  have hl : s.ell ≤ r.ell := log_le_log (Good.E_pos hs) hn
  have hlev : A*t/2 ≤ r.ell := ((le_log_iff_exp_le (Good.E_pos hs)).mpr hX).trans hl
  have hp : r.param = 1 := div_self (Good.ell_pos hr).ne'
  have hHr : H r.σ r.param ≤ B := by rw [hp]; cases r.σ <;> first | exact le_max_left .. | exact le_max_right ..
  have he₁ : 1 ≤ s.E := (show (1 : ℝ) ≤ s.w by exact_mod_cast one_le_two.trans hs.1).trans hs.2
  have he₂ : r.E ≤ 2*s.E := by
    change (⌈s.E⌉₊ : ℝ) ≤ 2*s.E
    linarith only [Nat.ceil_lt_add_one (Good.E_pos hs).le, he₁]
  have hscale : r.E/r.ell^2 ≤ 2*s.E/s.ell^2 :=
    (div_le_div_of_nonneg_left (Good.E_pos hr).le (pow_pos (Good.ell_pos hs) 2)
      (pow_le_pow_left₀ (Good.ell_pos hs).le hl 2)).trans (div_le_div_of_nonneg_right he₂ (sq_nonneg _))
  calc
    (s.paths.card : ℝ) ≤ (r.paths.card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (paths_mono (r := r) hn hw rfl))
    _ ≤ d * barrier H J (-t) r := hbound r hr hlev
    _ ≤ d * ((B+1) * (r.E/r.ell^2)) := mul_le_mul_of_nonneg_left
      (law.upper_le_of_H_le hr ht₀.le (hfloor.trans hlev) hHr) hd₀.le
    _ ≤ d * ((B+1) * (2*s.E/s.ell^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hscale (by positivity)) hd₀.le
    _ = _ := by ring

end Pass31
