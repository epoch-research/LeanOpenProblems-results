import Submission.ShiftBound

/-! Power saving for the energy of the samples used in the shift identity. -/
namespace Erdos431
open Finset Real Filter
noncomputable section
variable {A B : Set ℕ} {k r P m : ℕ} {U V : Finset ℕ}

/-- A sample of the opposite summand at a shorter, independently chosen scale. -/
structure Sample (A : Set ℕ) (P r : ℕ) (V : Finset ℕ) : Prop where
  bound : ∀ v ∈ V, v ≤ P^2
  size : P ≤ r * #V
  avoids : ∀ a ∈ A, ∀ v ∈ V, ∀ p ∈ P.primesLE, ¬p ∣ a + v
  energy : halfEnergy V (P^2) * r^8 ≤ 2*P*#V^2

private theorem big_of_prod {u v : ℕ} {c C : ℝ} (hr : 1 ≤ r) (hP : 0 < P)
    (hc : 0 < c) (h : c * (P:ℝ)^2 ≤ (u:ℝ) * v * log r)
    (hu : (u:ℝ) ≤ C * P) (ht : C * log r ≤ c * r) : P ≤ r*v := by
  have hn : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have he : c * P * P ≤ c * P * ((r:ℝ) * v) := calc
    _ = c * (P:ℝ)^2 := by ring
    _ ≤ _ := h
    _ ≤ C * P * v * log r := by gcongr
    _ = C * log r * (P * (v:ℝ)) := by ring
    _ ≤ c * r * (P * (v:ℝ)) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left he (mul_pos hc hp)

theorem Decomposition.samples (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite)
    (hm : 1000000 ≤ m) :
    ∀ᶠ r : ℕ in atTop, ∃ V : Finset ℕ, Sample A (r^((m+4)*2)) r V := by
  obtain ⟨C,hC,hu⟩ := h.uniform hA hB
  obtain ⟨D,hD,hv⟩ := h.symm.uniform hB hA
  let c := log 2 / (16 * ((m:ℝ)+4))
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  have ho := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.def (div_pos hc hC))
  have ho2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.def (div_pos hc hD))
  obtain ⟨x,hx⟩ := eventually_atTop.mp (h.rectangles hA hB)
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_gt_atTop 1)
  filter_upwards [ho,ho2,hlog,eventually_ge_atTop x,eventually_ge_atTop 1,eventually_ge_atTop k]
    with r hr hr2 hl hrx hr1 hrk
  let t := r^(m+4)
  let P := t^2
  let Q := r^(m*2)
  have ht : r ≤ t := Nat.le_self_pow (by omega) _
  have hP : r ≤ P := ht.trans (Nat.le_self_pow (by decide) _)
  have hp : 0 < P := hr1.trans hP
  have hq : 0 < Q := pow_pos hr1 _
  have he : Q * r^8 = P := by unfold P t Q; rw [← pow_add,← pow_mul]; congr 1; omega
  have hqp : Q ≤ P := by rw [← he]; exact Nat.le_mul_of_pos_right _ (pow_pos hr1 _)
  have hx' : t^4 = P^2 := pow_mul t 2 2
  obtain ⟨U,V,hrect,hU,hV⟩ := hx t (hrx.trans ht)
  have ht' : (r:ℝ) ≥ 1 := by exact_mod_cast hr1
  change 1 < log (r:ℝ) at hl
  have hsize : c * (P:ℝ)^2 ≤ (#U:ℝ) * #V * log r := by
    have hs := hrect.size
    have htt : log t = ((m:ℝ)+4) * log r := by unfold t; rw [Nat.cast_pow,log_pow]; push_cast; rfl
    rw [htt,← Nat.cast_pow,hx',Nat.cast_pow] at hs
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+4 by positivity)
    unfold c; field_simp; linarith only [hs]
  have hmax (W : Finset ℕ) (hw : ∀ w ∈ W, w ∈ A ∧ w ≤ t^4) : (#W:ℝ) ≤ C * P := by
    have hu' := hu 0 (P^2) (pow_pos hp _) W fun w h ↦ ⟨(hw w h).1,by omega,by
      rw [zero_add,← hx']; exact (hw w h).2⟩
    simpa [sqrt_sq (Nat.cast_nonneg P)] using hu'
  change ‖log (r:ℝ)‖ ≤ c / C * ‖(r:ℝ)‖ at hr
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (r:ℝ)),Real.norm_of_nonneg (Nat.cast_nonneg _)] at hr
  have htl : C * log (r:ℝ) ≤ c * r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hC] at hr; linarith only [hr]
  have hsV : P ≤ r * #V := big_of_prod hr1 hp hc hsize
    (hmax U fun u hu ↦ ⟨hU u hu,(hrect.left u hu).2⟩) htl
  have hmax' : Q ≤ #U := by
    have hv' := hv 0 (P^2) (pow_pos hp _) V fun w hw ↦ ⟨hV w hw,by omega,by
      rw [zero_add,← hx']; exact (hrect.right w hw).2⟩
    have hmaxV : (#V:ℝ) ≤ D * P := by simpa [sqrt_sq (Nat.cast_nonneg P)] using hv'
    change ‖log (r:ℝ)‖ ≤ c / D * ‖(r:ℝ)‖ at hr2
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (r:ℝ)),Real.norm_of_nonneg (Nat.cast_nonneg _),
      div_mul_eq_mul_div,le_div_iff₀ hD] at hr2
    rw [mul_comm (#U:ℝ)] at hsize
    have hb := big_of_prod hr1 hp hc hsize hmaxV (by linarith only [hr2])
    apply Nat.le_of_mul_le_mul_left _ hr1
    rw [← he] at hb
    exact le_trans ((Nat.mul_le_mul_right Q (Nat.le_self_pow (by decide : 8 ≠ 0) r)).trans
      (mul_comm _ _).le) hb
  rw [pow_mul]
  refine ⟨V,fun v hv ↦ (hrect.right v hv).2.trans_eq hx',hsV,?_,?_⟩
  · intro a ha v hv p hp
    have ht : 2*P < v := (hrect.right v hv).1
    obtain ⟨hg,hp⟩ := Nat.mem_primesLE.mp hp
    change p ≤ P at hg
    exact h.avoid ha (hV v hv) hp.one_lt (by omega) (by omega)
  · have hsep : 60001 * log ((P^2:ℕ):ℝ) + 600000 < 120003 * log Q := by
      unfold P t Q
      simp only [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_add]
      norm_num
      have hm' : 1000000 ≤ (m:ℝ) := by exact_mod_cast hm
      linarith only [hl,mul_le_mul_of_nonneg_right hm' (by linarith : 0 ≤ log r)]
    have hv := h.energy_bound (V := V) (pow_pos hp 2) hq hmax'
      (fun u hu ↦ ⟨hU u hu,(hrect.left u hu).2.trans_eq hx'⟩)
      (fun v hv ↦ ⟨hV v hv,(hrect.right v hv).2.trans_eq hx'⟩)
      (fun u hu v hv ↦ by have ht : 2*P < v := (hrect.right v hv).1; omega) hsep
    refine (Nat.mul_le_mul_right _ hv).trans (le_of_eq ?_)
    change 2 * Q * #V ^ 2 * r ^ 8 = 2 * P * #V ^ 2
    rw [← he]; ring
end
end Erdos431
