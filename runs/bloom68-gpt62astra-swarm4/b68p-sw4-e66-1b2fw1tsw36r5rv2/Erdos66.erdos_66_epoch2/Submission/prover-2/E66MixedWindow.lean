import Submission.E66MixedClip
import Submission.E66Window

/-! # One-sided transport of mixed exceptional mass on clipped windows

Rescale the bad mask, not the endpoint weights. A one-sided `C*q` bound on the
*intersection* with each coarse block already bounds the entire weighted sum,
including the two ends, with a common factor `C`. In particular, no supremum
of the unaveraged normalized masks on either boundary fragment is needed.
-/

noncomputable section
namespace E66MixedBad
open E66Layout E66Window E66Weight Finset Real

/-- The one-sided counterpart of `E66Window.estimate_counted`. Valid also for
`C=0`, empty intervals and zero weights; `cuts.card` is at most two. -/
theorem one_sided_window {q lo hi : ℕ} {W u : ℕ → ℝ} {C γ m : ℝ} (hq : 0<q) (hC : 0≤C)
    (hγ : 0≤γ) (hm : 0 ≤ m) (hW : ∀ a ∈ Ico lo hi, 0≤W a) (hu : ∀ a ∈ Ico lo hi, 0≤u a)
    (upper : ∀ k, ∑ a ∈ Ico lo hi ∩ block q k, W a ≤ q*C)
    (stable : StableOn q lo hi γ u) (edge : EdgeBound q lo hi u m) :
    ∑ a ∈ Ico lo hi, W a * u a ≤ C * ((1+γ)*(∑ a ∈ Ico lo hi, u a) + (cuts q lo hi).card*q*m) := by
  rcases hC.eq_or_lt with rfl|hC
  · have hz (a : ℕ) (ha : a ∈ Ico lo hi) : W a = 0 := by
      have hh := single_le_sum (s := Ico lo hi ∩ block q (a/q)) (f := W) (fun j hj ↦ hW j (mem_inter.mp hj).1)
        (mem_inter.mpr ⟨ha,(mem_block_iff hq).2 rfl⟩)
      exact le_antisymm (hh.trans (by simpa using upper (a/q))) (hW a ha)
    simpa only [zero_mul] using (sum_eq_zero (fun a ha ↦ by rw [hz a ha,zero_mul]) : (∑ a ∈ Ico lo hi, W a*u a)=0).le
  let c := C/2
  have hc : 0<c := half_pos hC
  have hw (a : ℕ) (ha : a ∈ Ico lo hi) : 0≤W a /c := div_nonneg (hW a ha) hc.le
  have massOn : MassOn q lo hi 1 (fun a ↦ W a /c) := by
    refine ⟨fun k h ↦ ?_,fun k ↦ ?_⟩
    · simpa only [sub_self,zero_mul] using sum_nonneg (fun a ha ↦ hw a (h ha))
    · rw [←sum_div]; apply (div_le_iff₀ hc).2; exact (upper k).trans_eq (by dsimp [c]; ring)
  have hh := (le_abs_self _).trans (estimate_counted hq zero_le_one hγ hm hw hu massOn stable edge)
  simp only [div_mul_eq_mul_div,←sum_div] at hh
  have H : (∑ a ∈ Ico lo hi, W a*u a) / c ≤ (2+2*γ)*(∑ a ∈ Ico lo hi, u a) + (cuts q lo hi).card*(2*q*m) := by
    linarith only [hh]
  exact ((div_le_iff₀ hc).mp H).trans_eq (by dsimp [c]; ring)

variable {P : SitePlan} {L : Layout} {s t M n lo hi H k : ℕ}

/-- Include the right-hand coarse quotient menu in the uniform block price. -/
def budget (P : SitePlan) (L : Layout) (M : ℕ) (B G : Flags L) := overhead L * (B.cost P M + 2*G.cost P M)

theorem budget_nonneg (B G : Flags L) : 0≤budget P L M B G := by
  unfold budget overhead Flags.cost repCost padCost; positivity

/-- Arbitrary stable real weights on the enclosing interval, an arbitrary subset
`A` of bad sites inside it, and literal repeat/pad/tag flags on either end. -/
theorem weighted_window_le (g : Geometry P L s t M) (hu : Units P s t M n) (B G : Flags L)
    (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M) (A : Finset ℕ) (sub : A ⊆ Ico lo hi)
    (below : ∀ a ∈ A, a ≤ n) (hit : ∀ a ∈ A, B.Hit P M a ∨ G.Hit P M (n-a))
    (w : ℕ → ℝ) {γ m : ℝ} (hγ : 0≤γ) (hm : 0 ≤ m) (hw : ∀ a ∈ Ico lo hi, 0≤w a)
    (stable : StableOn L.period lo hi γ w) (edge : EdgeBound L.period lo hi w m) :
    ∑ a ∈ A, (normalized P s a * normalized P t (n-a))*w a ≤ budget P L M B G *
      ((1+γ)*(∑ a ∈ Ico lo hi, w a) + (cuts L.period lo hi).card*L.period*m) := by
  classical
  let f a := normalized P s a * normalized P t (n-a)
  let W a := if a ∈ A then f a else 0
  have hW (a : ℕ) : 0 ≤ W a := by
    dsimp only [W]; split_ifs; exacts [mul_nonneg (normalized_nonneg ..) (normalized_nonneg ..),le_refl _]
  have upper (j : ℕ) : ∑ a ∈ Ico lo hi ∩ block L.period j, W a ≤ L.period*budget P L M B G := by
    dsimp only [W]; rw [sum_ite_mem]
    exact (block_normalized_le g hu B G hB hG _ (fun a ha ↦ below a (mem_inter.mp ha).2)
      (fun _ ha ↦ (mem_block_iff L.period_pos).mp (mem_inter.mp (mem_inter.mp ha).1).2)
      (fun a ha ↦ hit a (mem_inter.mp ha).2)).trans_eq (by unfold budget; ring)
  have hh := one_sided_window L.period_pos (budget_nonneg ..) hγ hm (fun a _ ↦ hW a) hw upper stable edge
  simpa only [W,ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr sub] using hh

/-- In a buffered interval the exact analytic weight costs at most `2π+2` in
units of `logShift n`. Even on cut blocks the entire charge is multiplied by the
exceptional budget. Any smaller weight (in particular both rounded biases) works. -/
theorem model_window_le (g : Geometry P L s t M) (hu : Units P s t M n) (B G : Flags L)
    (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M) (A : Finset ℕ) (sub : A ⊆ Ico lo hi)
    (hlo : H≤lo) (hhi : hi+H≤n+1) (buf : L.period≤H+1)
    (hit : ∀ a ∈ A, B.Hit P M a ∨ G.Hit P M (n-a)) (v : ℕ → ℝ)
    (hv : ∀ a ∈ A, v a ≤ w a * w (n-a)) :
    ∑ a ∈ A, (normalized P s a * normalized P t (n-a))*v a ≤ budget P L M B G * ((2*π+2)*logShift n) := by
  have hC := budget_nonneg (P := P) (M := M) B G
  obtain rfl|⟨a,ha⟩ := A.eq_empty_or_nonempty
  · simp only [sum_empty]; positivity [logShift_pos n,pi_pos]
  have inside (a : ℕ) (ha : a ∈ Ico lo hi) : a≤n ∧ H≤a ∧ H≤n-a := by have := mem_Ico.mp ha; omega
  let u (a : ℕ) := w a * w (n-a)
  have hn (a : ℕ) : 0≤u a := mul_nonneg (w_pos _).le (w_pos _).le
  have hid : UpTo 0 id := by simp [UpTo]
  have hs : StableOn L.period lo hi (rel L.period H) u := by
    change StableOn L.period lo hi (rel L.period H) (pairWeight n id id)
    simpa only [Nat.add_zero] using pairWeight_stable (q := L.period) hlo hhi hid hid
  have he : EdgeBound L.period lo hi u (edgeScale n H) := fun a ha _ ↦
    w_mul_le_edgeScale (inside a ha).1 (inside a ha).2.1 (inside a ha).2.2
  have h := weighted_window_le g hu B G hB hG A sub (fun a ha ↦ (inside a (sub ha)).1) hit u
    (rel_nonneg ..) (edgeScale_nonneg ..) (fun a _ ↦ hn a) hs he
  have hS : ∑ a ∈ Ico lo hi, u a ≤ π*logShift n := sum_model_le (by omega)
  have hR : rel L.period H ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast buf)
  have hcut : ((cuts L.period lo hi).card : ℝ) ≤ 2 := by exact_mod_cast (card_cuts_le_two L.period_pos)
  have hq : (L.period:ℝ) ≤ √(((H:ℝ)+1)*((n-H:ℕ)+1:ℝ)) := by
    apply le_trans (by exact_mod_cast buf : (L.period:ℝ) ≤ (H:ℝ)+1)
    apply le_sqrt_of_sq_le; rw [sq]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h' := inside a (sub ha); exact_mod_cast (show H+1≤n-H+1 by omega)
  have hqe : (L.period:ℝ)*edgeScale n H ≤ logShift n := by
    unfold edgeScale; rw [mul_div_left_comm]
    exact mul_le_of_le_one_right (logShift_pos _).le ((div_le_one (by positivity)).2 hq)
  calc
    _ ≤ ∑ a ∈ A, (normalized P s a * normalized P t (n-a))*u a :=
      sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hv a ha) (mul_nonneg (normalized_nonneg ..) (normalized_nonneg ..))
    _ ≤ _ := h
    _ ≤ budget P L M B G * (2*(π*logShift n) + 2*logShift n) := by
      apply mul_le_mul_of_nonneg_left _ hC; apply add_le_add
      · exact mul_le_mul (by linarith only [hR]) hS (sum_nonneg (fun a _ ↦ hn a)) (by norm_num)
      · rw [mul_assoc]; exact mul_le_mul hcut hqe (mul_nonneg (Nat.cast_nonneg _) (edgeScale_nonneg ..)) (by norm_num)
    _ = _ := by ring

theorem logShift_le_band (hn : n < 2^(k+1)) : logShift n ≤ (k:ℝ)+2 := by
  have hh : n+2 ≤ 2^(k+2) := by rw [pow_succ]; have := Nat.two_pow_pos (k+1); omega
  have h := log_le_log (by positivity : 0<(n:ℝ)+2) (by exact_mod_cast hh : (n:ℝ)+2 ≤ (2:ℝ)^(k+2))
  rw [log_pow] at h; push_cast at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)) (show 0≤(k:ℝ)+2 by positivity)])

end E66MixedBad
