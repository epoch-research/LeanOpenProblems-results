import Submission.NearScale

/-! Actual stage slices on an ordered antidiagonal and their kernel weights. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable {S : Ladder P a r F c pad} {A : Geom.Layout} {lag : ℕ}

def Adj (s t : ℕ) : Prop := s ≤ t+1 ∧ t ≤ s+1

def stages (A : Geom.Layout) (n x : ℕ) : ℕ × ℕ := (A.stage x, A.stage (n-x))

def slice (A : Geom.Layout) (s t n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x ↦ stages A n x = (s,t)

@[simp] theorem mem_slice {x s t n : ℕ} : x ∈ slice A s t n ↔
    x ≤ n ∧ A.stage x = s ∧ A.stage (n-x) = t := by
  simp [slice,stages]

/-- Frozen gates (no stage cut): use these for the complete-period counts. -/
def gates (A : Geom.Layout) (s t n x : ℕ) : Prop := A.liveAt s x ∧ A.liveAt t (n-x)

open Classical in
/-- Actual ordered representations in these stages, parametrized by their
first endpoint. The second endpoint is uniquely `n-x`. -/
def reps (A : Geom.Layout) (s t n : ℕ) : Finset ℕ := (slice A s t n).filter (gates A s t n)

@[simp] theorem mem_reps {x s t n : ℕ} : x ∈ reps A s t n ↔
    x ≤ n ∧ A.stage x = s ∧ A.stage (n-x) = t ∧ A.liveAt s x ∧ A.liveAt t (n-x) := by
  classical simp only [reps,mem_filter,mem_slice,gates,and_assoc]

theorem pair_mem_reps_iff {x y s t n : ℕ} : x ∈ reps A s t n ∧ y = n-x ↔
    x+y=n ∧ A.stage x=s ∧ A.stage y=t ∧ A.liveAt s x ∧ A.liveAt t y := by
  rw [mem_reps]; constructor
  · rintro ⟨⟨hx,hs,ht,h₁,h₂⟩,rfl⟩; exact ⟨by omega,hs,ht,h₁,h₂⟩
  · rintro ⟨h,hs,ht,h₁,h₂⟩; have hy : y=n-x := by omega
    exact ⟨⟨by omega,hs,hy ▸ ht,h₁,hy ▸ h₂⟩,hy⟩

/-- Product of selector probabilities, even when the two keys coincide. This
is the independent/product mean, before any diagonal-key correction. -/
def keyWeight (S : Ladder P a r F c pad) (lag : ℕ) (A : Geom.Layout) (n x : ℕ) : ℝ :=
  (S.keyProb lag A (A.key x) : ℝ) * S.keyProb lag A (A.key (n-x))

def smooth (n x : ℕ) : ℝ := Kernel.ρ x * Kernel.ρ (n-x)

theorem keyWeight_nonneg (n x : ℕ) : 0 ≤ keyWeight S lag A n x := mul_nonneg (S.keyProb lag A (A.key x)).property.1 (S.keyProb lag A (A.key (n-x))).property.1

theorem smooth_nonneg (n x : ℕ) : 0 ≤ smooth n x := mul_nonneg (Kernel.rho_nonneg _) (Kernel.rho_nonneg _)

private def startCut (S : Ladder P a r F c pad) (lag s : ℕ) : ℕ := if s=0 then 0 else S.B (s+lag)

private lemma stage_iff (H : S.Aligned lag A) (s x : ℕ) : A.stage x = s ↔
    startCut S lag s ≤ x ∧ x < S.B (s+lag+1) := by
  rw [H.stage_eq,S.occ_eq_iff']; by_cases hs : s=0 <;> simp [startCut,hs]

/-- The stage/antidiagonal cut has just one component, including at stage 0. -/
theorem slice_interval (H : S.Aligned lag A) (s t n : ℕ) :
    ∃ u m : ℕ, slice A s t n = Ico u (u+m) := by
  let u := max (startCut S lag s) (n+1 - S.B (t+lag+1))
  let v := min (S.B (s+lag+1)) (n+1 - startCut S lag t)
  refine ⟨u,v-u,?_⟩; ext x
  rw [mem_slice,stage_iff H,stage_iff H,mem_Ico]; dsimp only [u,v]
  have := S.B_pos (t+lag+1); omega

lemma stage_lower (H : S.Aligned lag A) {s x : ℕ} (hs : 0 < s) (hx : A.stage x=s) :
    S.B (s+lag) ≤ x := by
  simpa only [startCut,if_neg hs.ne'] using ((stage_iff H s x).1 hx).1

lemma anchor_lower (H : S.Aligned lag A) {s x : ℕ} (hs : 0 < s) (hx : A.stage x=s) :
    S.B (s+lag) ≤ S.anchor s x :=
  S.anchor_ge_of_divides (S.B_dvd_B (Nat.le_add_right ..)) (stage_lower H hs hx)

lemma near_lower (H : S.Aligned lag A) (hd : 2 ≤ lag) {j s x : ℕ} (hj : 2 ≤ j)
    (hn : j ≤ s+1) (hx : A.stage x=s) : S.B (j+1) ≤ x :=
  (S.B_strict.monotone (by omega)).trans (stage_lower H (by omega) hx)

/-- Compare a genuine key at `x` to the smooth kernel at *another* point
`y` in the same shell, uniformly when the two points lie within one period. -/
theorem eventually_key_flat (H : S.Aligned lag A) (hd : 2 ≤ lag) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ s x y : ℕ, s ≤ j → j ≤ s+1 → A.stage x=s → A.stage y=s →
      x ≤ y+S.B j → y ≤ x+S.B j →
      (S.boost s:ℝ)*(1-δ)*Kernel.ρ y ≤ S.keyProb lag A (A.key x) ∧
      (S.keyProb lag A (A.key x):ℝ) ≤ (S.boost s:ℝ)*(1+δ)*Kernel.ρ y := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (eventually_no_saturation S)
  filter_upwards [eventually_flat S hδ,eventually_ge_atTop (J+2)] with j hj hjJ s x y hsj hjs hx hy hxy hyx
  have hs : 0 < s := by omega
  have h₁ := anchor_lower H hs hx
  have hb : S.B (j+1) ≤ S.anchor s x := (S.B_strict.monotone (by omega)).trans h₁
  have hbs := S.B_strict.monotone hsj
  have hat := S.lt_anchor_add s x; have hale := S.anchor_le s x
  obtain ⟨hl,hu⟩ := hj y (S.anchor s x) (near_lower H hd (by omega) hjs hy) hb (by omega) (by omega)
  have hcut : ¬ S.anchor s x < S.B lag := not_lt.mpr ((S.B_strict.monotone (by omega)).trans h₁)
  have hcap := hJ s (by omega) (S.anchor s x) ((S.B_strict.monotone (by omega)).trans h₁)
  unfold Geom.Layout.key; rw [hx,S.prob_keyAt H]
  simp only [Ladder.probAt,if_neg hcut,min_eq_right hcap]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (S.boost s) : (0:ℝ) ≤ _)]
  · linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (S.boost s) : (0:ℝ) ≤ _)]

/-- Product of inverse gate densities. -/
def densityInv (S : Ladder P a r F c pad) (s t : ℕ) : ℝ := (S.boost s:ℝ)*S.boost t

theorem eventually_pair_flat (H : S.Aligned lag A) (hd : 2 ≤ lag) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t →
    ∀ x ∈ slice A s t n, ∀ y ∈ slice A s t n, x ≤ y+S.B j → y ≤ x+S.B j →
      densityInv S s t*(1-δ)^2*smooth n y ≤ keyWeight S lag A n x ∧
      keyWeight S lag A n x ≤ densityInv S s t*(1+δ)^2*smooth n y := by
  filter_upwards [eventually_key_flat H hd hδ] with j hj s t n he hst x hx y hy hxy hyx
  obtain ⟨hxs,hxt⟩ := hst; obtain ⟨_,hs,ht⟩ := mem_slice.mp hx; obtain ⟨_,hs',ht'⟩ := mem_slice.mp hy
  obtain ⟨l₁,u₁⟩ := hj s x y (by omega) (by omega) hs hs' hxy hyx
  obtain ⟨l₂,u₂⟩ := hj t (n-x) (n-y) (by omega) (by omega) ht ht' (by omega) (by omega)
  have h₀ := Kernel.rho_nonneg (n-y); have h₀' := Kernel.rho_nonneg y
  have h₁ : 0 ≤ 1-δ := sub_nonneg.mpr hδ'
  unfold densityInv smooth keyWeight
  exact ⟨(le_of_eq (by ring)).trans (mul_le_mul l₁ l₂ (by positivity) (S.keyProb lag A (A.key x)).property.1),
    (mul_le_mul u₁ u₂ (S.keyProb lag A (A.key (n-x))).property.1 (by positivity)).trans_eq (by ring)⟩

/-- Envelope after freezing the larger period `B j`. The incomplete block
therefore costs at most `gap S j * log n` in normalized smooth units. -/
theorem smooth_le_envelope (H : S.Aligned lag A) (hd : 2 ≤ lag) {s t n x : ℕ}
    (hj : 2 ≤ max s t) (hst : Adj s t) (hx : x ∈ slice A s t n) :
    smooth n x ≤ Real.log n / S.B (max s t+1) := by
  let j := max s t; obtain ⟨hs,ht⟩ := hst
  obtain ⟨hxn,hxs,hxt⟩ := mem_slice.mp hx
  have h₁ := near_lower H hd hj (show max s t ≤ s+1 by omega) hxs
  have h₂ := near_lower H hd hj (show max s t ≤ t+1 by omega) hxt
  have hB : 0 < S.B (j+1) := S.B_pos _
  change S.B (j+1) ≤ _ at h₁ h₂
  have hρ (y : ℕ) (h : S.B (j+1) ≤ y) (hle : y+1 ≤ n) : Kernel.ρ y ≤ Real.sqrt (Real.log n / S.B (j+1)) := by
    apply (Kernel.rho_le _).trans <| Real.sqrt_le_sqrt ?_
    gcongr
    · exact_mod_cast hle
    · exact_mod_cast (show S.B (j+1) ≤ y+1 by omega)
  unfold smooth
  exact (mul_le_mul (hρ x h₁ (by omega)) (hρ (n-x) h₂ (by omega)) (Kernel.rho_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)))

end Erdos66.NearMean
