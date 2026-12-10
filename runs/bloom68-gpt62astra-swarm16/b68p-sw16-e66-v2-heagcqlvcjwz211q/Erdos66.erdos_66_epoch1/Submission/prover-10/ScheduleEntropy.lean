import Submission.ScheduleEnvelope

/-! # Uniform size of the key-profile net

A descriptor on a shared band has a small power of the radix as its capacity
at each structured digit; the remaining two raw pieces cost only `O(X)` in
logarithmic size, uniformly over all near stage pairs and their orientations.
The result is a *single* real upper bound per target stage, independent of
which subset of its targets is tested, as needed in finite prefix selection.
-/

namespace Erdos66.ScheduleEntropy
open Erdos66.Stream Erdos66.Sliding Finset Filter Topology Real
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Slot `r` has capacity `D r`; only the common active band is compressed. -/
def rowCap (C : Configuration) (D : ℕ → ℕ) (top a b : ℕ) : ℕ :=
  let l := max (C.lo a) (C.lo b)
  let u := min (C.hi a) (C.hi b)
  (top / place C.B u + 1) * place C.B l * ∏ r ∈ Ico l u, D r

theorem rowCap_swap (C : Configuration) (D : ℕ → ℕ) (top a b : ℕ) :
    rowCap C D top a b = rowCap C D top b a := by
  simp only [rowCap,max_comm (C.lo a) _,min_comm (C.hi a) _]

/-- Numeric log-budget for all the row descriptors of one target epoch. -/
def budget (δ : ℕ → ℝ) (J : ℕ) : ℝ :=
  exp (8196 * (2 + 264000*s.X J + δ (s.r J)*s.L J))

theorem budget_pos (δ : ℕ → ℝ) (J : ℕ) : 0 < budget s δ J := exp_pos _

/-- Local scalar profile cost needed from each rank's prime certificate. -/
def SmallSlots (D : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ t R, R ≤ s.r t + 4 → log (D (t+1):ℝ) ≤ δ R * log (s.B t)

/-- Direct adapter for the (stronger) physical prime slot budget, whose
right-hand modulus is only the prime, not the full packed radix. -/
theorem smallSlots_of_prime {D p : ℕ → ℕ} {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hp : ∀ t, p t ≤ s.B t)
    (h : ∀ t R, R ≤ s.r t+4 → ((R:ℝ)+1)^2 * log (D (t+1):ℝ) ≤ δ R * log (p t)) :
    SmallSlots s D δ := by
  intro t R hR
  have hv := h t R hR
  have hprod : 1 ≤ ((R:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  have hl : log (p t) ≤ log (s.B t) := by
    rcases Nat.eq_zero_or_pos (p t) with hz|hz
    · simpa [hz] using (log_natCast_nonneg (s.B t))
    · exact log_le_log (Nat.cast_pos.mpr hz) (Nat.cast_le.mpr (hp t))
  exact (le_mul_of_one_le_left (log_natCast_nonneg _) hprod).trans
    (hv.trans (mul_le_mul_of_nonneg_left hl (hδ _)))

private theorem prod_band_le {D : ℕ → ℕ} {δ : ℕ → ℝ} (hsmall : SmallSlots s D δ)
    (hδ : ∀ k, 0 ≤ δ k) {l u J : ℕ} (hlu : l ≤ u) (hu : u ≤ J)
    (hrank : ∀ t ∈ Ico l u, s.r J ≤ s.r t+4) :
    ((∏ r ∈ Ico (l+1) (u+1), D r : ℕ) : ℝ) ≤ exp (δ (s.r J)*s.L J) := by
  have hh (t : ℕ) (ht : t ∈ Ico l u) : (D (t+1):ℝ) ≤ exp (δ (s.r J)*log (s.B t)) := by
    by_cases hz : D (t+1)=0
    · simpa [hz] using (exp_nonneg (δ (s.r J)*log (s.B t)))
    · exact (log_le_iff_le_exp (by positivity : (0:ℝ)<D (t+1))).1 (hsmall _ _ (hrank _ ht))
  have hsum : ∑ t ∈ Ico l u, log (s.B t) = s.L u - s.L l := by
    simpa only [s.Lstep,add_sub_cancel_left] using sum_Ico_sub s.L hlu
  rw [←prod_Ico_add' D l u 1,Nat.cast_prod]
  calc
    _ ≤ ∏ t ∈ Ico l u, exp (δ (s.r J)*log (s.B t)) := prod_le_prod (fun _ _ => Nat.cast_nonneg _) hh
    _ = exp (δ (s.r J)*(s.L u-s.L l)) := by rw [←exp_sum,←mul_sum,hsum]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [s.Lmono.monotone hu,s.Lpos l]) (hδ _))

private theorem outside_le {top J i j : ℕ} (htop : top ≤ 2*s.Q (J+1))
    (hij : i ≤ j) (hj : j ≤ J) (hJ : J ≤ j+1)
    (hout : s.L (j+1)-s.L (s.hi i)+s.L (s.lo j) ≤ 263000*s.X j) :
    (((top / s.Q (s.hi i) + 1) * s.Q (s.lo j) : ℕ):ℝ) ≤ exp (2+264000*s.X J) := by
  have hq t : 0 < (s.Q t:ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ t))
  have hqle : (s.Q (s.hi i):ℝ) ≤ s.Q (J+1) := Nat.cast_le.mpr (s.Qmono.monotone (le_trans (Nat.sub_le ..) (by omega)))
  have hratio : 1 ≤ (s.Q (J+1):ℝ) / s.Q (s.hi i) := (one_le_div (hq _)).2 hqle
  have htop' : (top:ℝ) ≤ 2*(s.Q (J+1):ℝ) := by exact_mod_cast htop
  have hdiv := (Nat.cast_div_le (α:=ℝ) (m:=top) (n:=s.Q (s.hi i))).trans
    (div_le_div_of_nonneg_right htop' (hq _).le)
  rw [mul_div_assoc] at hdiv
  have hclip : (((top / s.Q (s.hi i)+1 : ℕ):ℝ)) ≤ 3*((s.Q (J+1):ℝ)/s.Q (s.hi i)) := by
    push_cast; linarith only [hdiv,hratio]
  have hdiff : s.L (J+1) ≤ s.L (j+1)+64*s.X J := by
    rw [s.Lstep J]
    exact add_le_add (s.Lmono.monotone hJ) (s.bound J).2
  have hlog3 : log 3 ≤ 2 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h : log 3 + (s.L (J+1)-s.L (s.hi i)) + s.L (s.lo j) ≤ 2+264000*s.X J := by
    linarith only [hlog3,hdiff,hout,s.Xmono hj,s.Xpos J]
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hclip (hq _).le).trans ?_
  have he := exp_le_exp.mpr h
  rw [exp_add,exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<3)] at he
  dsimp only [Chain.L] at he
  rwa [exp_log (hq _),exp_log (hq _),exp_log (hq _)] at he

/-- Uniform bound on one row's capacity for all sufficiently late target
stages, all relevant stage pairs, and every cutoff of the finite model. -/
theorem row_le (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ) {D : ℕ → ℕ} {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hsmall : SmallSlots s D δ) :
    ∀ᶠ J : ℕ in atTop, ∀ i j top : ℕ, s.hi j ≤ i → i ≤ j → j ≤ J → J ≤ j+1 →
      top ≤ 2*s.Q (J+1) →
      (rowCap (s.config S col) D top (i+1) (j+1) : ℝ) ≤ exp (2+264000*s.X J+δ (s.r J)*s.L J) := by
  obtain ⟨M,hM⟩ := (s.near_outside_size.and s.near_band_stable).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (M+1)] with J hJM i j top hnear hij hj hJ htop
  obtain ⟨hout,hstab⟩ := hM j (by omega)
  obtain ⟨hcost,hlu⟩ := hout i hnear hij
  have hrankJ : s.r J ≤ s.r j+1 := (s.rank_mono hJ).trans (s.rank_step j)
  have hu : s.hi i ≤ i := Nat.sub_le ..
  have hprod := prod_band_le s hsmall hδ hlu (hu.trans (hij.trans hj)) (fun t ht => by
    obtain ⟨hl,hhi⟩ := mem_Ico.mp ht
    have ht' := (hstab i hnear hij).1 t ((s.lo_mono hij).trans hl) (by omega)
    omega)
  have hraw := outside_le s htop hij hj hJ hcost
  have hhi : s.hi i ≤ s.hi j := Nat.sub_le_sub_right hij _
  simp only [rowCap,Chain.config,max_eq_right (Nat.succ_le_succ (s.lo_mono hij)),
    min_eq_left (Nat.succ_le_succ hhi),s.place_succ]
  rw [Nat.cast_mul,exp_add]
  exact mul_le_mul hraw hprod (Nat.cast_nonneg _) (exp_nonneg _)

/-- Row membership can be any finite collection of near pairs and their
opposite orientations, not necessarily a canonical full list. -/
def RowSet (J : ℕ) (A : Finset (ℕ×ℕ)) : Prop :=
  ∀ z ∈ A, ∃ i j, s.hi j ≤ i ∧ i ≤ j ∧ j ≤ J ∧ J ≤ j+1 ∧
    (z=(i+1,j+1) ∨ z=(j+1,i+1))

/-- The fixed list used to cover unordered near rows has exactly the
required stage geometry, uniformly in the target. -/
theorem nearList_shape {i j n : ℕ} (h : (i,j) ∈ s.nearList n) :
    s.hi j ≤ i ∧ i ≤ j ∧ j ≤ s.epoch n ∧ s.epoch n ≤ j+1 := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
  rcases mem_product.mp hab with ⟨ha,hb⟩
  simp only [mem_range] at ha hb
  obtain ⟨rfl,rfl⟩ : s.epoch n-a-b=i ∧ s.epoch n-a=j := Prod.ext_iff.mp he
  unfold Chain.hi
  omega

/-- Includes union-with-swapped lists, allowing filters, harmless duplicates,
and arbitrary truncation by the finite request `N`. -/
theorem rowSet_of_nearList {n : ℕ} {A : Finset (ℕ×ℕ)}
    (h : ∀ z ∈ A, ∃ i j, (i,j) ∈ s.nearList n ∧ (z=(i+1,j+1) ∨ z=(j+1,i+1))) :
    RowSet s (s.epoch n) A := by
  intro z hz
  obtain ⟨i,j,hr,he⟩ := h z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := nearList_shape s hr
  exact ⟨i,j,h₁,h₂,h₃,h₄,he⟩

/-- The joint capacity of all the actual near rows is bounded by the stage
budget, also for nets restricted to targets `n ≤ N`. -/
theorem product_le (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ) {D : ℕ → ℕ} {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hsmall : SmallSlots s D δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (A : Finset (ℕ × ℕ)) (top : ℕ), RowSet s J A → A.card ≤ 8196 →
      top ≤ 2*s.Q (J+1) →
      ((∏ z ∈ A, rowCap (s.config S col) D top z.1 z.2 : ℕ):ℝ) ≤ budget s δ J := by
  filter_upwards [row_le s S col hδ hsmall] with J hh A top hA hnum htop
  let v := 2 + 264000*s.X J + δ (s.r J)*s.L J
  have h0 : 0 ≤ v := by dsimp [v]; positivity [s.Lpos J,s.Xpos J,hδ (s.r J)]
  have hv (z : ℕ×ℕ) (hz : z ∈ A) :
      (rowCap (s.config S col) D top z.1 z.2:ℝ) ≤ exp v := by
    obtain ⟨i,j,hi,hij,hj,hJ,rfl|rfl⟩ := hA z hz
    · exact hh _ _ _ hi hij hj hJ htop
    · dsimp only; rw [rowCap_swap]; exact hh _ _ _ hi hij hj hJ htop
  rw [Nat.cast_prod]
  refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) hv).trans ?_
  rw [prod_const,← exp_nat_mul]
  have hnum' : (A.card:ℝ) ≤ 8196 := by exact_mod_cast hnum
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnum' h0)

/-- The raw numerical upper bound (not just the actual restricted net) is
`exp(o(L_J))`. Any constant positive multiple of `L_J` is thus a valid
lower mean denominator for the concentration certificate. -/
theorem budget_limit {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hδ' : Tendsto δ atTop (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun J : ℕ => (log (3*budget s δ J+1)+J+1)/(s.L J/b)) atTop (𝓝 0) := by
  let a (J : ℕ) := 8196 * (2 + 264000*s.X J + δ (s.r J)*s.L J)
  have h0 (J : ℕ) : 0 ≤ a J := by dsimp [a]; positivity [s.Xpos J,s.Lpos J,hδ (s.r J)]
  have ge1 (J : ℕ) : 1 ≤ budget s δ J := one_le_exp (h0 J)
  have hlog (J : ℕ) : log (3*budget s δ J+1) ≤ log 4+a J := by
    have h := ge1 J
    rw [← log_exp (a J),← log_mul (by norm_num : (4:ℝ)≠0) (exp_pos _).ne']
    exact log_le_log (by positivity [budget_pos s δ J]) (by change 3*exp (a J)+1 ≤ 4*exp (a J); change 1 ≤ exp (a J) at h; linarith)
  have hc := s.L_tendsto.const_div_atTop (log 4 + 8196*2 + 1)
  have he := (((hc.add (s.X_div_L.const_mul (8196*264000))).add
    ((hδ'.comp s.rank_tendsto).const_mul 8196)).add s.index_div_L).const_mul b
  simp only [add_zero,mul_zero] at he
  apply squeeze_zero (fun J => div_nonneg (by positivity [log_nonneg (show 1 ≤ 3*budget s δ J+1 by linarith only [ge1 J])])
      (div_nonneg (s.Lpos J).le hb.le)) (fun J => ?_) he
  have hp := s.Lpos J
  have hT := (div_le_div_of_nonneg_right (add_le_add_left (add_le_add_left (hlog J) (J:ℝ)) 1) (div_nonneg hp.le hb.le))
  refine hT.trans_eq ?_
  dsimp [a,Function.comp_def]
  field_simp
  ring

end
end Erdos66.ScheduleEntropy
