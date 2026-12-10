import FormalConjecturesUtil

/-! Variational construction of the inverse physical-normal rank map of a finite
real line arrangement. No regularity or tie-breaking of its inverse is required. -/
namespace Erdos101.RankPotential

open scoped BigOperators InnerProductSpace Topology
open Set Finset Metric Filter

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The signed height above a hyperplane. -/
def height (n : I → V) (b : I → ℝ) (i : I) (p : V) : ℝ := ⟪n i,p⟫_ℝ-b i

/-- `τ=0` is strict lower rank, `τ=1/2` the center of a crossing tile. -/
noncomputable def weight (τ x : ℝ) : ℝ := if x=0 then τ else if 0<x then 1 else 0
noncomputable def rank (n : I → V) (b : I → ℝ) (τ : ℝ) (p : V) : V :=
  ∑ i, weight τ (height n b i p) • n i
noncomputable def pot (n : I → V) (b : I → ℝ) (p : V) : ℝ := ∑ i, max 0 (height n b i p)
noncomputable def supfun (n : I → V) (d : V) : ℝ := ∑ i, max 0 ⟪n i,d⟫_ℝ
/-- Support-halfspace presentation of the zonogon. -/
def zonogon (n : I → V) : Set V := {z | ∀ d, ⟪z,d⟫_ℝ ≤ supfun n d}

def Supports (n : I → V) (b : I → ℝ) (z p : V) : Prop :=
  ∀ y, pot n b p + ⟪z,y-p⟫_ℝ ≤ pot n b y

lemma supports_mono {n : I → V} {b : I → ℝ} {z₁ z₂ p₁ p₂ : V}
    (h₁ : Supports n b z₁ p₁) (h₂ : Supports n b z₂ p₂) : 0 ≤ ⟪p₁-p₂,z₁-z₂⟫_ℝ := by
  rw [real_inner_comm,inner_sub_left,inner_sub_right,inner_sub_right]
  have h := h₁ p₂
  have h' := h₂ p₁
  rw [inner_sub_right] at h h'
  linarith

private theorem hinge_sub (τ x d : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
    max 0 x + weight τ x * d ≤ max 0 (x+d) := by
  rcases lt_trichotomy x 0 with hn|hz|hp
  · simp [weight,hn.ne,not_lt_of_gt hn,max_eq_left hn.le]
  · subst x
    simp only [weight,max_self,zero_add]
    rcases le_total 0 d with hd|hd
    · simp only [max_eq_right hd]; exact mul_le_of_le_one_left hd hτ.2
    · simp only [max_eq_left hd]; exact mul_nonpos_of_nonneg_of_nonpos hτ.1 hd
  · simp [weight,hp.ne',hp,max_eq_right hp.le]

lemma rank_supports (n : I → V) (b : I → ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (p : V) :
    Supports n b (rank n b τ p) p := by
  intro y
  simp only [rank,pot,sum_inner,real_inner_smul_left,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  convert! hinge_sub τ (height n b i p) ⟪n i,y-p⟫_ℝ hτ using 2
  simp only [height,inner_sub_right]; ring

lemma rank_mem_zonogon (n : I → V) (b : I → ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (p : V) :
    rank n b τ p ∈ zonogon n := by
  intro d
  simp only [rank,supfun,sum_inner,real_inner_smul_left]
  apply Finset.sum_le_sum
  intro i _
  have hw : weight τ (height n b i p) ∈ Icc (0:ℝ) 1 := by unfold weight; split_ifs <;> simp_all
  by_cases h : 0 ≤ ⟪n i,d⟫_ℝ
  · rw [max_eq_right h]; exact mul_le_of_le_one_left h hw.2
  · rw [max_eq_left (le_of_not_ge h)]; exact mul_nonpos_of_nonneg_of_nonpos hw.1 (le_of_not_ge h)

lemma supfun_le (n : I → V) (b : I → ℝ) (p : V) :
    supfun n p ≤ pot n b p + ∑ i, |b i| := by
  unfold supfun pot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold height
  apply max_le
  · positivity
  · linarith [le_max_right 0 (⟪n i,p⟫_ℝ-b i),le_abs_self (b i)]

lemma exists_supports [ProperSpace V] (n : I → V) (b : I → ℝ) {z : V} (hz : z ∈ interior (zonogon n)) :
    ∃ p, Supports n b z p := by
  obtain ⟨r,hr,hrz⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have lower (p : V) : r/2*‖p‖ - ∑ i, |b i| ≤ pot n b p - ⟪z,p⟫_ℝ := by
    by_cases h : p=0
    · subst p; simp only [norm_zero,mul_zero,zero_sub,inner_zero_right,sub_zero]; exact (neg_nonpos_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (b i))).trans (Finset.sum_nonneg fun i _ => le_max_left 0 _)
    let t := (r/2) * ‖p‖⁻¹
    have hn := norm_pos_iff.2 h
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have htn : t*‖p‖=r/2 := by dsimp [t]; field_simp
    have hq : z+t•p ∈ ball z r := by simp [mem_ball,dist_eq_norm,norm_smul,abs_of_nonneg ht,htn]; linarith
    have hs := hrz hq p
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_mul_norm,←mul_assoc,htn] at hs
    linarith [supfun_le n b p]
  have hcont : Continuous (fun p => pot n b p - ⟪z,p⟫_ℝ) := by unfold pot height; fun_prop
  obtain ⟨p,hp⟩ := hcont.exists_forall_le (by
    apply Filter.tendsto_atTop.2
    intro R
    have eh := (tendsto_norm_cocompact_atTop (E:=V)).eventually_ge_atTop ((R+∑ i,|b i|)/(r/2))
    filter_upwards [eh] with y hy
    exact le_trans (by have := (div_le_iff₀ (by positivity : 0<r/2)).1 hy; linarith) (lower y))
  refine ⟨p,fun y => ?_⟩
  rw [inner_sub_right]; linarith [hp y]

/-- A single rank inverse selector. At full-dimensional crossing tiles the choice is unique. -/
noncomputable def invRank (n : I → V) (b : I → ℝ) (z : V) : V := by
  classical
  exact if h : ∃ p, Supports n b z p then h.choose else 0

lemma supports_invRank (n : I → V) (b : I → ℝ) (z : V) (hh : ∃ p, Supports n b z p) :
    Supports n b z (invRank n b z) := by
  unfold invRank
  rw [dif_pos hh]
  exact hh.choose_spec

lemma supports_interior [ProperSpace V] (n : I → V) (b : I → ℝ) {z : V}
    (hz : z ∈ interior (zonogon n)) : Supports n b z (invRank n b z) :=
  supports_invRank _ _ _ (exists_supports n b hz)

/-- Total half-projection supplied by ties at a physical point. -/
noncomputable def surplus (n : I → V) (b : I → ℝ) (p d : V) : ℝ :=
  (1/2:ℝ) * ∑ i, if height n b i p = 0 then |⟪n i,d⟫_ℝ| else 0

def Margin (n : I → V) (b : I → ℝ) (p : V) (c : ℝ) : Prop :=
  ∀ d, c*‖d‖ ≤ surplus n b p d

private lemma hinge_surplus (x h : ℝ) : max 0 x + weight (1/2) x * h +
    (1/2)*(if x=0 then |h| else 0) ≤ max 0 (x+h) := by
  by_cases hx : x=0
  · subst x
    rcases le_total 0 h with hp|hn
    · simp [weight,max_eq_right hp,abs_of_nonneg hp]; linarith
    · simp [weight,max_eq_left hn,abs_of_nonpos hn]
  · simpa [hx] using hinge_sub (1/2) x h (by norm_num)

lemma pot_lower_center (n : I → V) (b : I → ℝ) (p d : V) :
    pot n b p + ⟪rank n b (1/2) p,d⟫_ℝ + surplus n b p d ≤ pot n b (p+d) := by
  simp only [pot,rank,surplus,sum_inner,real_inner_smul_left,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  convert! hinge_surplus (height n b i p) ⟪n i,d⟫_ℝ using 2
  simp only [height,inner_add_right]; ring

lemma supfun_lower_center (n : I → V) (b : I → ℝ) (p d : V) :
    ⟪rank n b (1/2) p,d⟫_ℝ + surplus n b p d ≤ supfun n d := by
  simp only [rank,surplus,supfun,sum_inner,real_inner_smul_left,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases ht : height n b i p = 0
  · simp only [ht,weight,ite_true]
    rcases le_total 0 ⟪n i,d⟫_ℝ with hp|hn
    · simp [max_eq_right hp,abs_of_nonneg hp]; linarith
    · simp [max_eq_left hn,abs_of_nonpos hn]
  · unfold weight; split_ifs <;> simp_all

/-- The ball protected by a transverse tie margin is in the rank-domain interior. -/
lemma ball_mem_interior {n : I → V} {b : I → ℝ} {p : V} {c : ℝ} (hm : Margin n b p c) :
    ball (rank n b (1/2) p) c ⊆ interior (zonogon n) := by
  apply interior_maximal _ isOpen_ball
  intro q hq d
  have hdist : ‖q - rank n b (1/2) p‖ ≤ c := (by simpa [mem_ball,dist_eq_norm] using hq : _ < c).le
  have hh := real_inner_le_norm (q-rank n b (1/2) p) d
  rw [inner_sub_left] at hh
  linarith [supfun_lower_center n b p d, hm d, mul_le_mul_of_nonneg_right hdist (norm_nonneg d)]

lemma unique_on_ball {n : I → V} {b : I → ℝ} {p q z : V} {c : ℝ}
    (hm : Margin n b p c) (hz : z ∈ ball (rank n b (1/2) p) c) (hs : Supports n b z q) :
    q=p := by
  by_contra hqp
  have hnorm : 0< ‖q-p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
  have hdist : ‖z-rank n b (1/2) p‖ < c := by simpa only [mem_ball,dist_eq_norm] using hz
  have hpq := pot_lower_center n b p (q-p)
  rw [add_sub_cancel] at hpq
  have hsq := hs p
  have ht := real_inner_le_norm (z-rank n b (1/2) p) (q-p)
  rw [inner_sub_left] at ht
  rw [show p-q = -(q-p) by abel,inner_neg_right] at hsq
  linarith [hm (q-p),mul_lt_mul_of_pos_right hdist hnorm]

lemma invRank_ball [ProperSpace V] {n : I → V} {b : I → ℝ} {p z : V} {c : ℝ}
    (hm : Margin n b p c) (hz : z ∈ ball (rank n b (1/2) p) c) : invRank n b z = p :=
  unique_on_ball hm hz (supports_interior _ _ (ball_mem_interior hm hz))

lemma disjoint_balls [ProperSpace V] {n : I → V} {b : I → ℝ} {p q : V} {c c' : ℝ}
    (hp : Margin n b p c) (hq : Margin n b q c') (hne : p ≠ q) :
    Disjoint (ball (rank n b (1/2) p) c) (ball (rank n b (1/2) q) c') := by
  exact Set.disjoint_left.2 fun _ hx hy => hne ((invRank_ball hp hx).symm.trans (invRank_ball hq hy))

private noncomputable def branch (x d : ℝ) : ℝ := weight 0 x*d + (if x=0 then max 0 d else 0)

private lemma eventually_hinge (x d : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ),
    max 0 (x+t*d) = max 0 x + t*branch x d := by
  have hlim : Tendsto (fun t : ℝ => x+t*d) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x+t*d) := by fun_prop
    simpa [ContinuousWithinAt] using hcont.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
  rcases lt_trichotomy x 0 with hn|hz|hp
  · filter_upwards [hlim.eventually_lt_const hn] with t ht
    simp [branch,weight,hn.ne,not_lt_of_gt hn,max_eq_left hn.le,max_eq_left ht.le]
  · subst x
    filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with t ht
    have ht' : 0 ≤ t := ht.le
    rcases le_total d 0 with hd|hd
    · simp [branch,weight,max_eq_left hd,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht' hd)]
    · simp [branch,weight,max_eq_right hd,max_eq_right (mul_nonneg ht' hd)]
  · filter_upwards [hlim.eventually_const_lt hp] with t ht
    simp [branch,weight,hp.ne',hp,max_eq_right hp.le,max_eq_right ht.le]

lemma directional_le {n : I → V} {b : I → ℝ} {p z : V} (hs : Supports n b z p) (d : V) :
    ⟪z-rank n b 0 p,d⟫_ℝ ≤ ∑ i, if height n b i p=0 then max 0 ⟪n i,d⟫_ℝ else 0 := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, max 0 (height n b i p+t*⟪n i,d⟫_ℝ) =
      max 0 (height n b i p) + t*branch (height n b i p) ⟪n i,d⟫_ℝ :=
    eventually_all.mpr fun _ => eventually_hinge _ _
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hi⟩ := (hpos.and hh).exists
  have ht' : 0<t := ht
  have hder : pot n b (p+t•d) = pot n b p+t*∑ i, branch (height n b i p) ⟪n i,d⟫_ℝ := by
    simp only [pot,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←hi i]; congr 1; simp only [height,inner_add_right,real_inner_smul_right]; ring
  have hsp := hs (p+t•d)
  rw [add_sub_cancel_left,real_inner_smul_right,hder] at hsp
  have hlt := (mul_le_mul_iff_right₀ ht').1 (le_of_add_le_add_left hsp)
  simp only [inner_sub_left,rank,sum_inner,real_inner_smul_left]
  simpa only [branch,Finset.sum_add_distrib,sub_le_iff_le_add',add_comm] using hlt

/-- Rank error for any inverse value, including tiles and walls. Only hyperplanes
through the physical base can create ambiguity among the supporting dual ranks. -/
lemma strict_error {n : I → V} {b : I → ℝ} {p z : V} (hs : Supports n b z p) :
    ‖z-rank n b 0 p‖ ≤ ∑ i, if height n b i p=0 then ‖n i‖ else 0 := by
  let d := z-rank n b 0 p
  change ‖d‖ ≤ _
  by_cases hd : d=0
  · simp only [hd,norm_zero]; apply Finset.sum_nonneg; intro i _; split_ifs <;> positivity
  have h := directional_le hs d
  change ⟪d,d⟫_ℝ ≤ _ at h
  rw [real_inner_self_eq_norm_mul_norm] at h
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.2 hd)).1
  apply le_trans h
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact max_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (real_inner_le_norm _ _)
  · simp


/-- A finite point cap controls the total error over a crossing. -/
lemma strict_error_of_cap {n : I → V} {b : I → ℝ} {z p : V} {M : ℝ} {K : ℕ}
    (hM : 0 ≤ M) (hn : ∀ i, ‖n i‖ ≤ M) (hs : Supports n b z p)
    (cap : #{i | height n b i p = 0} ≤ K) : ‖z-rank n b 0 p‖ ≤ K*M := by
  apply (strict_error hs).trans
  rw [←Finset.sum_filter]
  calc ∑ i ∈ Finset.univ.filter (fun i => height n b i p = 0), ‖n i‖
        ≤ ∑ i ∈ Finset.univ.filter (fun i => height n b i p = 0), M := Finset.sum_le_sum (fun i _ => hn i)
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def normal (m : ℝ) : Plane := !₂[-m,1]
lemma inner_normal (m : ℝ) (d : Plane) : ⟪normal m,d⟫_ℝ = d 1-m*d 0 := by
  simp [normal,PiLp.inner_apply,Fin.sum_univ_two]; ring

lemma norm_le_coords (d : Plane) : ‖d‖ ≤ |d 0|+|d 1| := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  constructor
  · positivity
  · change |d 0|^2+|d 1|^2 ≤ (|d 0|+|d 1|)^2
    nlinarith [mul_nonneg (abs_nonneg (d 0)) (abs_nonneg (d 1))]

lemma normal_norm_le (m : ℝ) : ‖normal m‖ ≤ |m| + 1 := by simpa [normal] using norm_le_coords (normal m)

lemma transverse_proj {s t M Δ : ℝ} (hΔ : 0<Δ) (hgap : Δ≤|s-t|) (hs : |s|≤M) (d : Plane) :
    Δ*‖d‖ ≤ (Δ+M+1)*(|⟪normal s,d⟫_ℝ| + |⟪normal t,d⟫_ℝ|) := by
  rw [inner_normal,inner_normal]
  let A := d 1 - s*d 0
  let B := d 1 - t*d 0
  have hdiff : (s-t)*d 0 = B-A := by dsimp [B,A]; ring
  have hx : Δ*|d 0| ≤ |A| + |B| := by
    calc _ ≤ |s-t| * |d 0| := mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
         _ = |B-A| := by rw [←abs_mul,hdiff]
         _ ≤ _ := by linarith [abs_sub B A]
  have hy : |d 1| ≤ |A|+M*|d 0| := by
    calc |d 1| = |A+s*d 0| := by simp [A]
         _ ≤ |A|+|s*d 0| := abs_add_le _ _
         _ ≤ _ := by rw [abs_mul]; gcongr
  have hM : 0≤M := (abs_nonneg s).trans hs
  change _ ≤ (Δ+M+1)*(|A|+|B|)
  nlinarith [mul_le_mul_of_nonneg_left (norm_le_coords d) hΔ.le,
    mul_le_mul_of_nonneg_left hx hM,mul_le_mul_of_nonneg_left hy hΔ.le,
    mul_nonneg (abs_nonneg B) hΔ.le]

/-- Two true separated, bounded slopes already protect a fixed positive rank radius
at their crossing. Positive bounded-below line normal rescalings are allowed. -/
theorem margin_at_crossing {m w : I → ℝ} (b : I → ℝ) {p : Plane} {i j : I} {M Δ α : ℝ}
    (hΔ : 0<Δ) (hgap : Δ≤|m i-m j|) (hs : |m i| ≤ M) (hα : 0<α)
    (hi : α≤w i) (hj : α≤w j)
    (he₁ : height (fun l => w l • normal (m l)) b i p = 0)
    (he₂ : height (fun l => w l • normal (m l)) b j p = 0) :
    Margin (fun l => w l • normal (m l)) b p (α*Δ/(2*(Δ+M+1))) := by
  classical
  have hne : i ≠ j := by intro hh; subst j; simp at hgap; linarith
  have hM := (abs_nonneg (m i)).trans hs
  have hdpos : 0<Δ+M+1 := by linarith
  intro d
  let T (l : I) := if height (fun l => w l • normal (m l)) b l p=0 then |⟪w l • normal (m l), d⟫_ℝ| else 0
  have hPair : T i + T j ≤ ∑ l, T l := by
    rw [← Finset.sum_pair (f:=T) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro l _ _; unfold T; split_ifs <;> positivity)
  simp only [T,he₁,he₂,if_true,real_inner_smul_left,abs_mul,
    abs_of_pos (hα.trans_le hi),abs_of_pos (hα.trans_le hj)] at hPair
  have hh := transverse_proj hΔ hgap hs d
  have hs' : α*(|⟪normal (m i),d⟫_ℝ|+|⟪normal (m j),d⟫_ℝ|) ≤ 2*surplus (fun l => w l • normal (m l)) b p d := by
    simp only [surplus,real_inner_smul_left,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hi (abs_nonneg ⟪normal (m i),d⟫_ℝ),
      mul_le_mul_of_nonneg_right hj (abs_nonneg ⟪normal (m j),d⟫_ℝ)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh hα.le,mul_le_mul_of_nonneg_left hs' hdpos.le]
end Erdos101.RankPotential
