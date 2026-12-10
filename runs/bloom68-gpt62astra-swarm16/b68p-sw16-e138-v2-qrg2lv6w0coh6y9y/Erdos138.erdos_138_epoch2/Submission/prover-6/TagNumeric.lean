import Submission.TagPrimes

/-! Growth estimates for the explicit polynomial schedule. -/

namespace Erdos138.Tag.Scale
open Real Filter

/-- There is a constant `C` such that the nonnegative cost is eventually at most `exp (C t^d)`. -/
def Cost (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℕ in atTop, 0 ≤ f t ∧ f t ≤ exp (C*(t:ℝ)^d)

variable {d e : ℕ} {f g : ℕ → ℝ}

lemma Cost.mono (hf : Cost d f) (hg : ∀ᶠ t in atTop, 0 ≤ g t ∧ g t ≤ f t) : Cost d g := by
  rcases hf with ⟨C,hC,h⟩
  exact ⟨C,hC,hg.and h |>.mono (fun _ h' ↦ ⟨h'.1.1,h'.1.2.trans h'.2.2⟩)⟩

lemma Cost.up (hf : Cost d f) (hde : d ≤ e) : Cost e f := by
  rcases hf with ⟨C,hC,h⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t ht h1
  refine ⟨ht.1,ht.2.trans ?_⟩
  exact Real.exp_monotone (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast h1) hde) hC)

lemma Cost.mul (hf : Cost d f) (hg : Cost d g) : Cost d (fun t ↦ f t*g t) := by
  rcases hf with ⟨C,hC,hf⟩
  rcases hg with ⟨D,hD,hg⟩
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hf,hg] with t ht ht'
  simp only [add_mul,exp_add]
  exact ⟨mul_nonneg ht.1 ht'.1,mul_le_mul ht.2 ht'.2 ht'.1 (exp_pos _).le⟩

lemma Cost.pow (hf : Cost d f) (j : ℕ) : Cost d (fun t ↦ (f t)^j) := by
  rcases hf with ⟨C,hC,hf⟩
  refine ⟨j*C, mul_nonneg (by positivity) hC, ?_⟩
  filter_upwards [hf] with t ht
  refine ⟨pow_nonneg ht.1 j, ?_⟩
  rw [mul_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ ht.1 ht.2 j

lemma Cost.const (d : ℕ) (C : ℝ) (hC : 0 ≤ C) : Cost d (fun _ ↦ C) := by
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  refine ⟨hC,(Real.add_one_le_exp C).trans' (by linarith) |>.trans (Real.exp_monotone ?_)⟩
  exact le_mul_of_one_le_right hC (one_le_pow₀ (by exact_mod_cast ht))

lemma Cost.exact_exp (d : ℕ) (C : ℝ) (hC : 0 ≤ C) : Cost d (fun t ↦ exp (C*(t:ℝ)^d)) :=
  ⟨C,hC,Eventually.of_forall fun _ ↦ ⟨(exp_pos _).le, le_rfl⟩⟩

lemma Cost.powconst (d : ℕ) {C : ℝ} (hC : 1 ≤ C) : Cost d (fun t ↦ C^(t^d)) := by
  refine ⟨log C,log_nonneg hC,Eventually.of_forall fun t ↦ ⟨by positivity, ?_⟩⟩
  rw [mul_comm, ← Nat.cast_pow, exp_nat_mul, exp_log (by linarith : 0 < C)]

lemma Cost.nat_pow_succ (a : ℕ) : Cost 1 (fun t ↦ (((t^a+1:ℕ):ℝ))) := by
  refine ⟨a+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have het : (t:ℝ) ≤ exp t := by linarith [Real.add_one_le_exp (t:ℝ)]
  have he1 : 2 ≤ exp t := by linarith [Real.add_one_le_exp (t:ℝ)]
  have hp := pow_le_pow_left₀ (show 0 ≤ (t:ℝ) by positivity) het a
  have hp' : (1:ℝ) ≤ (exp t)^a := one_le_pow₀ (by linarith)
  constructor
  · positivity
  · push_cast
    rw [pow_one,add_mul,one_mul,exp_add,exp_nat_mul]
    calc (t:ℝ)^a+1 ≤ ((exp t)^a)*2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left he1 (by positivity)

/-- The tag-word catalogue, even raised to a dimension-dependent power, has small cost. -/
lemma Cost.catalogue (q : ℕ) : Cost 6 (fun t ↦ (((t^15+1)^(q*(t^5+1)):ℕ):ℝ)) := by
  rcases Cost.nat_pow_succ 15 with ⟨C,hC,hf⟩
  refine ⟨2*q*C, by positivity, ?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with t ht ht1
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ ht.1 ht.2 (q*(t^5+1))).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_monotone
  push_cast
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht1
  have hh := one_le_pow₀ ht' (n:=5)
  calc (q:ℝ)*(t^5+1)*(C*(t:ℝ)^1) ≤ (q:ℝ)*(2*(t:ℝ)^5)*(C*(t:ℝ)^1) := by gcongr; linarith
    _ = _ := by ring

/-- A negative exponential of strictly higher polynomial degree dominates this cost. -/
lemma Cost.cancel (hf : Cost d f) (h : d < e) {c K : ℝ} (hc : 0<c) (hK : 0<K) :
    ∀ᶠ t : ℕ in atTop, f t * exp (-c*(t:ℝ)^e) < K := by
  rcases hf with ⟨C,hC,hf⟩
  filter_upwards [hf, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    ((C + |log K| + 1) / c), eventually_ge_atTop (1:ℕ)] with t ht hb ht1
  calc _ ≤ exp (C*(t:ℝ)^d) * exp (-c*(t:ℝ)^e) := mul_le_mul_of_nonneg_right ht.2 (exp_pos _).le
    _ < _ := ?_
  rw [←Real.exp_add, ← Real.lt_log_iff_exp_lt hK]
  have ht': 1 ≤ (t:ℝ) := by exact_mod_cast ht1
  have hde : (t:ℝ)^d * t ≤ (t:ℝ)^e := (pow_succ _ _).ge.trans (pow_le_pow_right₀ ht' h)
  have h2 := (div_lt_iff₀ hc).mp hb
  have h3 := mul_lt_mul_of_pos_right h2 (pow_pos (by linarith : 0<(t:ℝ)) d)
  have h4 := mul_le_mul_of_nonneg_left hde hc.le
  have h5 := le_mul_of_one_le_right (show 0≤|log K|+1 by positivity) (one_le_pow₀ ht' (n:=d))
  nlinarith [neg_abs_le (log K)]

lemma Cost.add (hf : Cost d f) (hg : Cost d g) : Cost d (fun t ↦ f t + g t) := by
  rcases hf with ⟨C,hC,hf⟩
  rcases hg with ⟨E,hE,hg⟩
  refine ⟨(C+E)+1,by positivity,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop 1] with t ht ht' ht1
  have ht'1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht1
  have hpow : 1 ≤ (t:ℝ)^d := one_le_pow₀ ht'1
  set v : ℝ := (t:ℝ)^d
  have h1 : 2 ≤ exp v := by linarith [add_one_le_exp v]
  refine ⟨add_nonneg ht.1 ht'.1,?_⟩
  simp only [add_mul,exp_add,one_mul]
  have h2 : 1 ≤ exp (C*v) := Real.one_le_exp (by positivity)
  have h3 : 1 ≤ exp (E*v) := Real.one_le_exp (by positivity)
  calc f t + g t ≤ (exp (C*v) * exp (E*v)) * 2 := by
        linarith [le_mul_of_one_le_right (exp_pos (C*v)).le h3,
          le_mul_of_one_le_left (exp_pos (E*v)).le h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Elementary schedule used for the construction; all of its scales are exact integer powers. -/
abbrev kLen (t : ℕ) := t^15
abbrev nDim (t : ℕ) := t^5
abbrev grid (t : ℕ) := (kLen t)^4
abbrev radix (D t : ℕ) := 2^(D*t^10)
abbrev size (D t : ℕ) := 2^(D*kLen t)
abbrev cap (D t : ℕ) := nDim t * (radix D t)^2
abbrev shortLen (t : ℕ) := t^8
abbrev hugeLen (t : ℕ) := t^11

lemma radix_pow_dim (D t : ℕ) : radix D t ^ nDim t = size D t := by
  dsimp [radix, nDim, size, kLen]
  rw [←pow_mul]; congr 1; ring

lemma eventually_posLen : ∀ᶠ t : ℕ in atTop, 0 < kLen t := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht using pow_pos (by omega) _

lemma Cost.size_tags : Cost 6 (fun t ↦ ((grid t ^ nDim t:ℕ):ℝ)) := by
  apply (Cost.catalogue 4).mono
  filter_upwards [eventually_ge_atTop 1] with t ht
  refine ⟨by positivity, ?_⟩
  exact_mod_cast (show grid t ^ nDim t ≤ (t^15+1)^(4*(t^5+1)) by
    dsimp [grid,nDim,kLen]; rw [←pow_mul]
    exact (Nat.pow_le_pow_left (by omega : t^15 ≤ t^15+1) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))

lemma Cost.word_bound (q : ℕ) : Cost 6 (fun t ↦ ((((kLen t+grid t+2)^q)^nDim t:ℕ):ℝ)) := by
  apply (Cost.catalogue (8*q)).mono
  filter_upwards [eventually_ge_atTop 1] with t ht
  refine ⟨by positivity,?_⟩
  exact_mod_cast (show ((kLen t + grid t + 2)^q)^nDim t ≤ (t^15+1)^(8*q*(t^5+1)) by
    dsimp [kLen,grid,nDim,kLen]; rw [←pow_mul]
    have hs : t^15+(t^15)^4+2 ≤ (t^15+1)^8 := by
      have h₀ : 1 ≤ t^15 := one_le_pow₀ ht
      have h₁ : 4 ≤ (t^15+1)^4 := by
        exact (show 4 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left (by omega) _)
      calc _ ≤ 4*((t^15+1)^4) := by nlinarith only [Nat.pow_le_pow_left (by omega : t^15≤t^15+1) 4, Nat.le_self_pow (by decide : 4≠0) (t^15+1)]
        _ ≤ (t^15+1)^4*((t^15+1)^4) := by gcongr
        _ = _ := by ring
    calc _ ≤ ((t^15+1)^8)^(q*t^5) := Nat.pow_le_pow_left hs _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith))

lemma Cost.radix (D : ℕ) : Cost 10 (fun t ↦ (Scale.radix D t:ℝ)) := by
  convert Cost.powconst 10 (show (1:ℝ) ≤ 2^D from one_le_pow₀ (by norm_num)) using 1
  ext t
  simp [Scale.radix,pow_mul]

lemma Cost.norm_cap (D : ℕ) : Cost 10 (fun t ↦ (cap D t:ℝ)) := by
  have dimC : Cost 10 (fun t ↦ (nDim t:ℝ)) := by
    apply ((Cost.nat_pow_succ 5).up (e:=10) (by decide)).mono
    exact Eventually.of_forall fun t ↦ ⟨by positivity,by push_cast; simp⟩
  simpa only [cap, Nat.cast_mul, Nat.cast_pow] using dimC.mul ((Cost.radix D).pow 2)

/-- All the exceptional (prime-dividing) tags of any non-huge-fiber AP cover only o(k) slots. -/
theorem eventually_exception_mass (D : ℕ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ t : ℕ in atTop, ∀ A : ℕ, 0<A → A ≤ cap D t →
      ∀ (τ : Type*) [Fintype τ] (p : τ ↪ ℕ), (∀ i, (p i).Prime) →
      (∀ i, exp ((t:ℝ)^7) ≤ p i) →
      (((Finset.univ.filter (fun i ↦ p i ∣ A)).card:ℝ) * (hugeLen t:ℝ)) ≤ c * (kLen t:ℝ) := by
  obtain ⟨C,hC,hf⟩ := Cost.norm_cap D
  filter_upwards [hf,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (C/c),eventually_ge_atTop (1:ℕ)] with t ht hC' ht'
  intro A ha hb τ _ p hp hpl
  have he := Erdos138.Tag.log_budget_of_dvd ha p hp hpl
  have hel : exp (log (A:ℝ)) ≤ exp (C*(t:ℝ)^10) := by
    rw [Real.exp_log (by exact_mod_cast ha)]
    exact (show (A:ℝ) ≤ cap D t by exact_mod_cast hb).trans ht.2
  have hlog := Real.exp_le_exp.mp hel
  have hε := (div_le_iff₀ hc).mp hC'
  have hbase : (0:ℝ) ≤ (t:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_right (he.trans hlog) (pow_nonneg hbase 4)
  have h' := mul_le_mul_of_nonneg_right hε (pow_nonneg hbase 14)
  push_cast [kLen,hugeLen]
  linarith only [h,h']

/-- Choose a sparse-table reciprocal so the union over the whole interval of highly unlikely
losses costs less than any fixed positive tolerance. -/
theorem exists_sparse_rate (D : ℕ) {γ K : ℝ} (hγ : 0 < γ) (hK : 0<K) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ᶠ t : ℕ in atTop,
      2 * (size D t:ℝ)^2 * (2:ℝ)^(kLen t) / (R:ℝ)^(γ*(kLen t:ℝ)) < K := by
  obtain ⟨R,hR,hlog⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      (((2*(D:ℝ)+1)*log 2 + 1) / γ))).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [(Cost.const 0 2 (by norm_num)).cancel (e:=15) (by decide) (c:=1) (by norm_num) hK] with t ht
  have h := (div_le_iff₀ hγ).mp hlog
  have hRp : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have h2 : (2:ℝ)^(kLen t) = exp ((kLen t:ℝ)*log 2) := by rw [Real.exp_nat_mul,exp_log (by norm_num)]
  have h3 : (size D t:ℝ) = exp ((D:ℝ)*(kLen t:ℝ)*log 2) := by
    calc (size D t:ℝ) = (2:ℝ)^(D*kLen t) := by simp only [size,Nat.cast_pow,Nat.cast_ofNat]
      _ = exp (((D*kLen t:ℕ):ℝ)*log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _ = _ := by rw [Nat.cast_mul]
  rw [h2,h3, ←Real.exp_nat_mul, show (R:ℝ)^(γ*(kLen t:ℝ)) = exp (log R * (γ*(kLen t:ℝ))) from Real.rpow_def_of_pos hRp _]
  rw [mul_assoc 2, ←Real.exp_add, mul_div_assoc, ←Real.exp_sub]
  refine (mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (by norm_num : (0:ℝ)≤2)).trans_lt ht
  dsimp [kLen] at *; push_cast; nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (show 0≤(t:ℝ) by positivity) 15)]

end Erdos138.Tag.Scale
