import FormalConjecturesUtil

/-! Uniform weighted estimates for the two thin strips omitted by the canonical orientation. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset HasAntidiagonal Real Filter
open scoped Topology Classical
namespace E66.WeightedHalf

def total (w : ℕ → ℝ) (S : Finset (ℕ×ℕ)) : ℝ := ∑ q ∈ S, w q.1 * w q.2

def left (n : ℕ) : Finset (ℕ×ℕ) := (antidiagonal n).filter (fun q => q.1 < q.2)
def middle (n : ℕ) : Finset (ℕ×ℕ) := (antidiagonal n).filter (fun q => q.1 = q.2)
def ends (n K : ℕ) : Finset (ℕ×ℕ) := (antidiagonal n).filter (fun q => q.1 ≤ q.2 ∧ q.1 < K)
def band (n M : ℕ) : Finset (ℕ×ℕ) := (antidiagonal n).filter (fun q => q.1 ≤ q.2 ∧ n ≤ 2*q.1 + 2*M)

lemma total_nonneg {w : ℕ→ℝ} (hw : ∀ a, 0 ≤ w a) (S) : 0 ≤ total w S :=
  Finset.sum_nonneg fun q _ => mul_nonneg (hw _) (hw _)
lemma total_mono {w : ℕ→ℝ} (hw : ∀ a, 0 ≤ w a) {S T : Finset (ℕ×ℕ)} (hh : S⊆T) :
    total w S ≤ total w T := Finset.sum_le_sum_of_subset_of_nonneg hh (fun q _ _ => mul_nonneg (hw _) (hw _))
lemma sum_halves (w : ℕ→ℝ) (n : ℕ) :
    total w (antidiagonal n) = 2*total w (left n) + total w (middle n) := by
  let right : Finset (ℕ×ℕ) := (antidiagonal n).filter (fun q => q.2 < q.1)
  have hr : total w right = total w (left n) := by
    unfold total; apply Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    · rintro ⟨a,b⟩; simp [left,right,add_comm]
    · rintro ⟨a,b⟩ _; exact mul_comm ..
  have hall : total w (antidiagonal n) = total w (left n) + total w (middle n) + total w right := by
    unfold total left middle right; rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; rintro ⟨a,b⟩ h; split_ifs <;> grind
  linarith

/-- Reciprocal roots telescope: 1/√(a+1) ≤ 2(√(a+1) - √a). -/
theorem sum_recip_sqrt (K : ℕ) : ∑ a ∈ range K, 1 / Real.sqrt ((a:ℝ)+1) ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1)
    have hs : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h : 1 / Real.sqrt ((k:ℝ)+1) ≤ 2 * (Real.sqrt ((k:ℝ)+1) - Real.sqrt k) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1) - Real.sqrt k)]
    linarith

/-- A common numerator envelope for a pair's two summands, on the whole range ≤ n. -/
def Envelope (w : ℕ → ℝ) (n : ℕ) (W : ℝ) : Prop := ∀ a ≤ n, w a ≤ W / Real.sqrt ((a:ℝ)+1)

private lemma sqrt_comp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : x ≤ 4*y) : √x ≤ 2 * √y := by
  apply Real.sqrt_le_iff.2; constructor
  · positivity
  · nlinarith [Real.sq_sqrt hy]

private lemma proj_inj {n : ℕ} {S : Finset (ℕ×ℕ)} (hS : S⊆antidiagonal n) : Set.InjOn (fun q : ℕ×ℕ => q.1) (S : Set (ℕ×ℕ)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he; have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp (hS ha); have hy := Finset.HasAntidiagonal.mem_antidiagonal.mp (hS hb)
  change a+b=n at hx; change c+d=n at hy; change a=c at he; subst c; congr 1; omega

/-- Left endpoint strip at arbitrary scale. -/
theorem ends_le {n K : ℕ} {W : ℝ} {w : ℕ→ℝ} (hW : 0 ≤ W) (hw : ∀ a, 0 ≤ w a) (he : Envelope w n W) :
    total w (ends n K) ≤ 4*W^2 * Real.sqrt ((K:ℝ)/((n:ℝ)+1)) := by
  let c := 2*W^2 / Real.sqrt ((n:ℝ)+1)
  have hc : 0≤c := by dsimp [c]; positivity
  have hterm (q : ℕ×ℕ) (hq : q∈ends n K) : w q.1 * w q.2 ≤ c * (1/Real.sqrt ((q.1:ℝ)+1)) := by
    obtain ⟨a,b⟩ := q; obtain ⟨H,H₂,HK⟩ := Finset.mem_filter.1 hq
    have H : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp H; change a≤b at H₂
    have hb : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt ((b:ℝ)+1) :=
      sqrt_comp (by positivity) (by positivity) (by exact_mod_cast (by omega : n+1≤4*(b+1)))
    have hble : W / Real.sqrt ((b:ℝ)+1) ≤ 2*W / Real.sqrt ((n:ℝ)+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hb hW]
    calc w a*w b ≤ W/√((a:ℝ)+1)*(2*W/√((n:ℝ)+1)) :=
          mul_le_mul (he _ (by omega)) ((he b (by omega)).trans hble) (hw b) (by positivity)
         _ = _ := by dsimp [c]; ring
  have hS : (ends n K).image Prod.fst ⊆ range K := by
    intro a ha; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 ha; exact Finset.mem_range.mpr (Finset.mem_filter.1 hq).2.2
  calc total w (ends n K) ≤ ∑ q ∈ ends n K, c*(1/√((q.1:ℝ)+1)) := Finset.sum_le_sum hterm
       _ = ∑ a ∈ (ends n K).image Prod.fst, c*(1/√((a:ℝ)+1)) :=
          (Finset.sum_image (f:=fun a : ℕ => c*(1/√((a:ℝ)+1))) (proj_inj (Finset.filter_subset ..))).symm
       _ ≤ ∑ a ∈ range K, c*(1/√((a:ℝ)+1)) := Finset.sum_le_sum_of_subset_of_nonneg hS fun a _ _ => by positivity
       _ ≤ c * (2*√(K:ℝ)) := by rw [← Finset.mul_sum]; gcongr; exact sum_recip_sqrt _
       _ = _ := by rw [Real.sqrt_div (Nat.cast_nonneg _)]; dsimp [c]; ring

/-- Centre strip of width 2M, no periodicity assumption. -/
theorem band_le {n M : ℕ} {W : ℝ} {w : ℕ→ℝ} (hW : 0 ≤ W) (hw : ∀ a, 0 ≤ w a)
    (he : Envelope w n W) (hM : 4*M ≤ n) :
    total w (band n M) ≤ 4 * W^2 * ((M:ℝ)+1)/((n:ℝ)+1) := by
  let c := 4*W^2 / ((n:ℝ)+1)
  have hc : 0≤c := by dsimp [c]; positivity
  have hterm (q : ℕ×ℕ) (hq : q∈band n M) : w q.1*w q.2 ≤ c := by
    obtain ⟨a,b⟩ := q; obtain ⟨H,H',HK⟩ := Finset.mem_filter.1 hq
    have H : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp H; change a≤b at H'; change n≤2*a+2*M at HK
    have bound (t : ℕ) (ht : t≤n) (ht' : n+1≤4*(t+1)) : w t ≤ 2*W/√((n:ℝ)+1) := by
      apply (he t ht).trans; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := sqrt_comp (by positivity : 0≤(n:ℝ)+1) (by positivity : 0≤(t:ℝ)+1) (by exact_mod_cast ht')
      nlinarith [mul_le_mul_of_nonneg_left h hW]
    calc w a*w b ≤ (2*W/√((n:ℝ)+1))*(2*W/√((n:ℝ)+1)) :=
          mul_le_mul (bound a (by omega) (by omega)) (bound b (by omega) (by omega)) (hw _) (by positivity)
      _ = _ := by dsimp [c]; rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity)]; ring
  have hS : (band n M).image Prod.fst ⊆ Icc (n/2-M) (n/2) := by
    intro a ha; obtain ⟨⟨x,y⟩,hq,rfl⟩ := Finset.mem_image.1 ha; obtain ⟨H,H',HK⟩ := Finset.mem_filter.1 hq
    have H : x+y=n := Finset.HasAntidiagonal.mem_antidiagonal.mp H; change x≤y at H'; change n≤2*x+2*M at HK; simp only [Finset.mem_Icc]; omega
  have hcard : (band n M).card ≤ M+1 := by
    have hin := Finset.card_image_of_injOn (proj_inj (S:=band n M) (Finset.filter_subset ..))
    have hh := Finset.card_le_card hS
    rw [hin,Nat.card_Icc] at hh; omega
  calc total w (band n M) ≤ ∑ q ∈ band n M,c := Finset.sum_le_sum hterm
       _ ≤ (M+1:ℕ) * c := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr
       _ = _ := by push_cast; dsimp [c]; ring

/-- A strict orientation covers the entire left half except an endpoint and a center band. -/
structure Covers (n K M : ℕ) (T : Finset (ℕ×ℕ)) : Prop where
  subset : T ⊆ left n
  interior : ∀ a b, a+b=n → a<b → K≤a → 2*a+2*M<n → (a,b)∈T

private lemma total_union_le {w : ℕ→ℝ} (hw : ∀ a, 0 ≤ w a) (X Y : Finset (ℕ×ℕ)) :
    total w (X∪Y) ≤ total w X + total w Y := by
  have h : total w (X∪Y) + total w (X∩Y) = total w X + total w Y := Finset.sum_union_inter
  linarith [total_nonneg hw (X∩Y)]

/-- Finite weighted loss estimate. -/
theorem loss_estimate {n K M : ℕ} {W : ℝ} {w : ℕ→ℝ} {T : Finset (ℕ×ℕ)}
    (hW : 0 ≤ W) (hw : ∀ a, 0 ≤ w a) (he : Envelope w n W) (hM : 4*M ≤ n) (hc : Covers n K M T) :
    0 ≤ total w (antidiagonal n) - 2*total w T ∧
    total w (antidiagonal n) - 2*total w T ≤
    8*W^2 * Real.sqrt ((K:ℝ)/((n:ℝ)+1)) + 12*W^2*((M:ℝ)+1)/((n:ℝ)+1) := by
  have hl : left n ⊆ (T ∪ ends n K) ∪ band n M := by
    intro ⟨a,b⟩ h; obtain ⟨hn,ha⟩ := Finset.mem_filter.1 h; change a<b at ha
    by_cases hk : a<K
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn,ha.le,hk⟩))
    · by_cases hm : n ≤ 2*a+2*M
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn,ha.le,hm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hc.interior a b (HasAntidiagonal.mem_antidiagonal.mp hn) ha (by omega) (by omega)))
  have hm : middle n ⊆ band n M := by
    rintro ⟨a,b⟩ hh; obtain ⟨hn,ha⟩ := Finset.mem_filter.1 hh; change a=b at ha; subst b
    have heq : a+a=n := HasAntidiagonal.mem_antidiagonal.mp hn
    exact Finset.mem_filter.2 ⟨hn,le_rfl, by dsimp; omega⟩
  have HL := total_mono hw hl; have HM := total_mono hw hm; have HU := total_union_le hw (T ∪ ends n K) (band n M)
  have HU' := total_union_le hw T (ends n K); have Ht := total_mono hw hc.subset; have HM₀ := total_nonneg hw (middle n)
  have He := ends_le (n:=n) (K:=K) hW hw he; have Hb := band_le hW hw he hM
  rw [sum_halves]; constructor
  · linarith
  · calc _ ≤ 2*total w (ends n K) + 3*total w (band n M) := by linarith
         _ ≤ 2*(4*W^2 * √((K:ℝ)/((n:ℝ)+1))) + 3*(4*W^2*((M:ℝ)+1)/((n:ℝ)+1)) := by gcongr
         _ = _ := by ring

/-- Eventual density bound sufficient for the discarded strips, uniformly in the target. -/
theorem envelope_of_log {w : ℕ→ℝ} {C : ℝ} (hC : 0≤C)
    (h : ∀ k, w k ≤ C * Real.sqrt (Real.log ((k:ℝ)+2)) / Real.sqrt ((k:ℝ)+1)) (n : ℕ) :
    Envelope w n (C*Real.sqrt (Real.log ((n:ℝ)+2))) := by
  intro k hk; apply (h _).trans; gcongr

/-- Main limit from any such oriented cover. `K` and `M` can depend on the target. -/
theorem half_limit {w : ℕ→ℝ} {C : ℝ} {K M : ℕ→ℕ} {T : ℕ→Finset (ℕ×ℕ)}
    (hw : ∀ a, 0 ≤ w a) (hC : 0 ≤ C) (hwC : ∀ k,
      w k ≤ C*Real.sqrt (Real.log ((k:ℝ)+2)) / Real.sqrt ((k:ℝ)+1))
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0))
    (hM : Tendsto (fun n : ℕ => ((M n:ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 0))
    (hT : ∀ᶠ n in atTop, Covers n (K n) (M n) (T n))
    (hconv : Tendsto (fun n : ℕ => total w (antidiagonal n) / Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => total w (T n) / Real.log n) atTop (𝓝 (1/2)) := by
  have hb (n : ℕ) (hn : 2 ≤ n) : Real.log ((n:ℝ)+2) ≤ 2*Real.log n := by
    have hh : Real.log ((n:ℝ)^2)=2*Real.log n := by exact_mod_cast Real.log_pow (n:ℝ) 2
    rw [← hh]
    apply Real.log_le_log (by positivity); have : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  have he : Tendsto (fun n : ℕ => (total w (antidiagonal n) - 2*total w (T n))/Real.log n) atTop (𝓝 0) := by
    have upperT : Tendsto (fun n : ℕ => 16*C^2*√((K n:ℝ)/((n:ℝ)+1)) + 24*C^2*(((M n:ℝ)+1)/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa using (hK.sqrt.const_mul (16*C^2)).add (hM.const_mul (24*C^2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upperT
    all_goals
      filter_upwards [eventually_ge_atTop 2,hT, hM.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n hn hcov hr
      have hpos := Real.log_pos (by exact_mod_cast (by omega : 1<n) : (1:ℝ)<n)
      have hp : 0 < (n:ℝ)+1 := by positivity
      have hm : 4*M n ≤ n := by rw [div_lt_iff₀ hp] at hr; exact_mod_cast (show 4*(M n:ℝ) ≤ n by linarith)
      have hbnds := loss_estimate (W:=C*√(Real.log ((n:ℝ)+2))) (mul_nonneg hC (Real.sqrt_nonneg _)) hw (envelope_of_log hC hwC n) hm hcov
    · exact div_nonneg hbnds.1 hpos.le
    · rw [div_le_iff₀ hpos]; apply hbnds.2.trans
      have hh : (C*√(Real.log ((n:ℝ)+2)))^2 ≤ 2*C^2*Real.log n := by
        rw [mul_pow,Real.sq_sqrt (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ (n:ℝ)+2))]; nlinarith [mul_le_mul_of_nonneg_left (hb n hn) (sq_nonneg C)]
      calc _ ≤ 8*(2*C^2*Real.log n)*√((K n:ℝ)/((n:ℝ)+1)) + 12*(2*C^2*Real.log n)*((M n:ℝ)+1)/((n:ℝ)+1) := by gcongr
           _ = _ := by ring
  convert! (hconv.sub he).div_const 2 using 1
  · funext n; ring
  · ring
