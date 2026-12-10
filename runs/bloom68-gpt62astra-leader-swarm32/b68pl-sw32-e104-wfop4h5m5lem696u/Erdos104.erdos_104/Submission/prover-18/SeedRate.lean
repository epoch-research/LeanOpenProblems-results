import Submission.TripleLinks

/-! # Uniform sub-square-root seed cost
The integer inverse retention in `TripleSeed` is chosen on a dyadic scale.
All thresholds are uniform over the number of link rows as soon as it is at
least a fixed fraction of the number of sites.
-/
namespace Erdos104.Seed.Rate
open Filter
open Erdos104.Seed.Triple
noncomputable section

private lemma scale {n d L : ℕ} (hn : 0<n) (hd : n≤d*L) :
    let t := Nat.log 4096 L; let k := 2^t
    k^12≤L ∧ n ≤ (d*4096)*k^12 ∧ Nat.log 2 n ≤ (d+12)*(t+1) := by
  have hL : L≠0 := by rintro rfl; simp at hd; omega
  let t := Nat.log 4096 L
  have hpow : (4096:ℕ)^t=(2^t)^12 := by rw [show (4096:ℕ)=2^12 by decide,←pow_mul,←pow_mul,mul_comm 12 t]
  have hlb := Nat.pow_log_le_self 4096 hL
  have hub := Nat.lt_pow_succ_log_self (by decide : 1<4096) L
  change L < 4096^(t+1) at hub
  have hu : L ≤ (2^t)^12*4096 := hub.le.trans_eq (by rw [pow_succ,hpow])
  refine ⟨hpow ▸ hlb, (hd.trans (Nat.mul_le_mul_left _ hu)).trans_eq (by ring),?_⟩
  have hz : n≤2^(d+12*(t+1)) := calc
    _ ≤ d*(4096^(t+1)) := hd.trans (Nat.mul_le_mul_left _ hub.le)
    _ ≤ 2^d*(4096^(t+1)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by rw [pow_add (2:ℕ) d, pow_mul (2:ℕ) 12]; rfl
  have ht' : Nat.log 2 n ≤ d+12*(t+1) := (Nat.log_mono_right hz).trans_eq (Nat.log_pow (by decide) _)
  exact ht'.trans (by nlinarith only [Nat.zero_le (d*t)])

private lemma sq_le_pow {n : ℕ} (hn : 6≤n) : (n+1)^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2]; nlinarith [Nat.mul_le_mul_left k hk]

private lemma eventually_t (A d : ℕ) : ∀ᶠ (n : ℕ) in atTop, ∀L : ℕ, n≤d*L → A≤Nat.log 4096 L := by
  filter_upwards [eventually_ge_atTop (d*4096^A+1)] with n hn L hL
  apply Nat.le_log_of_pow_le (by decide)
  by_contra! h; have hbad := Nat.mul_le_mul_left d h.le; omega

/-- The exact cost bound of `Triple.masked_two_layer_seeds` is uniformly
`o(√n)` on all links of size at least `n/d`. -/
theorem eventual_cost (d J : ℕ) {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∀ L : ℕ, n≤d*L → ∃ k : ℕ, 1≤k ∧ k^12≤L ∧
      ((793^3*J^14*(Nat.log 2 n+1)+1:ℕ):ℝ)*(36*(n:ℝ)/(k:ℝ)^7)+36 ≤ ε*Real.sqrt n := by
  let v := 793^3*J^14
  let C := d*4096+1
  let B : ℝ := (v+1:ℕ)*(d+13:ℕ)*36*(C:ℝ)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*B/ε)
  have hns := (@Real.tendsto_sqrt_atTop.comp _ _ _ _ _ _ _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (72/ε)
  filter_upwards [eventually_ge_atTop (1:ℕ), hns, eventually_t (max 6 M) d] with n hn hn' hL L hsize
  let t := Nat.log 4096 L
  let k := 2^t
  obtain ⟨hk,hnk,hl⟩ := scale hn hsize
  change k^12≤L at hk; change n ≤ (d*4096)*k^12 at hnk; change Nat.log 2 n ≤ (d+12)*(t+1) at hl
  have hkt : 0<k := pow_pos (by decide) t
  have hkr : 0<(k:ℝ) := by exact_mod_cast hkt
  have ht6 := (le_max_left 6 M).trans (hL L hsize)
  have htM := (le_max_right 6 M).trans (hL L hsize)
  have htk : ((t+1:ℕ):ℝ)^2 ≤ k := by exact_mod_cast sq_le_pow ht6
  have hbb : 2*B ≤ ε*(t+1:ℕ) := by
    rw [mul_comm ε]; apply (div_le_iff₀ hε).mp
    exact hM.le.trans (by exact_mod_cast (show M ≤ t+1 by omega))
  have hsub : B*((t+1:ℕ):ℝ) ≤ (ε/2)*(k:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hbb (show 0 ≤ ((t+1:ℕ):ℝ) by positivity), mul_le_mul_of_nonneg_left htk hε.le]
  have hsmall : (36:ℝ) ≤ ε/2*Real.sqrt n := by
    change 72/ε ≤ Real.sqrt n at hn'; have := (div_le_iff₀ hε).mp hn'; linarith
  have hs0 : 0≤Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (n:ℝ) ≤ (C:ℝ)*(k:ℝ)^6 := by
    apply Real.sqrt_le_iff.mpr; constructor
    · positivity
    have H : (n:ℝ) ≤ (d*4096)*(k:ℝ)^12 := by exact_mod_cast hnk
    have hh : (d*4096:ℝ) ≤ (C:ℝ)^2 := by dsimp only [C]; push_cast; nlinarith [sq_nonneg (d*4096:ℝ)]
    exact H.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring))
  have h2 : v*(Nat.log 2 n+1)+1 ≤ (v+1)*(d+13)*(t+1) := by
    have hL' : Nat.log 2 n+1 ≤ (d+13)*(t+1) := by nlinarith only [hl, Nat.zero_le t]
    nlinarith only [Nat.mul_le_mul_left (v+1) hL', Nat.zero_le (Nat.log 2 n)]
  have h2' : ((v*(Nat.log 2 n+1)+1:ℕ):ℝ) ≤ ((v+1:ℕ):ℝ)*((d+13:ℕ):ℝ)*((t+1:ℕ):ℝ) := by exact_mod_cast h2
  refine ⟨k,hkt,hk,?_⟩
  let u : ℝ := (v*(Nat.log 2 n+1)+1:ℕ)
  have hco : u*36*Real.sqrt n ≤ (ε/2)*(k:ℝ)^7 := calc
    _ ≤ (((v+1:ℕ):ℝ)*((d+13:ℕ):ℝ)*((t+1:ℕ):ℝ))*36*((C:ℝ)*(k:ℝ)^6) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2' (by norm_num)) h1 hs0 (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num))
    _ = (B*((t+1:ℕ):ℝ))*(k:ℝ)^6 := by dsimp [B]; ring
    _ ≤ ((ε/2)*(k:ℝ))*(k:ℝ)^6 := mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = _ := by ring
  have hz := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hmain : u*(36*(n:ℝ)/(k:ℝ)^7) ≤ ε/2*Real.sqrt n := by
    rw [←mul_div_assoc,div_le_iff₀ (pow_pos hkr 7)]
    nlinarith only [mul_le_mul_of_nonneg_right hco hs0,congrArg (fun z => u*36*z) hz]
  change u*(36*(n:ℝ)/(k:ℝ)^7)+36 ≤ _; linarith

/-- Uniform finite threshold for the geometric sampler: even after constructing
compatible link rows from scratch, all sites are certified by at most `ε√n`
seeds. No threshold depends on the row arrays or on the particular point set. -/
theorem uniform_allocated_seeds (d k J B : ℕ) (hk : 0<k) (hJ : 0<J) (hB : 0<B)
    {ε : ℝ} (hε : 0<ε) : ∃ n₀ : ℕ, ∀ {α : Type*} [DecidableEq α] [Fintype α],
      n₀ ≤ Fintype.card α → ∀ {L : ℕ}, Fintype.card α ≤ d*L →
      ∀ (V : α→Finset (α×α))
        (_hb : ∀i,(J*L)*(k+k) ≤ (V i).card)
        (_hl : ∀i x, ((V i).filter (fun p => p.1=x)).card ≤ k)
        (_hr : ∀i x, ((V i).filter (fun p => p.2=x)).card ≤ k)
        (_hg : ∀x : α×α, (Finset.univ.filter (fun i => x∈V i)).card ≤ J)
        (pass : α → Trip (α×α) → Prop) [∀i,DecidablePred (pass i)],
        (∀i (w : Fin L ↪ α×α), (∀r,w r∈V i) → L^3 ≤ B*(Finset.univ.filter
          (fun t : Trip (Fin L) => pass i (w t.1,w t.2.1,w t.2.2))).card) →
        ∃ (h : Links α L) (S : Finset α), (∀i r,Allocation.entry h i r∈V i) ∧
          (let G := fun i => Finset.univ.filter (fun t => pass i (Allocation.tripleAt h i t))
           ∀i,(layer h G (layer h G leaf)).valid S i) ∧
          (S.card:ℝ) ≤ ε*Real.sqrt (Fintype.card α) := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (eventual_cost d B hε)
  refine ⟨n₀,?_⟩; intro α _ _ hn L hL V hb hl hr hg pass _ hpass
  obtain ⟨t,ht,htL,hcost⟩ := h₀ (Fintype.card α) hn L hL
  obtain ⟨h,S,hV,hS,hsz⟩ := Allocation.actual_seeds V hk hJ hb hl hr hg ht hB htL pass hpass
  exact ⟨h,S,hV,hS,hsz.trans hcost⟩

end
end Erdos104.Seed.Rate
