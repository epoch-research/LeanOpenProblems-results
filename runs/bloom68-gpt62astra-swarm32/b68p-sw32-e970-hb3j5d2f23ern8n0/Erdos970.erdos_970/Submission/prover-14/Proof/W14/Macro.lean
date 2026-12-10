import Submission.Proof.W14.Prefix
/-! # Macroscopic prime geometry for the passed-node argument -/
namespace Pass31.Macro14
noncomputable section
open Finset Real Filter
open scoped Topology

/-- Half-open prime-power band `[X^a,X^b)`. -/
def band (X a b : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈X ^ b⌉₊).filter (fun p : ℕ => X^a ≤ p)

@[simp] lemma mem_band {X a b : ℝ} {p : ℕ} : p ∈ band X a b ↔
    p.Prime ∧ X ^ a ≤ (p:ℝ) ∧ (p:ℝ) < X ^ b := by
  simp [band,Nat.mem_primesBelow,Nat.lt_ceil, and_left_comm,and_comm]

lemma band_mono {X a b u v : ℝ} (hX : 1 ≤ X) (ha : a ≤ u) (hb : v ≤ b) :
    band X u v ⊆ band X a b := by
  intro p hp
  obtain ⟨h,hl,hh⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨h,(rpow_le_rpow_of_exponent_le hX ha).trans hl,
    hh.trans_le (rpow_le_rpow_of_exponent_le hX hb)⟩

/-- Strict square cutoff, minus root. -/
def root (X : ℝ) : State := ⟨X,⌈√X⌉₊,false⟩

theorem root_good_nat {X : ℕ} (hX : 2 ≤ X) : (root X).Good := by
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  refine ⟨?_,?_⟩
  · change 1 < ⌈√(X:ℝ)⌉₊
    simpa using (Nat.lt_ceil (a := √(X:ℝ)) (n := 1)).2 (by simpa using sqrt_lt_sqrt (by norm_num) hX')
  · change (⌈√(X:ℝ)⌉₊ : ℝ) ≤ X
    exact_mod_cast (Nat.ceil_le.mpr (sqrt_le_self_iff.mpr (Or.inr hX'.le)))

lemma root_child {X a : ℝ} (hX : 0 ≤ X) {p : ℕ} (hp : p ∈ band X a (1/2)) :
    p ∈ (root X).kids := by
  obtain ⟨h,_,hu⟩ := mem_band.mp hp
  rw [← Real.sqrt_eq_rpow] at hu
  refine mem_kids.mpr ⟨Nat.lt_ceil.mpr hu,h,?_⟩
  change (p:ℝ)^2 ≤ X
  exact (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mpr hu.le |>.trans (sq_sqrt hX).le

lemma second_child {X a : ℝ} (hX : 1 < X) (ha : 0 < a) (ha' : a ≤ 1/100)
    {p q : ℕ} (hp : p ∈ band X a (1/2)) (hq : q ∈ band X (a/5) (a/4)) :
    q ∈ ((root X).child p).kids := by
  obtain ⟨hpp,hpl,hph⟩ := mem_band.mp hp
  obtain ⟨hqp,_,hqh⟩ := mem_band.mp hq
  have hpq : (q:ℝ) < p := hqh.trans (lt_of_lt_of_le (rpow_lt_rpow_of_exponent_lt hX (by linarith)) hpl)
  refine mem_kids.mpr ⟨by exact_mod_cast hpq,hqp,?_⟩
  change (q:ℝ)^3 ≤ X / p
  rw [le_div_iff₀ (by exact_mod_cast hpp.pos)]
  calc
    _ ≤ (X^(a/4))^3 * X^(1/2:ℝ) := mul_le_mul (pow_le_pow_left₀ (by positivity) hqh.le 3)
      hph.le (by positivity) (by positivity)
    _ = X^(a/4*3+1/2:ℝ) := by rw [rpow_add (zero_lt_one.trans hX),rpow_mul (zero_le_one.trans hX.le)]; norm_num
    _ ≤ X := by nth_rw 2 [← rpow_one X]; exact rpow_le_rpow_of_exponent_le hX.le (by linarith)

/-- Physical parameters needed to apply a compact-state count at *every* passed pair. -/
structure PairState (X a : ℝ) (p q : ℕ) : Prop where
  hp : p ∈ (root X).kids
  hq : q ∈ ((root X).child p).kids
  good : (((root X).child p).child q).Good
  lo : log X / 4 ≤ (((root X).child p).child q).ell
  hi : (((root X).child p).child q).ell ≤ log X
  compact : (((root X).child p).child q).param ≤ 5 / a

lemma pairState {X a : ℝ} (hX : 1 < X) (ha : 0 < a) (ha' : a ≤ 1/100)
    {p q : ℕ} (hp : p ∈ band X a (1/2)) (hq : q ∈ band X (a/5) (a/4)) :
    PairState X a p q := by
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hp' := root_child hX₀.le hp
  have hq' := second_child hX ha ha' hp hq
  have hlo : log X / 4 ≤ (((root X).child p).child q).ell := by
    have hl := ell_half_le_child hp'
    have hl' := ell_half_le_child hq'
    change log X / 2 ≤ ((root X).child p).ell at hl
    linarith
  have hhi : (((root X).child p).child q).ell ≤ log X := by
    rw [ell_child hq',ell_child hp']
    change log X - log p - log q ≤ log X
    linarith [log_natCast_nonneg p,log_natCast_nonneg q]
  refine ⟨hp',hq',good_child hq',hlo,hhi,?_⟩
  have hLq := log_le_log (rpow_pos_of_pos hX₀ _) (mem_band.mp hq).2.1
  rw [log_rpow hX₀] at hLq
  have hlq : 0 < log (q:ℝ) := Good.log_w_pos (good_child hq')
  unfold State.param; change _ / log q ≤ _
  rw [div_le_iff₀ hlq]; apply hhi.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]; linarith

/-- Numerical prefix weight estimate, from the count at the compact residual state. -/
theorem pair_mass_of_bound {X a t c : ℝ} {p q : ℕ}
    (hX : 1 < X) (hc : 0 ≤ c) (h : PairState X a p q)
    (hF : c * ((((root X).child p).child q).E / (((root X).child p).child q).ell^2) ≤
      F t (((root X).child p).child q)) :
    c * (X / (log X)^2) * (1/(p:ℝ)) * (1/(q:ℝ)) ≤
      ∑ d ∈ (D (root X) t).filter (fun d => fst d = p ∧ snd d = q), W (root X) d := by
  rw [sum_W_pair h.hp h.hq]
  apply le_trans _ hF
  have he := Good.ell_pos h.good
  have hX₀ := zero_lt_one.trans hX
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (mem_kids.mp h.hp).2.1.pos
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (mem_kids.mp h.hq).2.1.pos
  have h1 : c * (X / (log X)^2) * (1/(p:ℝ)) * (1/(q:ℝ)) = c *
      ((((root X).child p).child q).E / (log X)^2) := by
    change _ = c * (X / p / q / _); ring
  rw [h1]; apply mul_le_mul_of_nonneg_left _ hc
  apply div_le_div_of_nonneg_left (by change 0 ≤ X / p / q; positivity) (sq_pos_of_pos he)
  exact pow_le_pow_left₀ he.le h.hi 2

end
end Pass31.Macro14
