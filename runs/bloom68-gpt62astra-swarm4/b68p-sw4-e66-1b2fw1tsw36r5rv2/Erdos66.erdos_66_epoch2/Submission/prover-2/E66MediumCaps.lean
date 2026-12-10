import Submission.E66MediumPrice

/-! # The sparse cap sums for the medium antidiagonal

The column estimate is a bound on the **sum over all hubs**, not just the maximum hub.
The raw matrix here and in `Cap` is literally `E66NearCaps.C_B` on this deterministic
set. Each occupied cell is charged once, including when a right endpoint crosses an era.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Weight Finset Real
open scoped Classical
namespace E66Medium

variable {P : SitePlan} {n k M B : ℕ} {S T : Finset ℕ} {J : ℝ} {del : Address → Address → Finset Link}

def rowBound (k M B : ℕ) : ℝ := 4*M*B*((k:ℝ)+3)/scale k

def colBound (k M B E : ℕ) (J : ℝ) : ℝ := 32*(M:ℝ)^2*B*J*E*((k:ℝ)+3)/√(scale k)

theorem sqrt_scale_eq (k : ℕ) : √(scale k) = exp ((log 2 / 2) * (depth k:ℝ)) := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).mp
  rw [sq_sqrt (scale_pos _).le, ← Real.exp_nat_mul, Nat.cast_ofNat, show (2:ℝ)*(log 2 / 2 * (depth k:ℝ)) = (depth k:ℝ)*log 2 by ring,
    exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]; rfl

theorem colBound_exp (k M B E : ℕ) (J : ℝ) : colBound k M B E J =
    32*(M:ℝ)^2*B*J*E*((k:ℝ)+3) * exp (-(log 2 / 2) * (depth k:ℝ)) := by
  rw [colBound,sqrt_scale_eq,div_eq_mul_inv,← exp_neg]; ring_nf

private lemma sum_le_const {α : Type*} (s : Finset α) (f : α → ℝ) (v : ℝ) (h : ∀ a ∈ s, f a ≤ v) :
    ∑ a ∈ s, f a ≤ (s.card:ℝ)*v := by simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul f v h

/-- Exact transpose of the actual sparse f96 matrix. No multiplicity for a pair beyond
its candidate bound; zero even when its two addresses occur somewhere else. -/
theorem sum_colCap_by_rows : ∑ e ∈ rights P n S, colCap P S del (C_B P n S B) e =
    ∑ d ∈ lefts P S, ∑ e ∈ rowNbr P n S d, weight P d e * B / E66Far.testedProduct P d.1 (del d e) := by
  simp only [colCap]; rw [sum_comm]; apply sum_congr rfl
  intro d _
  rw [rowNbr,sum_filter]; apply sum_congr rfl
  intro e _; by_cases h : (cell P n S d e).Nonempty <;> simp [C_B,h]

/-- Before applying the common age floor, retain the old `j+1`: the new address may
belong to either new epoch and has its own actual age. -/
theorem weight_age {a : ℕ} (g : Dyad P k T) (hi : n < 2^(k+1)) (ha : a ∈ window P n k)
    (hl : PriceBound P (P.era a) (P.idx (P.era a) a))
    (hr : PriceBound P (P.era (n-a)) (P.idx (P.era (n-a)) (n-a))) :
    weight P (P.addr a) (P.addr (n-a)) *
      (√((P.idx (P.era a) a:ℝ)+1)*√((P.idx (P.era (n-a)) (n-a):ℝ)+1)) ≤ (k:ℝ)+3 := by
  have hage := g.age_pair hi ha
  have h₀ := beta_age hl ((ordered ha).trans ((Nat.sub_le ..).trans_lt hi))
    (period_le_of_age ((Nat.one_le_two_pow.trans hage.1)))
  have h₁ := beta_age hr ((Nat.sub_le ..).trans_lt hi) (period_le_of_age (Nat.one_le_two_pow.trans hage.2))
  have h := mul_le_mul h₀ h₁ (mul_nonneg (P.chance _ _).property.1 (sqrt_nonneg _)) (sqrt_nonneg _)
  unfold weight; nlinarith only [h,sq_sqrt (by positivity : 0 ≤ (k:ℝ)+3)]

/-- More detailed leaf bound retaining `d`'s own old age and only the common floor
on *new* macro indices. It is valid also for absent `d`, and does not spend a prime. -/
theorem rowCap_age {H : ℕ} (g : Dyad P k T) (hlo : 2^k ≤ n) (hi : n < 2^(k+1))
    (hS : S ⊆ window P n k) (hQ : ∀ a ∈ S, (P.layout (P.era a)).period ≤ (P.layout (P.era (n-a))).period)
    (h : Inputs P n S del M J) (hH : ∀ a ∈ S, H ≤ P.idx (P.era (n-a)) (n-a)) (B : ℕ) (d : Address) :
    rowCap P n S (C_B P n S B) d ≤ 4*M*B*((k:ℝ)+3)/(√((d.2.1:ℝ)+1)*√((H:ℝ)+1)) := by
  let den := √((d.2.1:ℝ)+1)*√((H:ℝ)+1)
  have hd : 0 < den := by dsimp only [den]; positivity
  have hv : 0 ≤ (((k:ℝ)+3)/den)*B := by positivity
  rw [rowCap_sparse]
  apply (sum_le_const _ _ ((((k:ℝ)+3)/den)*B) _).trans
  · have hcard : ((rowNbr P n S d).card:ℝ) ≤ 4*M := by exact_mod_cast g.row_card hlo hi hS (fun a ha ↦ (h.tags a ha).2) hQ d
    exact (mul_le_mul_of_nonneg_right hcard hv).trans_eq (by dsimp [den]; ring)
  · intro e he
    obtain ⟨a,ha⟩ := mem_rowNbr.mp he
    obtain ⟨hs,hda,hea⟩ := mem_cell.mp ha
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (le_div_iff₀ hd).mpr
    dsimp only [den]; rw [← hda,← hea]
    apply le_trans (mul_le_mul_of_nonneg_left _ (weight_nonneg ..)) (weight_age g hi (hS hs) (h.prices _ hs).1 (h.prices _ hs).2)
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact sqrt_le_sqrt (add_le_add (Nat.cast_le.mpr (hH a hs)) le_rfl)

/-- Deterministic medium arithmetic. `T` is the menu of old eras; the two right eras
are derived from the physical near menu at `n-a`, never from `a` being near. -/
theorem medium_caps (g : Dyad P k T) (hlo : 2^k ≤ n) (hi : n < 2^(k+1))
    (hS : S ⊆ window P n k) (hQ : ∀ a ∈ S, (P.layout (P.era a)).period ≤ (P.layout (P.era (n-a))).period)
    (h : Inputs P n S del M J) (B : ℕ) :
    (∀ d, rowCap P n S (C_B P n S B) d ≤ rowBound k M B) ∧
    ∑ e ∈ rights P n S, colCap P S del (C_B P n S B) e ≤ colBound k M B T.card J := by
  have hnbr (d : Address) : ((rowNbr P n S d).card:ℝ) ≤ 4*M := by
    exact_mod_cast g.row_card hlo hi hS (fun a ha ↦ (h.tags a ha).2) hQ d
  have hq (a : ℕ) (ha : a ∈ S) : (P.layout (P.era a)).period ≤ a :=
    period_le_of_age (Nat.one_le_two_pow.trans (g.age_pair hi (hS ha)).1)
  constructor
  · intro d
    let v := ((k:ℝ)+3)/scale k
    have hv : 0 ≤ v := div_nonneg (by positivity) (scale_pos _).le
    rw [rowCap_sparse]
    have hterm (e : Address) (he : e ∈ rowNbr P n S d) : weight P d e ≤ v := by
      obtain ⟨a,hc⟩ := mem_rowNbr.mp he
      obtain ⟨ha,rfl,rfl⟩ := mem_cell.mp hc
      have hw := weight_age g hi (hS ha) (h.prices a ha).1 (h.prices a ha).2
      have hage := g.age_pair hi (hS ha)
      have hs (j : ℕ) (hj : 2^(depth k) ≤ j) : √(scale k) ≤ √((j:ℝ)+1) := by
        apply sqrt_le_sqrt
        have hscale : scale k ≤ (j:ℝ) := by unfold scale; exact_mod_cast hj
        linarith
      apply (le_div_iff₀ (scale_pos _)).mpr
      apply le_trans (mul_le_mul_of_nonneg_left _ (weight_nonneg ..)) hw
      rw [← Real.mul_self_sqrt (scale_pos k).le]
      exact mul_le_mul (hs _ hage.1) (hs _ hage.2) (sqrt_nonneg _) (sqrt_nonneg _)
    apply (sum_le_const _ _ (v*B) (fun e he ↦ mul_le_mul_of_nonneg_right (hterm e he) (Nat.cast_nonneg _))).trans
    exact (mul_le_mul_of_nonneg_right (hnbr d) (mul_nonneg hv (Nat.cast_nonneg _))).trans_eq (by unfold v rowBound; ring)
  · let N : ℝ := (2:ℝ)^k
    let F := 2*((k:ℝ)+3)*J / √N
    have hJ : 0 < J := zero_lt_one.trans_le h.one_le
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have hbound (d : Address) : ∑ e ∈ rowNbr P n S d, weight P d e * B / E66Far.testedProduct P d.1 (del d e) ≤
        (4*(M:ℝ)*B*F)*oldFactor P d := by
      apply (sum_le_const _ _ ((F*oldFactor P d)*B) _).trans
      · exact (mul_le_mul_of_nonneg_right (hnbr d) (mul_nonneg (mul_nonneg hF (oldFactor_nonneg ..)) (Nat.cast_nonneg _))).trans_eq (by ring)
      · intro e he
        obtain ⟨a,ha⟩ := mem_rowNbr.mp he
        obtain ⟨hs,rfl,rfl⟩ := mem_cell.mp ha
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right
          (saved_price (h.prices a hs).1 (h.prices a hs).2 hJ (h.tested a hs) hlo hi (ordered (hS hs)) (hq a hs)) (Nat.cast_nonneg _)
    rw [sum_colCap_by_rows]
    apply (sum_le_sum fun d _ ↦ hbound d).trans
    rw [← mul_sum]
    have hsum := sum_oldFactor (H := nearStart k) (fun a ha ↦ (lt_min_iff.mp (mem_Ico.mp (hS ha)).2).1)
      (fun a ha ↦ g.old a (mem_Ico.mp (hS ha)).1 ((ordered (hS ha)).trans ((Nat.sub_le ..).trans_lt hi)))
      (fun a ha ↦ (h.tags a ha).1) hq
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4*(M:ℝ)*B*F)).trans_eq
    have hN : N = scale k * nearStart k := by dsimp [N,scale]; exact_mod_cast (scale_mul_start g.depth_le).symm
    have hh : 0 < √(nearStart k:ℝ) := sqrt_pos_of_pos (by exact_mod_cast (pow_pos (by decide : 0 < 2) (k-depth k)))
    dsimp only [F]; rw [hN,sqrt_mul (scale_pos _).le]; unfold colBound
    field_simp [hh.ne',(sqrt_pos_of_pos (scale_pos k)).ne']; ring
end E66Medium
