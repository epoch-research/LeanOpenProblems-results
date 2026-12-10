import FormalConjecturesUtil

/-!
# From uniform wall strata and shrinking strict leaves to a scale-independent bound

Each instance has a prescribed *upper* scale. A support cut can call the same incidence
problem at scales at most half as large, and can instead send arbitrary selected flags to
wall nodes at the *same* scale but strictly smaller rank. The format and number of those
nodes may increase with all previous cutting parameters. This file separates the finite
wall recursion (including parameter order) from induction on the scale.

`goal t i b` can be an existential assertion returning private peel or clique records
with at most `b` uncharged flags; it need not be a pointwise numerical bound. The master
format `t` can be chosen *after* all finite-depth geometry parameters, but *before* the
inductive coefficient is chosen. In particular no a priori fixed loss in the master
format is raised to the number of scale inductions.
-/

namespace Erdos1083.Forest31

open scoped BigOperators

universe u v w

/-- `I` indexes full instances, `S` indexes intermediate support or witness strata, and
`T` indexes the required master format (e.g. a simultaneous bound on all peel degrees). -/
structure Problem (I : Type u) (S : Type v) (T : Type w) where
  radius : I → ℝ
  radius_one : ∀ i, 1 ≤ radius i
  goal : T → I → ℝ → Prop
  goal_mono : ∀ t i {b c : ℝ}, b ≤ c → goal t i b → goal t i c
  live : T → I → S → Prop
  mass : T → I → S → ℝ
  rank : S → ℕ
  format : S → ℕ

variable {I : Type u} {S : Type v} {T : Type w}

/-- The only same-problem calls available in a cutting forest at parent `i`. -/
def Problem.Smaller (P : Problem I S T) (p : ℝ) (t : T) (i : I) (K : ℝ) : Prop :=
  ∀ j, P.radius j ≤ P.radius i / 2 → P.goal t j (K * P.radius j ^ p)

/-- A local cut contract. `η` bounds the coefficient of the smaller-scale induction
hypothesis after discards/coverage and summation over all strict leaves of THIS cut.
There is no smallness requirement on the same-scale wall coefficient `W` or fanout `n`.
Both, and the child format `d'`, are chosen prior to the final master format `t` and to
the instance. The direct cost `C` and minimum usable parent scale `R₀` may depend on `t`.

The family of wall nodes is indexed by `Fin n'` so repetitions and overlapping endpoints
are allowed. No hidden global cap is being asserted for the individual wall nodes. -/
def Problem.Local {T : Type w} [Preorder T] (P : Problem I S T) (p : ℝ) : Prop :=
  ∀ h d : ℕ, ∀ η : ℝ, 0 < η →
    ∃ (t₀ : T) (d' n : ℕ) (W : ℝ), 0 ≤ W ∧
    ∀ t, t₀ ≤ t → ∃ (C R₀ : ℝ), 0 ≤ C ∧
    ∀ i, R₀ ≤ P.radius i → ∀ s, P.live t i s → P.rank s ≤ h → P.format s ≤ d →
    ∀ K : ℝ, 0 ≤ K → P.Smaller p t i K →
      ∃ (m : ℕ) (z : Fin m → S), m ≤ n ∧
        (∀ k, P.live t i (z k) ∧ P.rank (z k) < P.rank s ∧ P.format (z k) ≤ d') ∧
        P.mass t i s ≤ (C + η * K) * P.radius i ^ p + W * ∑ k, P.mass t i (z k)

/-- Uniformity after eliminating wall recursion: any positive coefficient on the actual
smaller-scale hypothesis is achievable with constants chosen in advance of the data. -/
def Problem.Folded {T : Type w} [Preorder T] (P : Problem I S T) (p : ℝ) (h d : ℕ)
    (η : ℝ) : Prop :=
  ∃ t₀ : T, ∀ t, t₀ ≤ t → ∃ (C R₀ : ℝ), 0 ≤ C ∧
    ∀ i, R₀ ≤ P.radius i → ∀ s, P.live t i s → P.rank s ≤ h → P.format s ≤ d →
    ∀ K : ℝ, 0 ≤ K → P.Smaller p t i K →
      P.mass t i s ≤ (C + η * K) * P.radius i ^ p

/-- Eliminate all same-scale walls. Choose cut constants for a stratum first, and make
*its* wall successor coefficients small relative to the resulting fanout. This works
uniformly when descendant formats depend on every previous cut. -/
theorem Problem.folded_of_local [SemilatticeSup T] (P : Problem I S T) (p : ℝ)
    (cut : P.Local p) (h d : ℕ) (η : ℝ) (he : 0 < η) : P.Folded p h d η := by
  induction h generalizing d η with
  | zero =>
    obtain ⟨t₀, _, _, W, _, hc⟩ := cut 0 d η he
    refine ⟨t₀, fun t ht => ?_⟩
    obtain ⟨C, R₀, hC, hc⟩ := hc t ht
    refine ⟨C, R₀, hC, fun i hi s hs hh hd K hK hrec => ?_⟩
    obtain ⟨m, z, _, hz, hb⟩ := hc i hi s hs hh hd K hK hrec
    have hm : m = 0 := by
      by_contra hn
      have := (hz ⟨0, Nat.pos_of_ne_zero hn⟩).2.1
      omega
    subst m
    simpa using hb
  | succ h ih =>
    obtain ⟨t₀, d', n, W, hW, hc₀⟩ := cut (h+1) d (η/2) (by positivity)
    let B : ℝ := W * n
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let η' : ℝ := η / (2 * (B+1))
    have hep : 0 < η' := by dsimp [η']; positivity
    have hcoef : B * η' ≤ η / 2 := by
      have heq : (B+1) * η' = η / 2 := by
        dsimp [η']; field_simp
      exact (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+1) hep.le).trans_eq heq
    obtain ⟨t₁, hc₁⟩ := ih d' η' hep
    refine ⟨t₀ ⊔ t₁, fun t ht => ?_⟩
    obtain ⟨C₀, R₀, hp₀, hc₀⟩ := hc₀ t (le_trans le_sup_left ht)
    obtain ⟨C₁, R₁, hp₁, hc₁⟩ := hc₁ t (le_trans le_sup_right ht)
    refine ⟨C₀+B*C₁, max R₀ R₁, by positivity, fun i hi s hs hh hd K hK hrec => ?_⟩
    obtain ⟨m,z,hm,hz,hb⟩ := hc₀ i ((le_max_left ..).trans hi) s hs hh hd K hK hrec
    have hpow := Real.rpow_nonneg ((zero_le_one.trans (P.radius_one i))) p
    let R := P.radius i ^ p
    have hz' (k : Fin m) : P.mass t i (z k) ≤ (C₁+η'*K)*R := by
      obtain ⟨hl, hh', hd'⟩ := hz k
      exact hc₁ i ((le_max_right ..).trans hi) (z k) hl (by omega) hd' K hK hrec
    have htt : 0 ≤ (C₁+η'*K)*R := by dsimp [R]; positivity
    have hw : W * ∑ k, P.mass t i (z k) ≤ B * ((C₁+η'*K)*R) := calc
      _ ≤ W * ∑ _k : Fin m, ((C₁+η'*K)*R) := by gcongr with k; exact hz' k
      _ = (W * m) * ((C₁+η'*K)*R) := by simp [nsmul_eq_mul, mul_assoc]
      _ ≤ B * ((C₁+η'*K)*R) := by dsimp [B]; gcongr
    change P.mass t i s ≤ (C₀+B*C₁+η*K)*R
    have hx := mul_le_mul_of_nonneg_right hcoef hK
    have hm' : (C₀+η/2*K)+B*(C₁+η'*K) ≤ C₀+B*C₁+η*K := by linarith only [hx]
    calc
      _ ≤ (C₀+η/2*K)*R + W * ∑ k, P.mass t i (z k) := hb
      _ ≤ (C₀+η/2*K)*R + B*((C₁+η'*K)*R) := add_le_add le_rfl hw
      _ = ((C₀+η/2*K)+B*(C₁+η'*K))*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm' hpow


/-- Bounded parent scales can be paid trivially. The coefficient is allowed to depend on
both the prescribed master format and the finite upper bound on the scale. -/
def Problem.Bounded (P : Problem I S T) (p : ℝ) (t : T) : Prop :=
  ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P.radius i ≤ b → P.goal t i (C * P.radius i ^ p)

/-- Single-regime scale induction. The child hypothesis is allowed on every input up to
half the actual PARENT scale, including underfull instances. -/
theorem Problem.close_scale (P : Problem I S T) (p : ℝ) (t : T) (small : P.Bounded p t)
    (C R₀ : ℝ) (hc : 0 ≤ C)
    (step : ∀ i, R₀ ≤ P.radius i → ∀ K : ℝ, 0 ≤ K → P.Smaller p t i K →
      P.goal t i ((C + K / 2) * P.radius i ^ p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, P.goal t i (K * P.radius i ^ p) := by
  obtain ⟨C₀, hC₀, hbase⟩ := small R₀
  let K := 1 + C₀ + 2*C
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, fun i => ?_⟩
  induction i using (measure (fun i => ⌊P.radius i⌋₊)).wf.induction with
  | h i ih =>
    have hp := Real.rpow_nonneg (zero_le_one.trans (P.radius_one i)) p
    by_cases hs : P.radius i ≤ R₀
    · exact P.goal_mono t i (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hp) (hbase i hs)
    · apply P.goal_mono t i (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : C + K/2 ≤ K) hp)
      apply step i (le_of_not_ge hs) K hK.le
      intro j hj
      apply ih j
      change ⌊P.radius j⌋₊ < ⌊P.radius i⌋₊
      apply Nat.succ_le_iff.mp
      apply (Nat.le_floor_iff (zero_le_one.trans (P.radius_one i))).mpr
      rw [Nat.cast_succ]
      linarith only [Nat.floor_le (zero_le_one.trans (P.radius_one j)), P.radius_one j, hj]

/-- Link the numerical forests to the possibly existential full-instance goal.
One initial complete-rectangle charge and a bounded number of chart or stratum counts
are allowed. The root format and number (or coverage reciprocal) are selected independently
of the master format; the final additive preprocessing bill need not be. -/
def Problem.Root {T : Type w} [Preorder T] (P : Problem I S T) (p : ℝ) : Prop :=
  ∃ (t₀ : T) (h d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ t, t₀ ≤ t →
    ∃ (C R₀ : ℝ), 0 ≤ C ∧ ∀ i, R₀ ≤ P.radius i → ∀ Z : ℝ, 0 ≤ Z →
      (∀ s, P.live t i s → P.rank s ≤ h → P.format s ≤ d → P.mass t i s ≤ Z * P.radius i ^ p) →
        P.goal t i ((C + B * Z) * P.radius i ^ p)

/-- The global induction for a fixed outer type: one master format threshold works before
ANY instance is supplied, and at every permitted master format the coefficient is uniform
across scales, including all proper-support and exceptional-witness descendants. -/
theorem Problem.uniform_bound [SemilatticeSup T] (P : Problem I S T) (p : ℝ)
    (cut : P.Local p) (root : P.Root p) (small : ∀ t, P.Bounded p t) :
    ∃ t₀ : T, ∀ t, t₀ ≤ t → ∃ K : ℝ, 0 < K ∧ ∀ i, P.goal t i (K * P.radius i ^ p) := by
  obtain ⟨tr,h,d,B,hB,hroot⟩ := root
  let η := 1 / (2*(B+1))
  have he : 0 < η := by dsimp [η]; positivity
  have hm : B * η ≤ 1/2 := by
    have h : (B+1)*η = 1/2 := by dsimp [η]; field_simp
    exact (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+1) he.le).trans_eq h
  obtain ⟨tf,hfold⟩ := P.folded_of_local p cut h d η he
  refine ⟨tr ⊔ tf, fun t ht => ?_⟩
  obtain ⟨Cr,Rr,hCr,hroot⟩ := hroot t (le_trans le_sup_left ht)
  obtain ⟨Cf,Rf,hCf,hfold⟩ := hfold t (le_trans le_sup_right ht)
  apply P.close_scale p t (small t) (Cr+B*Cf) (max Rr Rf) (by positivity)
  intro i hi K hK hs
  have H := hroot i ((le_max_left ..).trans hi) (Cf+η*K) (by positivity)
    (fun s hl hh hd => hfold i ((le_max_right ..).trans hi) s hl hh hd K hK hs)
  apply P.goal_mono t i _ H
  have hcoef : Cr+B*(Cf+η*K) ≤ Cr+B*Cf+K/2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hK]
  exact mul_le_mul_of_nonneg_right hcoef <| Real.rpow_nonneg (zero_le_one.trans (P.radius_one i)) _

/-- Accounting adapter for one geometric cut. `f` may be just the fraction covered by a
witness chart minus the fraction discarded by the heavy-cell tests. All direct costs,
including promotions priced by outer induction, enter the additive bill independently of `K`.
`pow` is typically `R^p`, `v j` typically the strict leaf's prescribed radius to power `p`.
No caps on the wall list or on the numbers of occurrences are smuggled into this lemma. -/
theorem cut_account {J Z : Type*} (strict : Finset J) (wall : Finset Z)
    (E W : ℝ) (strictMass c v : J → ℝ) (wallMass : Z → ℝ) (f η C C' K pow : ℝ)
    (hf : 0 < f) (hK : 0 ≤ K) (hp : 0 ≤ pow)
    (cover : f*E ≤ C*pow + ∑ j ∈ strict, strictMass j + W*∑ z ∈ wall, wallMass z)
    (cost : ∀ j ∈ strict, strictMass j ≤ c j * pow + K * v j)
    (localCost : ∑ j ∈ strict, c j ≤ C') (coeff : ∑ j ∈ strict, v j ≤ f*η*pow) :
    E ≤ ((C+C')/f + η*K)*pow + (W/f)*∑ z ∈ wall, wallMass z := by
  have h : ∑ j ∈ strict, strictMass j ≤ C'*pow + K*(f*η*pow) := calc
    _ ≤ ∑ j ∈ strict, (c j * pow + K * v j) := Finset.sum_le_sum cost
    _ = (∑ j ∈ strict, c j)*pow + K*∑ j ∈ strict, v j := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right localCost hp) (mul_le_mul_of_nonneg_left coeff hK)
  apply (mul_le_mul_iff_right₀ hf).mp
  calc
    f * E ≤ _ := cover
    _ ≤ C*pow + (C'*pow+K*(f*η*pow)) + W*∑ z ∈ wall, wallMass z := by linarith only [h]
    _ = f*(((C+C')/f+η*K)*pow + (W/f)*∑ z ∈ wall, wallMass z) := by field_simp; ring

end Erdos1083.Forest31
