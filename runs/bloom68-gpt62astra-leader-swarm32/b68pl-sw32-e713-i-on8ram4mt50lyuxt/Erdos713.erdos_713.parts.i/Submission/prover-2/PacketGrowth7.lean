import Mathlib

/-! # Extremal-law growth of the endpoint relation for doubled three-paths

Pure-power upper bounds for `ex(m,H)` bound every third neighborhood entry by
`O(Δ^α)`. At density `n^(α-1)`, the ratio `d³ / O(Δ^α)` is at least a constant
times `n^(3/4)` whenever the conjectured exponent is in `[3/2,2)`. The
bounds here are uniform over all hosts on `n` vertices, after the forbidden
graph (and all constants except the order `n`) have been fixed.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical
namespace Erdos713.PacketGrowth

variable {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Size of the link of length-three walks starting at `x` and ending at `l`. -/
def walk3 (G : SimpleGraph V) [DecidableRel G.Adj] (x l : V) : ℕ :=
    ∑ p ∈ G.neighborFinset l, (G.neighborFinset p ∩ G.neighborFinset x).card

/-- The directed `A×B` edge count is at most twice the edge count of the
subgraph on `A ∪ B`, even if the sets meet. -/
theorem local_count_le_extremalNumber (hG : H.Free G) (A B : Finset V) :
    (∑ p ∈ A, (G.neighborFinset p ∩ B).card) ≤ 2 * extremalNumber (A ∪ B).card H := by
  classical
  let S := A ∪ B
  have hB : B ⊆ S := subset_union_right
  have hA : A ⊆ S := subset_union_left
  have hAJ (p : V) : (G.neighborFinset p ∩ B).card ≤ (G.neighborFinset p ∩ S).card :=
    card_le_card (inter_subset_inter_left hB)
  have eS (w : S) : (G.neighborFinset w.val ∩ S).card = (G.induce (S : Set V)).degree w := by
    have eqc := (congrArg Finset.card (G.map_neighborFinset_induce (s := (S : Set V)) w)).symm
    simp only [card_map, card_neighborFinset_eq_degree] at eqc
    convert! eqc using 1
    · simp
    · congr 1; exact Subsingleton.elim _ _
  have hF : H.Free (G.induce (S : Set V)) := fun h ↦ hG (h.trans ⟨Copy.induce G _⟩)
  calc
    _ ≤ ∑ p ∈ A, (G.neighborFinset p ∩ S).card := sum_le_sum fun p _ ↦ hAJ p
    _ ≤ ∑ p ∈ S, (G.neighborFinset p ∩ S).card := sum_le_sum_of_subset hA
    _ = ∑ w : S, (G.induce (S : Set V)).degree w := by
      rw [← sum_coe_sort S (fun p : V ↦ (G.neighborFinset p ∩ S).card)]
      exact sum_congr rfl fun w _ ↦ eS w
    _ = 2 * (G.induce (S : Set V)).edgeFinset.card := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
    _ ≤ _ := by simpa [S] using Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber hF)

theorem walk3_le_extremalNumber (hG : H.Free G) (x l : V) :
    walk3 G x l ≤ 2 * extremalNumber (G.neighborFinset l ∪ G.neighborFinset x).card H :=
  local_count_le_extremalNumber hG _ _

/-- If a numerical upper bound holds only eventually, first absorb the (fixed)
small orders in its constant. The separate `0` case avoids needing monotonicity
of `ex(n,H)` when `H` has isolated vertices. -/
theorem all_order_envelope {f : ℕ → ℝ} (hzero : f 0 ≤ 0) {a : ℝ} (ha : 0 ≤ a)
    (h : f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ a) : ∃ B : ℝ, 0 < B ∧
      ∀ n : ℕ, f n ≤ B * (n : ℝ)^a := by
  obtain ⟨C,hCpos,hC⟩ := h.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC.bound
  let M : ℝ := ∑ i ∈ range N, |f i|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨C+M,by linarith,fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · calc
      f n ≤ ‖f n‖ := le_abs_self _
      _ ≤ C * ‖(n:ℝ)^a‖ := hN n hn
      _ ≤ (C+M) * (n:ℝ)^a := by
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        gcongr; exact le_add_of_nonneg_right hM
  by_cases hz : n=0
  · subst n; exact hzero.trans (by positivity)
  have hnone : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hM' : |f n| ≤ M := by
    dsimp [M]; exact single_le_sum (fun i _ ↦ abs_nonneg (f i)) (mem_range.mpr (by omega))
  have hp : 1 ≤ (n:ℝ)^a := Real.one_le_rpow hnone ha
  calc
    f n ≤ |f n| := le_abs_self _
    _ ≤ M := hM'
    _ ≤ C+M := le_add_of_nonneg_left hCpos.le
    _ ≤ (C+M) * (n:ℝ)^a := le_mul_of_one_le_right (by linarith) hp

theorem extremalNumber_zero (H : SimpleGraph U) : extremalNumber 0 H = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← Fintype.card_fin 0,extremalNumber_le_iff]
  intro R _ _
  simp [show R = ⊥ from Subsingleton.elim _ _]

/-- A hypothetical pure law implies a uniform coefficient for all local length-three
walk counts in all forbidden-free graphs. The constant may depend arbitrarily on H. -/
theorem exists_walk3_cap {a c : ℝ} (ha : 0 ≤ a) (hc : c ≠ 0)
    (h : IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
       (fun n : ℕ ↦ c * (n : ℝ)^a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {W : Type*} [Fintype W] [DecidableEq W]
      (R : SimpleGraph W) [DecidableRel R.Adj], H.Free R → ∀ (x l : W) (D : ℕ),
      R.degree x ≤ D → R.degree l ≤ D → (walk3 R x l : ℝ) ≤ B * (D:ℝ)^a := by
  have hh := (isBigO_const_mul_right_iff hc).mp h.isBigO
  obtain ⟨K,hK,hupper⟩ := all_order_envelope (a := a) (by simp [extremalNumber_zero]) ha hh
  refine ⟨2*K*(2:ℝ)^a,by positivity,?_⟩
  intro W _ _ R _ hR x l D hx hl
  have hcS : (R.neighborFinset l ∪ R.neighborFinset x).card ≤ 2*D :=
    (card_union_le _ _).trans (by simpa only [card_neighborFinset_eq_degree] using show R.degree l + R.degree x ≤ 2*D by omega)
  have hrS : (((R.neighborFinset l ∪ R.neighborFinset x).card:ℕ):ℝ) ≤ 2*D := by exact_mod_cast hcS
  calc
    _ ≤ 2 * (extremalNumber (R.neighborFinset l ∪ R.neighborFinset x).card H : ℝ) := by exact_mod_cast walk3_le_extremalNumber hR x l
    _ ≤ 2 * (K * (((R.neighborFinset l ∪ R.neighborFinset x).card : ℕ) : ℝ)^a) := (mul_le_mul_of_nonneg_left (hupper _) (by positivity))
    _ ≤ 2 * (K * (2 * (D : ℝ))^a) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Nat.cast_nonneg _)]; ring

/-- On natural orders every fixed scaled lower power is eventually bounded by
a larger one with any specified positive leading coefficient. -/
theorem eventually_rpow_scale_le {a b K L : ℝ} (hab : a < b) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^a ≤ L*(n:ℝ)^b := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (K/L), eventually_ge_atTop (1:ℕ)] with n hN hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from hn)
  have hk : K ≤ L*(n:ℝ)^(b-a) := by
    convert! (div_le_iff₀ hL).mp hN using 1; ring
  calc
    _ ≤ L*(n:ℝ)^(b-a)*(n:ℝ)^a := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hnp]; ring_nf

private lemma pwr_ints {x p : ℝ} (hx : 0 ≤ x) :
    x^(3*p) = (x^p)^3 ∧ x^(2*p) = (x^p)^2 := by
  constructor
  · simpa only [mul_comm p, Nat.cast_ofNat] using Real.rpow_mul_natCast hx p 3
  · simpa only [mul_comm p, Nat.cast_ofNat] using Real.rpow_mul_natCast hx p 2

/-- Analytic interface for the finite packet estimate. Put `p = α−1`, where
`α` is the hypothesized extremal exponent. The degrees after trimming are in
`[A n^p, C n^p]`, and `B Δ^(1+p)` bounds third-walk fibers. `g` counts
robust endpoints from the start in question. The term `q n Δ` includes both
singleton turns and the cutoff error at blockers (e.g. `q=1+2hθ`); the finite
residual `J(Δ²+ΔP)` subsumes both forms of the discarded heavy-tail count.
At the critical exponent we request a coefficient gap; above criticality it
is automatic. -/
theorem eventual_packet_growth {p A C B J q : ℝ} (hp₁ : 1/2 ≤ p) (hp₂ : p < 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hJ : 0 ≤ J) (hq : 0 ≤ q)
    (hcritical : p = 1/2 → 4 * q * C ≤ A^3) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ d Δ P g : ℝ,
       A*(n:ℝ)^p ≤ d → 0 ≤ Δ → Δ ≤ C*(n:ℝ)^p →
       0 ≤ P → P ≤ B*Δ^(p+1) → 0 ≤ g →
       d^3 ≤ g*P + q*n*Δ + J*(Δ^2 + Δ*P) →
       κ*(n:ℝ)^(3/4:ℝ) ≤ g := by
  let K := B * C^(p+1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hp : 0 < p := by linarith
  have hpow : 0 < A^3 := by positivity
  have htail : ∀ᶠ n : ℕ in atTop, q*C*(n:ℝ)^(1+p) ≤ (A^3/4)*(n:ℝ)^(3*p) := by
    by_cases he : p=1/2
    · have h := hcritical he
      exact Eventually.of_forall fun n ↦ by
        rw [show 1+p=3*p by linarith]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    · exact eventually_rpow_scale_le (by have : 1/2 < p := lt_of_le_of_ne hp₁ (Ne.symm he); linarith) (by positivity)
  have hE₁ : ∀ᶠ n : ℕ in atTop, (J*C^2)*(n:ℝ)^(2*p) ≤ (A^3/8)*(n:ℝ)^(3*p) :=
    eventually_rpow_scale_le (by linarith) (by positivity)
  have hE₂ : ∀ᶠ n : ℕ in atTop, (J*C*K)*(n:ℝ)^(p+p*(p+1)) ≤ (A^3/8)*(n:ℝ)^(3*p) :=
    eventually_rpow_scale_le (by nlinarith [mul_pos hp (sub_pos.mpr hp₂)]) (by positivity)
  refine ⟨(A^3/2)/K,by positivity,?_⟩
  filter_upwards [htail,hE₁,hE₂,eventually_ge_atTop (1:ℕ)] with n ht h1 h2 hn
  intro d Δ P g hd hΔ' hΔ hP' hP hg hb
  let x : ℝ := (n:ℝ)
  have hx₁ : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have ha' : 0 ≤ p+1 := by linarith
  change A*x^p ≤ d at hd
  change Δ ≤ C*x^p at hΔ
  change d^3 ≤ g*P+q*x*Δ+J*(Δ^2+Δ*P) at hb
  change q*C*x^(1+p) ≤ (A^3/4)*x^(3*p) at ht
  change J*C^2*x^(2*p) ≤ (A^3/8)*x^(3*p) at h1
  change J*C*K*x^(p+p*(p+1)) ≤ (A^3/8)*x^(3*p) at h2
  change A^3/2/K*x^(3/4:ℝ) ≤ g
  have hp' : P ≤ K*x^(p*(p+1)) := calc
    P ≤ B*(C*x^p)^(p+1) := hP.trans (by gcongr)
    _ = _ := by rw [Real.mul_rpow hC.le (by positivity), Real.rpow_mul hx.le]; simp only [K]; ring
  have Hd : A^3*x^(3*p) ≤ d^3 := by
    rw [(pwr_ints hx.le).1, ← mul_pow]; gcongr
  have Hn : q*x*Δ ≤ (A^3/4)*x^(3*p) := calc
    _ ≤ q*x*(C*x^p) := by gcongr
    _ = q*C*x^(1+p) := by rw [Real.rpow_add hx, Real.rpow_one]; ring
    _ ≤ _ := ht
  have He₁ : J*Δ^2 ≤ (A^3/8)*x^(3*p) := calc
    _ ≤ J*(C*x^p)^2 := by gcongr
    _ = J*C^2*x^(2*p) := by rw [(pwr_ints hx.le).2]; ring
    _ ≤ _ := h1
  have He₂ : J*(Δ*P) ≤ (A^3/8)*x^(3*p) := calc
    _ ≤ J*((C*x^p)*(K*x^(p*(p+1)))) := by gcongr
    _ = J*C*K*x^(p+p*(p+1)) := by rw [Real.rpow_add hx]; ring
    _ ≤ _ := h2
  have HG : (A^3/2)*x^(3*p) ≤ g*(K*x^(p*(p+1))) := by
    have hgp := mul_le_mul_of_nonneg_left hp' hg
    nlinarith [Hd.trans hb]
  have hexp : (3/4:ℝ) ≤ p*(2-p) := by
    nlinarith [mul_nonneg (show 0 ≤ p-1/2 by linarith) (show 0 ≤ 3/2-p by linarith)]
  calc
    _ ≤ A^3/2/K*x^(p*(2-p)) := by gcongr
    _ ≤ g := by
      rw [show 3*p=(p*(2-p))+p*(p+1) by ring, Real.rpow_add hx] at HG
      have HH : (A^3/2*x^(p*(2-p)))*x^(p*(p+1)) ≤ (g*K)*x^(p*(p+1)) := by linarith only [HG]
      have HH' := (le_of_mul_le_mul_right HH (Real.rpow_pos_of_pos hx _))
      calc
        _ = (A^3/2*x^(p*(2-p)))/K := by ring
        _ ≤ g := (div_le_iff₀ hK).mpr HH'

end Erdos713.PacketGrowth
