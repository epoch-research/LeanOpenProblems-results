import Submission.SpiderUpperPower

/-!
# Jiang--Qiu parameters and the two length-four seeds

The paper's `s` is `B+1` here. `none` labels the short leg and `some i`
labels each of the `B=s-1` long legs. Every length, edge count, power order,
and exponent below refers to the actual constructed graph.

This file proves the `t=1` upper endpoint only. It does not assert the general
Jiang--Qiu upper theorem or either length-four seed upper for `t≥2`.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset RootedGraph Filter Asymptotics

/-- Internal arm lengths for the vector `(b,k,...,k)` with `B` long legs. -/
def profile (B b k : ℕ) : Option (Fin B) → ℕ
  | none => b-1
  | some _ => k-1

/-- The actual leaf-rooted spider `S^(B+1)_(b,k)`. -/
abbrev target (B b k : ℕ) := spider (profile B b k)

/-- All and only the ordinary rooted-power vertices. -/
abbrev PowerVertex (B b k t : ℕ) :=
  Option (Fin B) ⊕ (Fin t × CoreVertex (profile B b k))

abbrev targetPower (B b k t : ℕ) := power (target B b k) (Fin t)

@[simp] theorem profile_sum (B b k : ℕ) :
    (∑ i : Option (Fin B), profile B b k i) = (b-1)+B*(k-1) := by
  simp [Fintype.sum_option, profile, Nat.add_comm]

theorem short_leg_length (B b k : ℕ) (hb : 1 ≤ b) :
    profile B b k none + 1 = b := by simp only [profile]; omega

theorem long_leg_length (B b k : ℕ) (hk : 1 ≤ k) (i : Fin B) :
    profile B b k (some i) + 1 = k := by simp only [profile]; omega

@[simp] theorem root_count (B : ℕ) : Fintype.card (Option (Fin B)) = B+1 := by simp

theorem target_nonroot_count (B b k : ℕ) (hb : 1 ≤ b) :
    Fintype.card (CoreVertex (profile B b k)) = b+B*(k-1) := by
  rw [card_core, profile_sum]
  omega

theorem target_edge_count (B b k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    (target B b k).edgeFinset.card = B*k+b := by
  rw [spider_edge_count]
  simp only [Fintype.sum_option, profile]
  have hb' : b-1+1 = b := by omega
  have hk' : k-1+1 = k := by omega
  simp [hb',hk',Nat.add_comm]

theorem target_power_order (B b k t : ℕ) (hb : 1 ≤ b) :
    Fintype.card (PowerVertex B b k t) = B+1+t*(b+B*(k-1)) := by
  simp only [PowerVertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    root_count,target_nonroot_count B b k hb]

theorem target_power_edges (B b k t : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    (targetPower B b k t).edgeFinset.card = t*(B*k+b) := by
  rw [card_edgeFinset_power _ (spider_rootsIndependent _),Fintype.card_fin,
    target_edge_count B b k hb hk]

/-- Fin wrapper on the simplified, literal number of power vertices. -/
def targetPowerFin (B b k t : ℕ) (hb : 1 ≤ b) :
    SimpleGraph (Fin (B+1+t*(b+B*(k-1)))) :=
  (targetPower B b k t).overFin (target_power_order B b k t hb)

def targetPowerFinIso (B b k t : ℕ) (hb : 1 ≤ b) :
    targetPower B b k t ≃g targetPowerFin B b k t hb :=
  (targetPower B b k t).overFinIso (target_power_order B b k t hb)

@[simp] theorem targetPowerFin_extremal (B b k t n : ℕ) (hb : 1 ≤ b) :
    extremalNumber n (targetPowerFin B b k t hb) = extremalNumber n (targetPower B b k t) :=
  (extremalNumber_congr_right (targetPowerFinIso B b k t hb)).symm

theorem targetPower_isBipartite (B b k t : ℕ) : (targetPower B b k t).IsBipartite :=
  power_isBipartite _ _

theorem targetPowerFin_isBipartite (B b k t : ℕ) (hb : 1 ≤ b) :
    (targetPowerFin B b k t hb).IsBipartite :=
  (targetPower_isBipartite B b k t).of_hom (targetPowerFinIso B b k t hb).symm.toHom

/-- The increment in Theorem `thm:subdivision-bound` of arXiv:1908.02385. -/
def beta (B b k : ℕ) : ℝ := (B : ℝ) / ((B : ℝ)*k+b)

theorem beta_pos (B b k : ℕ) (hB : 1 ≤ B) (hb : 1 ≤ b) : 0 < beta B b k := by
  unfold beta
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  positivity

theorem beta_lt_one (B b k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) : beta B b k < 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  unfold beta
  apply (div_lt_one (by positivity)).mpr
  nlinarith

/-- The two usual exponent formulae agree for THIS rooted graph. -/
theorem target_exponent (B b k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    2 - (Fintype.card (CoreVertex (profile B b k)) : ℝ) /
      (target B b k).edgeFinset.card = 1+beta B b k := by
  rw [target_nonroot_count B b k hb,target_edge_count B b k hb hk]
  have he : b+B*(k-1)+B = B*k+b := by
    have hk' : k-1+1 = k := by omega
    calc
      b+B*(k-1)+B = B*(k-1+1)+b := by ring
      _ = _ := by rw [hk']
  have he' : (b : ℝ)+(B : ℝ)*(k-1 : ℕ)+B = (B : ℝ)*k+b := by exact_mod_cast he
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd : (B : ℝ)*k+b ≠ 0 := ne_of_gt (by positivity)
  push_cast
  unfold beta
  field_simp
  nlinarith

/-- Monotonicity of the scale on positive natural orders. -/
theorem rpow_scale_mono {α γ : ℝ} (h : α ≤ γ) :
    IsBigO atTop (fun n : ℕ => (n : ℝ)^α) (fun n : ℕ => (n : ℝ)^γ) := by
  apply isBigO_iff'.mpr
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
    Real.rpow_le_rpow_of_exponent_le hn' h

/-- Every spider has the requested power upper at the tree endpoint `t=1`.
This is NOT the missing assertion for every positive `t`. -/
theorem target_one_power_upper (B b k : ℕ) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n (targetPower B b k 1) : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+beta B b k)) := by
  exact (one_power_upper (profile B b k)).trans
    (rpow_scale_mono (by
      have h : 0 ≤ beta B b k := by unfold beta; positivity
      linarith))

theorem target_one_power_fin_upper (B b k : ℕ) (hb : 1 ≤ b) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n (targetPowerFin B b k 1 hb) : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+beta B b k)) := by
  simpa only [targetPowerFin_extremal] using target_one_power_upper B b k

/-- First requested family: `(1,4,...,4)`, with B long legs. -/
abbrev seedOne (B : ℕ) := target B 1 4
/-- Second requested family: `(2,4,...,4)`, with B long legs. -/
abbrev seedTwo (B : ℕ) := target B 2 4

@[simp] theorem seedOne_edges (B : ℕ) : (seedOne B).edgeFinset.card = 4*B+1 := by
  simpa [Nat.mul_comm] using target_edge_count B 1 4 (by omega) (by omega)
@[simp] theorem seedTwo_edges (B : ℕ) : (seedTwo B).edgeFinset.card = 4*B+2 := by
  simpa [Nat.mul_comm] using target_edge_count B 2 4 (by omega) (by omega)
@[simp] theorem seedOne_nonroots (B : ℕ) :
    Fintype.card (CoreVertex (profile B 1 4)) = 3*B+1 := by
  simpa [Nat.mul_comm,Nat.add_comm] using target_nonroot_count B 1 4 (by omega)
@[simp] theorem seedTwo_nonroots (B : ℕ) :
    Fintype.card (CoreVertex (profile B 2 4)) = 3*B+2 := by
  simpa [Nat.mul_comm,Nat.add_comm] using target_nonroot_count B 2 4 (by omega)

@[simp] theorem seedOne_beta (B : ℕ) : beta B 1 4 = (B : ℝ)/(4*B+1) := by
  simp [beta,mul_comm]
@[simp] theorem seedTwo_beta (B : ℕ) : beta B 2 4 = (B : ℝ)/(4*B+2) := by
  simp [beta,mul_comm]

/-- The actual seed used for the written 25/79 upper has increment 7/29,
not 25/79. Later grafts, not a change of the seed, account for the latter. -/
theorem lowbeta_seed_counts :
    Fintype.card (Option (Fin 7)) = 8 ∧
    Fintype.card (CoreVertex (profile 7 1 4)) = 22 ∧
    (seedOne 7).edgeFinset.card = 29 ∧ beta 7 1 4 = 7/29 := by
  simp only [root_count,seedOne_nonroots,seedOne_edges,seedOne_beta]
  norm_num

end Erdos571.SpiderUpper
