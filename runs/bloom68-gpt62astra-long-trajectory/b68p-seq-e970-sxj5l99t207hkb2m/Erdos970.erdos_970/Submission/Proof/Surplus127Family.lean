import Submission.Proof.Surplus127Divisors
import Submission.Proof.Supply126Readout

/-! The fixed numerical family and its literal indices. `t=1` is a sentinel,
not a designated factor at modulus one. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 Brun
noncomputable section

structure Family where
  T : Finset ℕ
  D : Finset ℕ
  S : Finset ℕ
  Q : Finset ℕ
  P : Finset ℕ
  r : ℕ
  Z : ℕ
  X : ℝ
  W : ℝ
  banks : Banks T D S Q P
  hZ : (Z:ℝ) ≤ X
  hW : 1 ≤ W

namespace Family
variable (F : Family)
abbrev O := ordinary F.Z
abbrev A := extra F.T F.D F.S F.Q F.P F.r F.X F.W
abbrev J := combined F.T F.D F.S F.Q F.P F.r F.Z F.X F.W
abbrev names := Supply126.names F.T F.D F.S F.Q F.P F.r F.X F.W
def cap := ⌊2*F.X*F.W⌋₊
def rest (a : Name) := remainder F.S F.r a.2.2
def slotProd (a : Name) := (slots F.S F.r a.2.2).prod
def block (a : Name) := a.1*(a.2.1*F.slotProd a)
def left (d : ℕ) := flat F.O d + flat F.J d

theorem X_nonneg : 0 ≤ F.X := (Nat.cast_nonneg F.Z).trans F.hZ
theorem Osub : F.O ⊆ F.J := subset_union_left
theorem Asub : F.A ⊆ F.J := subset_union_right
theorem disj : Disjoint F.O F.A := by
  apply disjoint_left.mpr; intro j hj ha
  have hz : (j:ℝ) ≤ F.Z := Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hj).1).2
  exact (not_lt_of_ge (hz.trans F.hZ)) (extra_spec F.banks F.X_nonneg ha).2.1

theorem mem_cap {j : ℕ} (hj : j ∈ F.J) : j ∈ ordinary F.cap := combined_subset F.banks F.hZ F.hW hj
theorem sf {j : ℕ} (hj : j ∈ F.J) : Squarefree j := (mem_filter.mp (F.mem_cap hj)).2
theorem le_cap {j : ℕ} (hj : j ∈ F.J) : j ≤ F.cap := (mem_Ioc.mp (mem_filter.mp (F.mem_cap hj)).1).2

theorem name_mem {a : Name} (ha : a ∈ F.names) : column a ∈ F.J := F.Asub (mem_image_of_mem _ ha)
theorem name_sf {a : Name} (ha : a ∈ F.names) : Squarefree (column a) := F.sf (F.name_mem ha)
theorem factor {a : Name} (ha : a ∈ F.names) : column a = F.rest a * F.block a := by
  rw [column_factorization F.banks (eligible_name F.X_nonneg ha)]; unfold rest block slotProd; ring

theorem factor_spec {a : Name} (ha : a ∈ F.names) : (F.rest a).Coprime (F.block a) ∧ Squarefree (F.rest a) ∧ Squarefree (F.block a) :=
  Nat.squarefree_mul_iff.mp (F.factor ha ▸ F.name_sf ha)

theorem name_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ j ∈ F.A, f j = ∑ a ∈ F.names, f (column a) :=
  sum_image (fun _ ha _ ha' => column_inj F.banks (eligible_name F.X_nonneg ha) (eligible_name F.X_nonneg ha'))

theorem dvd_column {a : Name} (ha : a ∈ F.names) {e g : ℕ} (he : e ∈ (F.rest a).divisors) (hg : g ∈ (F.block a).divisors) : e*g ∣ column a := by
  rw [F.factor ha]; exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors he) (Nat.dvd_of_mem_divisors hg)

theorem div_spec {d : ℕ} (hd : d ∈ divs F.J) : 0 < d ∧ d ≤ F.cap ∧ Squarefree d := by
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hd
  exact ⟨Nat.pos_of_mem_divisors hh,(Nat.le_of_dvd (F.sf hj).ne_zero.bot_lt (Nat.dvd_of_mem_divisors hh)).trans (F.le_cap hj),
    (F.sf hj).squarefree_of_dvd (Nat.dvd_of_mem_divisors hh)⟩

theorem div_sub : divs F.O ⊆ divs F.J := by
  intro d hd; obtain ⟨j,hj,h⟩ := mem_biUnion.mp hd
  exact mem_biUnion.mpr ⟨j,F.Osub hj,h⟩

abbrev Mix := Sigma fun _ : ℕ × Name => ℕ × ℕ
abbrev Index := (ℕ × ℕ) ⊕ Mix
def ordI := divs F.O ×ˢ divs F.O
def mixI : Finset Mix := (divs F.J ×ˢ F.names).sigma fun i => (F.rest i.2).divisors ×ˢ (F.block i.2).divisors
def indices := F.ordI.disjSum F.mixI
def coeff : Index → ℝ
  | .inl (d,c) => flat F.O d * flat F.O c
  | .inr ⟨(d,a),e,g⟩ => F.left d * single (F.rest a) e * single (F.block a) g

def cond : Index → ℕ
  | .inl (d,c) => d.lcm c
  | .inr ⟨(d,_),e,g⟩ => d.lcm (e*g)

theorem mix_mem {d e g : ℕ} {a : Name} : (⟨(d,a),e,g⟩ : Mix) ∈ F.mixI ↔
    (d ∈ divs F.J ∧ a ∈ F.names) ∧ e ∈ (F.rest a).divisors ∧ g ∈ (F.block a).divisors := by simp only [mixI,mem_sigma,mem_product]

theorem mixed_coprime {a : Name} (ha : a ∈ F.names) {e g : ℕ} (he : e ∈ (F.rest a).divisors) (hg : g ∈ (F.block a).divisors) : e.Coprime g :=
  Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors he) (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hg) (F.factor_spec ha).1)

/-- Algebra before measuring any cell. -/
theorem expansion (n : ℕ) : (∑ j ∈ F.J, Xterm (· ∣ n) j)^2 =
    ∑ i ∈ F.indices, F.coeff i * hit n (cond i) := by
  let score' (A : Finset ℕ) := ∑ j ∈ A, Xterm (· ∣ n) j
  have split : score' F.J = score' F.O + score' F.A := sum_union F.disj
  have Oexp : score' F.O = ∑ d ∈ divs F.O, flat F.O d * hit n d :=
    score_flat Subset.rfl (fun _ hj => F.sf (F.Osub hj)) n
  have Lexp : score' F.O + score' F.J = ∑ d ∈ divs F.J, F.left d * hit n d := by
    rw [show score' F.O = _ from score_flat F.div_sub (fun _ hj => F.sf (F.Osub hj)) n,
      show score' F.J = _ from score_flat Subset.rfl (fun _ => F.sf) n,← sum_add_distrib]
    exact sum_congr rfl fun d _ => (add_mul ..).symm
  have Rexp : score' F.A = ∑ a ∈ F.names, ∑ e ∈ (F.rest a).divisors, ∑ g ∈ (F.block a).divisors,
      (single (F.rest a) e * hit n e) * (single (F.block a) g * hit n g) := by
    dsimp only [score']; rw [F.name_sum]; apply sum_congr rfl; intro a ha
    obtain ⟨cp,hf,hb⟩ := F.factor_spec ha
    rw [F.factor ha,Xterm_mul cp,Xterm_expansion hf,Xterm_expansion hb,sum_mul]; simp only [mul_sum]
  change score' F.J ^ 2 = _
  rw [show score' F.J ^ 2 = score' F.O * score' F.O + (score' F.O + score' F.J) * score' F.A by rw [split]; ring,
    Lexp,Oexp,Rexp,indices,sum_disjSum]
  congr 1
  · rw [ordI,sum_product,sum_mul]; simp only [mul_sum]; apply sum_congr rfl; intro d _; apply sum_congr rfl; intro c _
    dsimp only [coeff,cond]; rw [← hit_lcm]; ring
  · rw [mixI,sum_sigma,sum_product,sum_mul]; simp only [sum_product,mul_sum]; apply sum_congr rfl; intro d _; apply sum_congr rfl; intro a ha
    apply sum_congr rfl; intro e he; apply sum_congr rfl; intro g hg
    dsimp only [coeff,cond]; rw [← hit_lcm,← (F.mixed_coprime ha he hg).lcm_eq_mul,← hit_lcm]; ring

end Family
end
end Erdos970.Research.Surplus127
