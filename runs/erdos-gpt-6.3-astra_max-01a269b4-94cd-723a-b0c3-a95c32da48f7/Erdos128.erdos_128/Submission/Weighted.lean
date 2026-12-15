import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fractional selections of vertices. The normalization is total mass 10,
half mass 5. `E` counts ordered pairs, so the target is `E G x x ≤ 4`. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def mass (x : V → ℝ) : ℝ := ∑ i, x i

def nb (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j, if G.Adj i j then x j else 0

def E (G : SimpleGraph V) (x y : V → ℝ) : ℝ := ∑ i, x i * nb G y i

def atom (i : V) (a : ℝ) (j : V) : ℝ := if i = j then a else 0

def near (G : SimpleGraph V) (x : V → ℝ) (i j : V) : ℝ :=
  if G.Adj i j then x j else 0

structure Bad (G : SimpleGraph V) (w : V → ℝ) : Prop where
  cf : G.CliqueFree 3
  pos : 0 ≤ w
  total : mass w = 10
  dense : ∀ x, 0 ≤ x → x ≤ w → mass x ≥ 5 → 4 < E G x x

variable {w x y z : V → ℝ} {a : ℝ} {i j : V}

lemma mass_nonneg (hx : 0 ≤ x) : 0 ≤ mass x := sum_nonneg fun i _ => hx i

lemma mass_le (h : x ≤ y) : mass x ≤ mass y := sum_le_sum fun i _ => h i

@[simp] lemma mass_add (x y : V → ℝ) : mass (x + y) = mass x + mass y := by
  simp [mass, sum_add_distrib]

@[simp] lemma mass_sub (x y : V → ℝ) : mass (x - y) = mass x - mass y := by
  simp [mass, sum_sub_distrib]

@[simp] lemma mass_smul (a : ℝ) (x : V → ℝ) : mass (a • x) = a * mass x := by
  simp [mass, mul_sum]

@[simp] lemma mass_atom (i : V) (a : ℝ) : mass (atom i a) = a := by
  simp [mass, atom]

omit [Fintype V] in
lemma atom_pos (i : V) (h : 0 ≤ a) : 0 ≤ atom i a := by
  intro j; simp [atom]; split <;> simp_all

@[simp] lemma mass_near (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    mass (near G x i) = nb G x i := rfl

omit [Fintype V] in
lemma near_pos (G : SimpleGraph V) (hx : 0 ≤ x) (i : V) : 0 ≤ near G x i := by
  intro j; simp only [near, Pi.zero_apply]; split
  · exact hx j
  · exact le_rfl

omit [Fintype V] in
lemma near_le (G : SimpleGraph V) (hx : 0 ≤ x) (i : V) : near G x i ≤ x := by
  intro j; unfold near; split
  · exact le_rfl
  · exact hx j

lemma nb_pos (G : SimpleGraph V) (hx : 0 ≤ x) (i : V) : 0 ≤ nb G x i :=
  mass_nonneg (near_pos G hx i)

lemma nb_le_mass (G : SimpleGraph V) (hx : 0 ≤ x) (i : V) : nb G x i ≤ mass x :=
  mass_le (near_le G hx i)

lemma nb_mono (G : SimpleGraph V) (h : x ≤ y) (i : V) : nb G x i ≤ nb G y i := by
  apply sum_le_sum; intro j _; split
  · exact h j
  · exact le_rfl

lemma E_comm (G : SimpleGraph V) (x y : V → ℝ) : E G x y = E G y x := by
  unfold E nb
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
  rw [G.adj_comm (u := i) (v := j)]
  split <;> ring

lemma E_add_left (G : SimpleGraph V) (x y z : V → ℝ) :
    E G (x + y) z = E G x z + E G y z := by
  simp [E, add_mul, sum_add_distrib]

lemma E_sub_left (G : SimpleGraph V) (x y z : V → ℝ) :
    E G (x - y) z = E G x z - E G y z := by
  simp [E, sub_mul, sum_sub_distrib]

lemma E_smul_left (G : SimpleGraph V) (a : ℝ) (x y : V → ℝ) :
    E G (a • x) y = a * E G x y := by
  simp [E, mul_sum, mul_assoc]

lemma E_add_right (G : SimpleGraph V) (z x y : V → ℝ) :
    E G z (x + y) = E G z x + E G z y := by
  rw [E_comm, E_add_left, E_comm G x, E_comm G y]

lemma E_sub_right (G : SimpleGraph V) (z x y : V → ℝ) :
    E G z (x - y) = E G z x - E G z y := by
  rw [E_comm, E_sub_left, E_comm G x, E_comm G y]

lemma E_smul_right (G : SimpleGraph V) (a : ℝ) (x y : V → ℝ) :
    E G x (a • y) = a * E G x y := by rw [E_comm, E_smul_left, E_comm]

@[simp] lemma E_atom_left (G : SimpleGraph V) (i : V) (a : ℝ) (x : V → ℝ) :
    E G (atom i a) x = a * nb G x i := by simp [E, atom, ite_mul]

@[simp] lemma E_atom_right (G : SimpleGraph V) (i : V) (a : ℝ) (x : V → ℝ) :
    E G x (atom i a) = a * nb G x i := by rw [E_comm, E_atom_left]

@[simp] lemma nb_atom_self (G : SimpleGraph V) (i : V) (a : ℝ) :
    nb G (atom i a) i = 0 := by
  apply sum_eq_zero; intro j _
  by_cases h : i = j
  · subst j; simp
  · simp [atom, h]

lemma E_pos (G : SimpleGraph V) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ E G x y :=
  sum_nonneg fun i _ => mul_nonneg (hx i) (nb_pos G hy i)

lemma E_le (G : SimpleGraph V) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ w) (hy' : y ≤ z) : E G x y ≤ E G w z :=
  sum_le_sum fun i _ => mul_le_mul (hx' i) (nb_mono G hy' i) (nb_pos G hy i) ((hx.trans hx') i)

lemma E_bound (G : SimpleGraph V) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    E G x y ≤ mass x * mass y := by
  conv_rhs => lhs; unfold mass
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (nb_le_mass G hy i) (hx i)

lemma E_eq_zero (h : ∀ i j, G.Adj i j → x i ≠ 0 → x j = 0) : E G x x = 0 := by
  apply sum_eq_zero; intro i _
  by_cases hi : x i = 0
  · rw [hi, zero_mul]
  apply mul_eq_zero_of_right
  apply sum_eq_zero; intro j _; split
  · exact h i j (by assumption) hi
  · rfl

omit [Fintype V] in
lemma not_triangle (h : G.CliqueFree 3) {k : V} (hi : G.Adj k i) (hj : G.Adj k j) :
    ¬ G.Adj i j := fun hij => G.isIndepSet_neighborSet_of_triangleFree h k hi hj hij.ne hij

lemma E_near (h : G.CliqueFree 3) (x : V → ℝ) (i : V) :
    E G (near G x i) (near G x i) = 0 := by
  apply E_eq_zero; intro j k hjk hj
  have hij : G.Adj i j := by by_contra hn; simp [near, hn] at hj
  have hik : ¬G.Adj i k := fun hk => not_triangle h hij hk hjk
  simp [near, hik]

lemma nb_pair_le (h : G.CliqueFree 3) (hx : 0 ≤ x) (hij : G.Adj i j) :
    nb G x i + nb G x j ≤ mass x := by
  rw [← mass_near, ← mass_near, ← mass_add]
  apply mass_le; intro k; simp only [Pi.add_apply, near]
  by_cases hi : G.Adj i k
  · simp [hi, not_triangle h hij hi]
  · by_cases hj : G.Adj j k
    · simp [hi, hj]
    · simpa [hi, hj] using (show (0 : ℝ) ≤ x k from hx k)

omit [Fintype V] in
lemma scale_pos (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ a • x := fun i => mul_nonneg ha (hx i)

omit [Fintype V] in
lemma scale_le (hx : 0 ≤ x) (ha : a ≤ 1) : a • x ≤ x :=
  fun i => mul_le_of_le_one_left (hx i) ha

/-- A submass of exactly a prescribed smaller size. -/
lemma trim (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ mass x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ mass y = a := by
  by_cases he : a = 0
  · exact ⟨0, le_rfl, hx, by simp [mass, he]⟩
  have hm : 0 < mass x := lt_of_lt_of_le (lt_of_le_of_ne ha (Ne.symm he)) h
  refine ⟨(a / mass x) • x, scale_pos (div_nonneg ha hm.le) hx, ?_, ?_⟩
  · exact scale_le hx ((div_le_iff₀ hm).mpr (by simpa))
  · rw [mass_smul, div_mul_cancel₀ _ hm.ne']

end Erdos128
