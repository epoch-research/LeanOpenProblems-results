import Mathlib

/-! The combinatorial part of the single-port construction, in doubled coordinates:
`Y z` is `2 B z`. Does not import Submission or assume an Erdős conjecture. -/
namespace SinglePort
open scoped BigOperators
variable {J : Type*} [Fintype J]

def Port (Y : (J → ℤ) → J → ℤ) (r : J) : Prop :=
  ∀ z, (∀ j, j ≠ r → Y z j < 2) → 0 < ∑ j, z j → 2 * ∑ j, z j ≤ Y z r

def Cube (Y : (J → ℤ) → J → ℤ) : Prop :=
  ∀ z, (∀ j, -2 < Y z j ∧ Y z j < 2) → ∀ j, z j = 0

def NegMap (Y : (J → ℤ) → J → ℤ) : Prop := ∀ z j, Y (-z) j = -Y z j

def Mass (Y : (J → ℤ) → J → ℤ) (h : ℤ) : Prop := ∀ z, ∑ j, Y z j = h * ∑ j, z j

def seed (z : Unit → ℤ) (i : Unit) := 2 * z i

theorem seed_ok : Port seed () ∧ Cube seed ∧ NegMap seed ∧ Mass seed 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z _ _; simp [seed]
  · intro z h i; have := h i; dsimp [seed] at this; omega
  · intro z j; simp [seed]
  · intro z; simp [seed]

variable {b : ℕ} [NeZero b]

private theorem shift_sum (f : ZMod b → ℤ) : (∑ i, f (i-1)) = ∑ i, f i :=
  (Equiv.subRight (1 : ZMod b)).sum_comp f

/-- All positive entries except at zero can be paid for by distinct predecessors. -/
private theorem unpaid (s : ZMod b → ℤ)
    (h : ∀ i, i ≠ 0 → 0 < s i → s (i-1) ≤ -s i) :
    ∑ i, s i ≤ max (s 0) 0 - max (-s (0-1)) 0 := by
  let f := fun i : ZMod b => max (s i) 0 - max (-s (i-1)) 0
  have heq : ∑ i, f i = ∑ i, s i := by
    dsimp [f]; rw [Finset.sum_sub_distrib, shift_sum (fun i => max (-s i) 0),
      ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; omega
  have hsum : ∑ i ∈ Finset.univ.erase (0 : ZMod b), f i ≤ 0 := by
    apply Finset.sum_nonpos; intro i hi
    have hpay := h i (Finset.mem_erase.mp hi).1
    dsimp [f]; omega
  rw [← heq, ← Finset.add_sum_erase _ f (Finset.mem_univ (0 : ZMod b))]
  exact add_le_of_nonpos_right hsum

/-- Opposite nonzero predecessor signs are impossible on an odd cycle. -/
private theorem odd_forces_zero (hb : Odd b) (s : ZMod b → ℤ)
    (hp : ∀ i, 0 < s i → s (i-1) < 0) (hn : ∀ i, s i < 0 → 0 < s (i-1)) :
    ∀ i, s i = 0 := by
  obtain ⟨l,hl⟩ := hb
  have hz : (2:ZMod b) * l + 1 = 0 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod b)) hl
    simpa using hcast.symm
  have no_pos (i : ZMod b) : ¬ 0 < s i := by
    intro hi
    have doubleStep (k : ℕ) : 0 < s (i - 2*(k : ZMod b)) := by
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        have hx := hn _ (hp _ ih)
        convert hx using 2; push_cast; ring
    have hx := hp _ (doubleStep l)
    have hr : i - 2*(l : ZMod b) - 1 = i := by linear_combination -hz
    rw [hr] at hx; omega
  intro i; have h1 := no_pos i; have h2 := no_pos (i-1); have h3 := hn i; omega

variable [DecidableEq J]

def block (b : ℕ) (Y : (J → ℤ) → J → ℤ) (r : J)
    (z : ZMod b × J → ℤ) (a : ZMod b × J) : ℤ :=
  Y (fun j => z (a.1,j)) a.2 + if a.2 = r then ∑ j, z (a.1 - 1,j) else 0

variable {Y : (J → ℤ) → J → ℤ} {r : J}

omit [NeZero b] in
theorem block_neg (hY : NegMap Y) : NegMap (block b Y r) := by
  intro z a; obtain ⟨i,j⟩ := a
  have hn := hY (fun l => z (i,l)) j
  change Y (fun l => -z (i,l)) j = -Y (fun l => z (i,l)) j at hn
  by_cases hj : j = r <;> simp only [block, Pi.neg_apply, hj, if_true, if_false, Finset.sum_neg_distrib] at * <;> rw [hn] <;> abel

theorem block_mass {h : ℤ} (hm : Mass Y h) : Mass (block b Y r) (h+1) := by
  intro z
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [block, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hrow (i : ZMod b) : (∑ j, Y (fun l => z (i,l)) j) = h * ∑ j, z (i,j) := hm _
  simp_rw [hrow]; rw [← Finset.mul_sum, shift_sum (fun i => ∑ j, z (i,j))]; ring

theorem block_port (hY : Port Y r) : Port (block b Y r) (0,r) := by
  intro z ho htotal
  let s : ZMod b → ℤ := fun i => ∑ j, z (i,j)
  rw [Fintype.sum_prod_type] at htotal ⊢
  change 0 < ∑ i, s i at htotal
  simp only [block]
  change 2 * (∑ i, s i) ≤ Y (fun j => z (0,j)) r + s (0-1)
  have port (i : ZMod b) (hi : 0 < s i) : 2 * s i ≤ Y (fun j => z (i,j)) r := by
    apply hY _ _ hi; intro j hj
    have ho' := ho (i,j) (by intro he; exact hj (congrArg Prod.snd he))
    simpa [block,hj] using ho'
  have hpay (i : ZMod b) (hne : i ≠ 0) (hi : 0 < s i) : s (i-1) ≤ -s i := by
    have loc := port i hi
    have hx := ho (i,r) (by intro he; exact hne (congrArg Prod.fst he))
    simp only [block] at hx
    change Y (fun j => z (i,j)) r + s (i-1) < 2 at hx; omega
  have hbnd := unpaid s hpay
  have h0 := port 0 (by omega)
  omega

theorem block_cube (hb : Odd b) (hn : NegMap Y) (hP : Port Y r) (hS : Cube Y) :
    Cube (block b Y r) := by
  intro z ho
  let s : ZMod b → ℤ := fun i => ∑ j, z (i,j)
  have hraw (i : ZMod b) (j : J) (hj : j ≠ r) :
      -2 < Y (fun l => z (i,l)) j ∧ Y (fun l => z (i,l)) j < 2 := by
    simpa [block,hj] using ho (i,j)
  have hr (i : ZMod b) :
      -2 < Y (fun l => z (i,l)) r + s (i-1) ∧ Y (fun l => z (i,l)) r + s (i-1) < 2 := by
    simpa [block,s] using ho (i,r)
  have hp (i : ZMod b) (hi : 0 < s i) : s (i-1) < 0 := by
    have hx := hP (fun j => z (i,j)) (fun j hj => (hraw i j hj).2) hi
    change 2*s i ≤ _ at hx; have := (hr i).2; omega
  have hneg (i : ZMod b) (hi : s i < 0) : 0 < s (i-1) := by
    let u : J → ℤ := fun j => z (i,j)
    have hsu : ∑ j, (-u) j = -s i := by simp [u,s,Finset.sum_neg_distrib]
    have hy := hP (-u) (by
      intro j hj; rw [hn]; have h := (hraw i j hj).1; dsimp [u]; omega)
      (by rw [hsu]; omega)
    rw [hn, hsu] at hy; dsimp [u] at hy; have := (hr i).1; omega
  have hz := odd_forces_zero hb s hp hneg
  intro ⟨i,j⟩; apply hS (fun l => z (i,l)) _ j; intro l
  by_cases hl : l = r
  · subst l; simpa [hz] using hr i
  · exact hraw i l hl

theorem block_ok {h : ℤ} (hb : Odd b)
    (hc : Port Y r ∧ Cube Y ∧ NegMap Y ∧ Mass Y h) :
    Port (block b Y r) (0,r) ∧ Cube (block b Y r) ∧
    NegMap (block b Y r) ∧ Mass (block b Y r) (h+1) :=
  ⟨block_port hc.1, block_cube hb hc.2.2.1 hc.1 hc.2.1, block_neg hc.2.2.1, block_mass hc.2.2.2⟩

end SinglePort
