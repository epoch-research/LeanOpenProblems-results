import Submission.Net

/-! # Decision networks with hit probabilities approaching one

From a network `D`, make a root that hits on the left and runs two successive
copies of `D` on the right. A hit from the first copy starts the second copy;
a miss still fails immediately. Thus the right branch succeeds with probability
`p²`, where `p` is the old root probability.
-/

namespace Erdos1.Rotor

namespace NetFamily

variable {m : ℕ}

private def seed : Net 1 where
  root := 0
  left _ := .miss
  right _ := .miss
  left_forward _ := trivial
  right_forward _ := trivial
  level _ := 0
  root_zero := rfl
  left_step _ := trivial
  right_step _ := trivial
  prob _ := 0
  harmonic _ := by norm_num [Out.val]

/- The new order is root, first copy, second copy. -/
private abbrev growSize (m : ℕ) := m + m + 1

private def first (i : Fin m) : Fin (growSize m) := (Fin.castAdd m i).succ
private def second (i : Fin m) : Fin (growSize m) := (Fin.natAdd m i).succ

private def blocks {α : Sort*} (r : α) (f g : Fin m → α) : Fin (growSize m) → α :=
  Fin.cases (motive := fun _ => α) r (Fin.addCases (motive := fun _ => α) f g)

private theorem blocks_zero {α : Sort*} (r : α) (f g : Fin m → α) :
    blocks r f g 0 = r := rfl

private theorem blocks_first {α : Sort*} (r : α) (f g : Fin m → α) (i : Fin m) :
    blocks r f g (first i) = f i := by simp [blocks, first]

private theorem blocks_second {α : Sort*} (r : α) (f g : Fin m → α) (i : Fin m) :
    blocks r f g (second i) = g i := by
  simp only [blocks, second, Fin.cases_succ, Fin.addCases_right]

attribute [local simp] blocks_zero blocks_first blocks_second

private theorem onBlocks {P : Fin (growSize m) → Prop} (hr : P 0)
    (hf : ∀ i, P (first i)) (hg : ∀ i, P (second i)) : ∀ i, P i :=
  Fin.cases (motive := P) hr (Fin.addCases (motive := fun i => P i.succ) hf hg)

private def firstOut (r : Fin m) : Out m → Out (growSize m)
  | .hit => .next (second r)
  | .miss => .miss
  | .next j => .next (first j)

private def secondOut : Out m → Out (growSize m)
  | .hit => .hit
  | .miss => .miss
  | .next j => .next (second j)

private def edges (r : Fin m) (t : Out (growSize m)) (e : Fin m → Out m) :=
  blocks t (fun i => firstOut r (e i)) (fun i => secondOut (e i))

private theorem first_forward (r : Fin m) {i : Fin m} {o : Out m} (h : o.Forward i) :
    (firstOut r o).Forward (first i) := by
  cases o with
  | hit =>
    change i.val + 1 < m + r.val + 1
    have := i.isLt
    omega
  | miss => trivial
  | next j => exact Nat.succ_lt_succ h

private theorem second_forward {i : Fin m} {o : Out m} (h : o.Forward i) :
    (secondOut o).Forward (second i) := by
  cases o with
  | hit | miss => trivial
  | next j => exact Nat.succ_lt_succ (Nat.add_lt_add_left h m)

private theorem edges_forward (r : Fin m) (t : Out (growSize m)) (e : Fin m → Out m)
    (ht : t.Forward 0) (he : ∀ i, (e i).Forward i) : ∀ i, (edges r t e i).Forward i := by
  apply onBlocks
  · simpa [edges] using ht
  · intro i; simpa [edges] using first_forward r (he i)
  · intro i; simpa [edges] using second_forward (he i)

/- The first copy starts after a right move. Its old hits (old level 1)
now land at level 0, exactly the level of the second copy's root. -/
private def levels (D : Net m) := blocks (0 : ℤ) (fun i => D.level i - 1) D.level

private theorem first_step (D : Net m) {o : Out m} {z : ℤ} (h : o.Step D.level z) :
    (firstOut D.root o).Step (levels D) (z - 1) := by
  cases o with
  | hit =>
    change 1 = z at h
    subst z
    simp [firstOut, Out.Step, levels, D.root_zero]
  | miss => trivial
  | next j =>
    change D.level j = z at h
    simp [firstOut, Out.Step, levels, h]

private theorem second_step (D : Net m) {o : Out m} {z : ℤ} (h : o.Step D.level z) :
    (secondOut o).Step (levels D) z := by
  cases o with
  | hit => exact h
  | miss => trivial
  | next j => simpa [secondOut, Out.Step, levels] using h

private theorem edges_step (D : Net m) (t : Out (growSize m)) (e : Fin m → Out m) (s : ℤ)
    (ht : t.Step (levels D) s) (he : ∀ i, (e i).Step D.level (D.level i + s)) :
    ∀ i, (edges D.root t e i).Step (levels D) (levels D i + s) := by
  apply onBlocks
  · simpa [edges, levels] using ht
  · intro i; simpa [edges, levels, sub_add_eq_add_sub] using first_step D (he i)
  · intro i; simpa [edges, levels] using second_step D (he i)

/- In the first copy we still need to succeed in the whole second copy. -/
private def probs (D : Net m) :=
  blocks ((1 + D.prob D.root ^ 2) / 2) (fun i => D.prob i * D.prob D.root) D.prob

private theorem first_val (D : Net m) (o : Out m) :
    (firstOut D.root o).val 1 0 (probs D) = o.val 1 0 D.prob * D.prob D.root := by
  cases o <;> simp [firstOut, Out.val, probs]

private theorem second_val (D : Net m) (o : Out m) :
    (secondOut o).val 1 0 (probs D) = o.val 1 0 D.prob := by
  cases o <;> simp [secondOut, Out.val, probs]

private theorem edges_harmonic (D : Net m) :
    ∀ i, 2 * probs D i = (edges D.root .hit D.left i).val 1 0 (probs D) +
      (edges D.root (.next (first D.root)) D.right i).val 1 0 (probs D) := by
  apply onBlocks
  · simp only [edges, blocks_zero, Out.val, probs, blocks_first]
    ring
  · intro i
    simp only [edges, blocks_first, first_val]
    simp only [probs, blocks_first]
    rw [← add_mul, ← D.harmonic i, mul_assoc]
  · intro i
    simp only [edges, blocks_second, second_val]
    simpa [probs] using D.harmonic i

private def grow (D : Net m) : Net (growSize m) where
  root := 0
  left := edges D.root .hit D.left
  right := edges D.root (.next (first D.root)) D.right
  left_forward := edges_forward D.root .hit D.left trivial D.left_forward
  right_forward := edges_forward D.root _ D.right (Nat.zero_lt_succ _) D.right_forward
  level := levels D
  root_zero := rfl
  left_step := edges_step D .hit D.left 1 rfl D.left_step
  right_step := by
    simpa only [sub_eq_add_neg] using
      edges_step D (.next (first D.root)) D.right (-1) (by simp [Out.Step, levels, D.root_zero])
        (fun i => by simpa only [sub_eq_add_neg] using D.right_step i)
  prob := probs D
  harmonic := edges_harmonic D

private theorem grow_prob (D : Net m) :
    (grow D).prob (grow D).root = (1 + D.prob D.root ^ 2) / 2 := rfl

/- With failure probability `q = 1 - p`, the quantity `2/q` grows by
`2/(1+p)` at each iteration, hence by at least one. -/
private theorem reciprocal_gain {p : ℚ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    2 / (1 - p) + 1 ≤ 2 / (1 - (1 + p ^ 2) / 2) := by
  have hplus : 0 < 1 + p := by linarith
  calc
    2 / (1 - p) + 1 ≤ 2 / (1 - p) + 2 / (1 + p) := by
      gcongr
      exact (le_div_iff₀ hplus).2 (by linarith)
    _ = 2 / (1 - (1 + p ^ 2) / 2) := by
      rw [show 1 - (1 + p ^ 2) / 2 = (1 - p) * (1 + p) / 2 by ring]
      field_simp [(sub_pos.mpr hp₁).ne', hplus.ne']
      ring

private theorem iteration_bound (k : ℕ) :
    ∃ (m : ℕ) (D : Net m), 0 ≤ D.prob D.root ∧ D.prob D.root < 1 ∧
      (k : ℚ) + 2 ≤ 2 / (1 - D.prob D.root) := by
  induction k with
  | zero => refine ⟨1, seed, ?_, ?_, ?_⟩ <;> norm_num [seed]
  | succ k ih =>
    obtain ⟨m, D, hp₀, hp₁, hbound⟩ := ih
    refine ⟨_, grow D, ?_, ?_, ?_⟩ <;> rw [grow_prob]
    · positivity
    · linarith [(sq_lt_one_iff₀ hp₀).2 hp₁]
    · rw [Nat.cast_succ]
      linarith only [hbound, reciprocal_gain hp₀ hp₁]

end NetFamily

/-- There are finite binary decision networks with hit probability arbitrarily
close to one from below. -/
theorem exists_net (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (D : Net m), D.prob D.root < 1 ∧ 1 - (D.prob D.root : ℝ) < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  obtain ⟨m, D, _, hp, hbound⟩ := NetFamily.iteration_bound k
  refine ⟨m, D, hp, ?_⟩
  have hq : 0 < 1 - (D.prob D.root : ℝ) := by exact_mod_cast sub_pos.mpr hp
  have hr : (k : ℝ) + 2 ≤ 2 / (1 - (D.prob D.root : ℝ)) := by exact_mod_cast hbound
  apply (div_lt_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) hδ hq).mp
  linarith only [hk, hr]

end Erdos1.Rotor
