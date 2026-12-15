import Submission.Wire

/-!
# No pentagon of connected interfaces

On either side of a regular rim point some color must be available. Both
wires at that color must face the other side. The colors obtained from the
two sides therefore form a diagonal of the pentagon. At antipodal points
all signs flip, forcing the diagonals to meet. At consecutive vertices of
a regular hexagon the diagonals are disjoint, which will be incompatible
with the antipodal constraints.
-/

open Set Filter Topology
noncomputable section
namespace HN
namespace Penta

variable {S : Cover} {x : ℂ} {f : Equiv.Perm C}

/-- Choose one starting angle with all integer successors regular for
both the palette and every wire. -/
private lemma regular (P : Paint S) (W : ∀ i : C, Wire S x (f i) (f (i+1))) :
    ∃ t : ℝ, ∀ n : ℕ, Patch S x (t+n) ∧ ∀ i, wave (W i).phase (t+n) ≠ 0 := by
  let V (i : C) := {t | wave (W i).phase t ≠ 0}
  have ho (i) : IsOpen (V i) :=
    isOpen_ne_fun (f := wave (W i).phase) (by unfold wave; fun_prop) continuous_const
  have hd (i) : Dense (V i) := by
    suffices {t | wave (W i).phase t = 0}.Countable from this.dense_compl ℝ
    refine (countable_range (fun k : ℤ => (W i).phase + k * 3)).mono ?_
    intro t ht
    obtain ⟨k,hk⟩ := wave_eq_zero.mp ht
    exact ⟨k,hk.symm⟩
  let U := {t | Patch S x t} ∩ ⋂ i, V i
  have hUo : IsOpen U := (patch_open S x).inter (isOpen_iInter_of_finite ho)
  have hUd : Dense U :=
    (P.patch_dense x).inter_of_isOpen_left (dense_iInter_of_isOpen ho hd) (patch_open S x)
  let T (n : ℕ) := (fun t : ℝ => t+n) ⁻¹' U
  have hTo (n) : IsOpen (T n) := hUo.preimage (by fun_prop)
  have hTd (n) : Dense (T n) := hUd.preimage (isOpenMap_add_right (n : ℝ))
  obtain ⟨t,ht⟩ := (dense_iInter_of_isOpen hTo hTd).nonempty
  refine ⟨t,fun n => ?_⟩
  have hn : t+n ∈ U := mem_iInter.mp ht n
  exact ⟨hn.1,mem_iInter.mp hn.2⟩

/-- The palette contains a vertex of each sign: both its incident edges
have that sign. -/
private def Signed (f : Equiv.Perm C) (σ : C → Bool) (A : Set C) : Prop :=
  ∀ b, ∃ i, f i ∈ A ∧ σ i = b ∧ σ (i-1) = b

/-- Approach the rim point on the side `!b`. Neither incident wire of
the color found there can block this side. -/
private lemma signed (P : Paint S) (W : ∀ i : C, Wire S x (f i) (f (i+1))) {t : ℝ}
    (ht : ∀ i, wave (W i).phase t ≠ 0) :
    Signed f (fun i => facing (W i).phase t) (pal S (rim x t)) := by
  intro b
  have blocks : ∀ᶠ z in 𝓝 (rim x t), ∀ i, Side (facing (W i).phase t) z x →
      f i ∉ pal S z ∧ f (i+1) ∉ pal S z :=
    eventually_all.mpr (fun i => (W i).block P ((W i).hit (ht i)))
  obtain ⟨z,hz,hsub,hblock⟩ := ((freq_side (!b) (dist_rim x t)).and_eventually
    ((P.shrink _).and blocks)).exists
  obtain ⟨a,ha⟩ := P.covers z
  obtain ⟨i,rfl⟩ := f.surjective a
  refine ⟨i,hsub ha,Bool.not_eq_not.mp ?_,Bool.not_eq_not.mp ?_⟩
  · intro he
    rw [← he] at hz
    exact (hblock i hz).1 ha
  · intro he
    rw [← he] at hz
    have h := (hblock (i-1) hz).2
    rw [sub_add_cancel] at h
    exact h ha

/-- At the antipode the same signed-vertex condition holds with respect
to the original signs, by interchanging the two sides. -/
private lemma signed_flip (P : Paint S) (W : ∀ i : C, Wire S x (f i) (f (i+1))) {t : ℝ}
    (ht : ∀ i, wave (W i).phase t ≠ 0) :
    Signed f (fun i => facing (W i).phase t) (pal S (rim x (t+3))) := by
  have ht' (i) : wave (W i).phase (t+3) ≠ 0 := by
    rw [wave_flip]; exact neg_ne_zero.mpr (ht i)
  intro b
  obtain ⟨i,hi,h₁,h₂⟩ := signed P W ht' (!b)
  have hf (j) := facing_flip (ht j)
  simp only [hf, Bool.not_inj_iff] at h₁ h₂
  exact ⟨i,hi,h₁,h₂⟩

/-- Nonadjacent distinct vertices of the pentagon. -/
private abbrev Far (i j : C) : Prop := i ≠ j ∧ i ≠ j-1 ∧ i-1 ≠ j

private lemma far {σ : C → Bool} {i j : C}
    (hi : σ i = true ∧ σ (i-1) = true) (hj : σ j = false ∧ σ (j-1) = false) :
    Far i j := by
  unfold Far
  grind

private def diag (f : Equiv.Perm C) (i : C) : Set C := {f i, f (i+2)}

/-- Two vertices of opposite signs cannot share an edge. On a patch these
two vertices exhaust the palette. -/
private lemma diagonal {σ : C → Bool} {A : Set C} (ha : A.ncard ≤ 2)
    (h : Signed f σ A) : ∃ i, A = diag f i := by
  obtain ⟨i,hi,si⟩ := h true
  obtain ⟨j,hj,sj⟩ := h false
  have hij := far si sj
  have he : A = {f i, f j} := (eq_of_subset_of_ncard_le (pair_subset hi hj)
    (ha.trans (ncard_pair (f.injective.ne hij.1)).ge)).symm
  have dist : ∀ a b : C, Far a b → b = a+2 ∨ a = b+2 := by decide
  rcases dist i j hij with rfl | rfl
  · exact ⟨i,he⟩
  · exact ⟨j,he.trans (pair_comm _ _)⟩

/-- The graph of diagonals is itself a 5-cycle, so contains no square.
Two palettes satisfying the same signs must have a common vertex. -/
private lemma meet {σ : C → Bool} {A B : Set C} (hA : Signed f σ A) (hB : Signed f σ B) :
    ¬ Disjoint A B := by
  have no_square : ∀ i j k l : C, Far i j → Far k l → Far i l → Far k j → i = k ∨ j = l := by
    decide
  obtain ⟨i,hi,si⟩ := hA true
  obtain ⟨j,hj,sj⟩ := hA false
  obtain ⟨k,hk,sk⟩ := hB true
  obtain ⟨l,hl,sl⟩ := hB false
  intro hd
  rcases no_square i j k l (far si sj) (far sk sl) (far si sl) (far sk sj) with rfl | rfl
  · exact disjoint_left.mp hd hi hk
  · exact disjoint_left.mp hd hj hl

private abbrev Step (i j : C) : Prop := j = i+1 ∨ i = j+1

private lemma step {i j : C} (h : Disjoint (diag f i) (diag f j)) : Step i j := by
  have adj : ∀ a b : C, a ≠ b → a ≠ b+2 → a+2 ≠ b → Step a b := by decide
  simp only [diag, disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
    mem_singleton_iff, Equiv.apply_eq_iff_eq, not_or] at h
  exact adj i j h.1.1 h.1.2 h.2.1

/-- Without backtracking, the step on the index pentagon is constant. -/
private lemma return_five (p : ℕ → C) (move : ∀ n, Step (p n) (p (n+1)))
    (skip : ∀ n, p n ≠ p (n+2)) : p 5 = p 0 := by
  have same : ∀ a b c : C, Step a b → Step b c → a ≠ c → c-b = b-a := by decide
  have diff (n : ℕ) : p (n+1) - p n = p 1 - p 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (same _ _ _ (move n) (move (n+1)) (skip n)).trans ih
  let d := p 1 - p 0
  have inc (n) : p (n+1) = d + p n := sub_eq_iff_eq_add.mp (diff n)
  have period : ∀ a b : C, a + (a + (a + (a + (a + b)))) = b := by decide
  rw [inc 4, inc 3, inc 2, inc 1, inc 0, period]

/-- Disjoint consecutive diagonals give a walk on a pentagon. Backtracking
would make a pair of opposite palettes disjoint. But five steps without
backtracking return to the start, contradicting the final disjointness. -/
private lemma impossible (A : ℕ → Set C) (labels : ∀ n, ∃ i, A n = diag f i)
    (neighbor : ∀ n, Disjoint (A n) (A (n+1)))
    (across : ∀ n, ¬ Disjoint (A n) (A (n+3))) (close : A 6 = A 0) : False := by
  choose p hp using labels
  have move (n) : Step (p n) (p (n+1)) := by
    apply step (f := f)
    rw [← hp n, ← hp (n+1)]
    exact neighbor n
  have skip (n) : p n ≠ p (n+2) := by
    intro he
    apply across n
    rw [hp n, he, ← hp (n+2)]
    exact neighbor (n+2)
  have h : Disjoint (A 5) (A 6) := neighbor 5
  rw [close, hp 5, hp 0, return_five p move skip] at h
  exact disjoint_left.mp h (mem_insert _ _) (mem_insert _ _)

private lemma wires (P : Paint S) (W : ∀ i : C, Wire S x (f i) (f (i+1))) : False := by
  obtain ⟨t,ht⟩ := regular P W
  refine impossible (f := f) (fun n => pal S (rim x (t+n))) ?_ ?_ ?_ ?_
  · exact fun n => diagonal (P.patchSize x _ (ht n).1) (signed P W (ht n).2)
  · intro n
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact P.patch_next (ht n).1
  · intro n
    rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
    exact meet (signed P W (ht n).2) (signed_flip P W (ht n).2)
  · simp

end Penta

/-- Five links at a common center cannot form a cycle on all five colors. -/
theorem no_pentagon {S : Cover} (P : Paint S) (x : ℂ) (f : Equiv.Perm C)
    (h1 : link S x (f 0) (f 1)) (h2 : link S x (f 1) (f 2))
    (h3 : link S x (f 2) (f 3)) (h4 : link S x (f 3) (f 4))
    (h5 : link S x (f 4) (f 0)) : False := by
  have h (i : C) : link S x (f i) (f (i+1)) := by fin_cases i <;> assumption
  exact Penta.wires (f := f) (x := x) P (fun i => (h i).wire)

end HN
