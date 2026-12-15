import Submission.Erdos30ProductBarrier

/-!
# Finite arithmetic for compressed and affine modular graphs

This file does not import `Submission.Spec` and proves no asymptotic
counterexample.  It formalizes collision algebra and finite witness hitting,
the exact p = 13 certificate, and the piecewise affine, perturbed modular
packing obstruction from the accompanying research note.  No character-sum
or asymptotic deletion estimate is formalized here.
-/

namespace Erdos30RuzsaCompression

/-- The generic carry algebra behind a compressed-graph collision. -/
theorem collision_algebra (M i₀ i₁ j₀ j₁ u₀ u₁ v₀ v₁ : ℤ)
    (hindex : i₁ - i₀ - (j₁ - j₀) = M)
    (hrow : (v₁ - v₀) - (u₁ - u₀) = 1) :
    (i₁ + M * u₁) - (i₀ + M * u₀) =
      (j₁ + M * v₁) - (j₀ + M * v₀) := by
  linear_combination hindex - M * hrow

/-- The parity-independent algebra of the clustered-row collision (22g):
    the first row interval loses `s` levels, the second loses none, and their
    original row differences differ by `s - 1`. -/
theorem clustered_collision_algebra (q a s t u₀ u₁ v₀ v₁ : ℤ)
    (hq : q = 2 * a) (hfirst : u₁ - u₀ = a - 2 * t)
    (hsecond : v₁ - v₀ = a - 2 * t - (s - 1)) :
    a + q * ((u₁ - s) - u₀) = -a + q * (v₁ - v₀) := by
  have hfirst' : (u₁ - s) - u₀ = a - 2 * t - s := by linarith
  rw [hfirst', hsecond, hq]
  ring

/-- A collision of two genuinely distinct nonzero differences forces a
    deletion from every injective Sidon selection of the indices. -/
theorem collision_forces_deletion (S : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (S : Set ℕ))
    (hs : IsSidon (((S.image f) : Finset ℕ) : Set ℕ))
    (i₀ i₁ j₀ j₁ : ℕ) (hne : i₁ ≠ i₀) (hpairs : (i₁, i₀) ≠ (j₁, j₀))
    (heq : f i₁ + f j₀ = f j₁ + f i₀) :
    i₀ ∉ S ∨ i₁ ∉ S ∨ j₀ ∉ S ∨ j₁ ∉ S := by
  by_contra h
  have hmem : i₀ ∈ S ∧ i₁ ∈ S ∧ j₀ ∈ S ∧ j₁ ∈ S := by simpa using h
  have hi₀ : f i₀ ∈ S.image f := Finset.mem_image_of_mem _ hmem.1
  have hi₁ : f i₁ ∈ S.image f := Finset.mem_image_of_mem _ hmem.2.1
  have hj₀ : f j₀ ∈ S.image f := Finset.mem_image_of_mem _ hmem.2.2.1
  have hj₁ : f j₁ ∈ S.image f := Finset.mem_image_of_mem _ hmem.2.2.2
  have hne' : f i₁ ≠ f i₀ := by
    intro he
    exact hne (hinj hmem.2.1 hmem.1 he)
  have he := Erdos30Upper.sidon_difference_unique hs hi₁ hi₀ hj₁ hj₀ hne' heq
  have h1 : i₁ = j₁ := hinj hmem.2.1 hmem.2.2.2 he.1
  have h0 : i₀ = j₀ := hinj hmem.1 hmem.2.2.1 he.2
  exact hpairs (by simp [h1, h0])

/-- A finite collection of witnesses, each hit by a deleted vertex and of
    maximum deleted-vertex degree `D`, requires at least `W.card / D`
    deletions.  This double-counting result is independent of Sidonicity. -/
theorem finite_hitting_bound {ω ι : Type*} [DecidableEq ω] [DecidableEq ι]
    (W : Finset ω) (deleted : Finset ι) (vertices : ω → Finset ι) (D : ℕ)
    (hhit : ∀ w ∈ W, ∃ v ∈ deleted, v ∈ vertices w)
    (hdegree : ∀ v ∈ deleted, (W.filter (fun w => v ∈ vertices w)).card ≤ D) :
    W.card ≤ D * deleted.card := by
  classical
  have hsection (w : ω) : (∑ v ∈ deleted, if v ∈ vertices w then 1 else 0) =
      (deleted.filter (fun v => v ∈ vertices w)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsection' (v : ι) : (∑ w ∈ W, if v ∈ vertices w then 1 else 0) =
      (W.filter (fun w => v ∈ vertices w)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    W.card = ∑ _w ∈ W, 1 := by simp
    _ ≤ ∑ w ∈ W, ∑ v ∈ deleted, if v ∈ vertices w then 1 else 0 := by
      apply Finset.sum_le_sum
      intro w hw
      rw [hsection]
      obtain ⟨v, hv, hvw⟩ := hhit w hw
      have hp : 0 < (deleted.filter (fun v => v ∈ vertices w)).card := by
        apply Finset.card_pos.mpr
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvw⟩⟩
      omega
    _ = ∑ v ∈ deleted, ∑ w ∈ W, if v ∈ vertices w then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ deleted, (W.filter (fun w => v ∈ vertices w)).card := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hsection' v
    _ ≤ ∑ _v ∈ deleted, D := by
      apply Finset.sum_le_sum
      exact hdegree
    _ = D * deleted.card := by simp [Nat.mul_comm]

/-- Vertex-disjoint nonzero difference collisions force one distinct deletion
    per witness from any injective Sidon selection.  This is the finite
    combinatorial step used by the clustered-row argument, independent of how
    the witnesses are constructed or counted. -/
theorem disjoint_collision_selection_bound {ω : Type*} [DecidableEq ω]
    (V S : Finset ℕ) (hS : S ⊆ V) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (S : Set ℕ))
    (hs : IsSidon (((S.image f) : Finset ℕ) : Set ℕ))
    (W : Finset ω) (i₀ i₁ j₀ j₁ : ω → ℕ)
    (hV : ∀ w ∈ W, ({i₀ w, i₁ w, j₀ w, j₁ w} : Finset ℕ) ⊆ V)
    (hne : ∀ w ∈ W, i₁ w ≠ i₀ w)
    (hpairs : ∀ w ∈ W, (i₁ w, i₀ w) ≠ (j₁ w, j₀ w))
    (heq : ∀ w ∈ W, f (i₁ w) + f (j₀ w) = f (j₁ w) + f (i₀ w))
    (hdis : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
      Disjoint ({i₀ w, i₁ w, j₀ w, j₁ w} : Finset ℕ)
        ({i₀ w', i₁ w', j₀ w', j₁ w'} : Finset ℕ)) :
    W.card + S.card ≤ V.card := by
  classical
  let vertices : ω → Finset ℕ := fun w => {i₀ w, i₁ w, j₀ w, j₁ w}
  have hhit : ∀ w ∈ W, ∃ v ∈ V \ S, v ∈ vertices w := by
    intro w hw
    have hdel := collision_forces_deletion S f hinj hs (i₀ w) (i₁ w) (j₀ w) (j₁ w)
      (hne w hw) (hpairs w hw) (heq w hw)
    rcases hdel with h0 | h1 | h2 | h3
    · refine ⟨i₀ w, Finset.mem_sdiff.mpr ⟨hV w hw (by simp), h0⟩, ?_⟩
      simp [vertices]
    · refine ⟨i₁ w, Finset.mem_sdiff.mpr ⟨hV w hw (by simp), h1⟩, ?_⟩
      simp [vertices]
    · refine ⟨j₀ w, Finset.mem_sdiff.mpr ⟨hV w hw (by simp), h2⟩, ?_⟩
      simp [vertices]
    · refine ⟨j₁ w, Finset.mem_sdiff.mpr ⟨hV w hw (by simp), h3⟩, ?_⟩
      simp [vertices]
  have hdegree : ∀ v ∈ V \ S, (W.filter (fun w => v ∈ vertices w)).card ≤ 1 := by
    intro v hv
    apply Finset.card_le_one_iff.mpr
    intro w w' hw hw'
    rcases Finset.mem_filter.mp hw with ⟨hwW, hvw⟩
    rcases Finset.mem_filter.mp hw' with ⟨hw'W, hvw'⟩
    by_contra hne'
    have hd := hdis w hwW w' hw'W hne'
    exact Finset.disjoint_left.mp hd hvw hvw'
  have hbound := finite_hitting_bound W (V \ S) vertices 1 hhit hdegree
  have hcard := Finset.card_sdiff_add_card_eq_card hS
  simp only [one_mul] at hbound
  omega

/-- The vertical digit of an affine modular multiplication table. -/
def row (m c d i : ℕ) : ℕ := (c * i + d) % m

/-- The integer encoding of that table. -/
def mark (m M c d i : ℕ) : ℕ := M * i + row m c d i

/-- The index gap and the sign of the vertical change are a two-valued code. -/
def pairCode (m c d : ℕ) (z : ℕ × ℕ) : ℕ × Bool :=
  (z.2 - z.1, decide (row m c d z.2 < row m c d z.1))

/-- Equal index gaps imply equal digit changes modulo `m`. -/
lemma row_difference_mod {m c d i j i' j' : ℕ}
    (hij : i ≤ j) (hi'j' : i' ≤ j') (hgap : j - i = j' - i') :
    (row m c d j : ZMod m) - row m c d i =
      (row m c d j' : ZMod m) - row m c d i' := by
  have hsum : j + i' = j' + i := by omega
  have hcast := congrArg (fun x : ℕ => (x : ZMod m)) hsum
  simp only [Nat.cast_add] at hcast
  simp only [row, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  linear_combination (c : ZMod m) * hcast

/-- If the vertical changes have the same sign, equal modular changes are
    equal as ordinary signed differences. -/
lemma row_difference_add_eq {m c d i j i' j' : ℕ} (hm : 0 < m)
    (hij : i ≤ j) (hi'j' : i' ≤ j') (hgap : j - i = j' - i')
    (hbit : (row m c d j < row m c d i) ↔
      (row m c d j' < row m c d i')) :
    row m c d j + row m c d i' = row m c d j' + row m c d i := by
  have hmod := row_difference_mod (m := m) (c := c) (d := d) hij hi'j' hgap
  have hi : row m c d i < m := Nat.mod_lt _ hm
  have hj : row m c d j < m := Nat.mod_lt _ hm
  have hi' : row m c d i' < m := Nat.mod_lt _ hm
  have hj' : row m c d j' < m := Nat.mod_lt _ hm
  by_cases hneg : row m c d j < row m c d i
  · have hneg' := hbit.mp hneg
    have hmod' : (row m c d i : ZMod m) - row m c d j =
        (row m c d i' : ZMod m) - row m c d j' := by
      have h := congrArg Neg.neg hmod
      simpa only [neg_sub] using h
    have heq := Erdos30ProductBarrier.nat_sub_eq_of_zmod hi hi'
      (le_of_lt hneg) (le_of_lt hneg') hmod'
    omega
  · have hneg' : ¬ row m c d j' < row m c d i' := by simpa [hneg] using hbit
    have heq := Erdos30ProductBarrier.nat_sub_eq_of_zmod hj hj'
      (Nat.le_of_not_gt hneg) (Nat.le_of_not_gt hneg') hmod
    omega

/-- The signed ordinary encoded differences agree for a common pair code. -/
lemma mark_difference_add_eq {m M c d i j i' j' : ℕ} (hm : 0 < m)
    (hij : i ≤ j) (hi'j' : i' ≤ j') (hgap : j - i = j' - i')
    (hbit : (row m c d j < row m c d i) ↔
      (row m c d j' < row m c d i')) :
    mark m M c d j + mark m M c d i' =
      mark m M c d j' + mark m M c d i := by
  have hr := row_difference_add_eq (m := m) (c := c) (d := d)
    hm hij hi'j' hgap hbit
  have hi : j + i' = j' + i := by omega
  have hmultiply := congrArg (fun x : ℕ => M * x) hi
  simp only [Nat.mul_add] at hmultiply
  simp only [mark]
  omega

/-- One affine table has at most two signed differences for every nonzero
    positive index gap.  Therefore a Sidon selection satisfies the sharp-order
    finite packing inequality `k(k-1) ≤ 4(m-1)`.  The selected indices need
    not be all the indices, and the table need not be monotone. -/
theorem affine_table_packing (m M c d : ℕ) (hm : 0 < m) (X : Finset ℕ)
    (hX : ∀ i ∈ X, i < m)
    (hinj : Set.InjOn (mark m M c d) (X : Set ℕ))
    (hs : IsSidon (((X.image (mark m M c d)) : Finset ℕ) : Set ℕ)) :
    X.card * (X.card - 1) ≤ 4 * (m - 1) := by
  classical
  let P := (X ×ˢ X).filter (fun z => z.1 < z.2)
  have hbound : P.card ≤ (Finset.Ico 1 m ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (pairCode m c d)
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzX, hlt⟩
      rcases Finset.mem_product.mp hzX with ⟨hi, hj⟩
      have hjm := hX z.2 hj
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
        and_true, pairCode]
      omega
    · intro z hz z' hz' he
      rcases z with ⟨i, j⟩
      rcases z' with ⟨i', j'⟩
      rcases Finset.mem_filter.mp hz with ⟨hzX, hij⟩
      rcases Finset.mem_filter.mp hz' with ⟨hzX', hi'j'⟩
      rcases Finset.mem_product.mp hzX with ⟨hi, hj⟩
      rcases Finset.mem_product.mp hzX' with ⟨hi', hj'⟩
      have hgap : j - i = j' - i' := by
        have h := congrArg Prod.fst he
        simpa [pairCode] using h
      have hbit : (row m c d j < row m c d i) ↔
          (row m c d j' < row m c d i') := by
        have h := congrArg Prod.snd he
        simpa [pairCode] using h
      have hdiff := mark_difference_add_eq (M := M) hm (le_of_lt hij)
        (le_of_lt hi'j') hgap hbit
      have hmemj : mark m M c d j ∈ X.image (mark m M c d) :=
        Finset.mem_image_of_mem _ hj
      have hmemi : mark m M c d i ∈ X.image (mark m M c d) :=
        Finset.mem_image_of_mem _ hi
      have hmemj' : mark m M c d j' ∈ X.image (mark m M c d) :=
        Finset.mem_image_of_mem _ hj'
      have hmemi' : mark m M c d i' ∈ X.image (mark m M c d) :=
        Finset.mem_image_of_mem _ hi'
      have hne : mark m M c d j ≠ mark m M c d i := by
        intro hh
        have := hinj hj hi hh
        omega
      have hp := Erdos30Upper.sidon_difference_unique hs hmemj hmemi hmemj' hmemi'
        hne hdiff
      have hjj' : j = j' := hinj hj hj' hp.1
      have hii' : i = i' := hinj hi hi' hp.2
      simp [hii', hjj']
  have hp : P.card = X.card.choose 2 := by
    dsimp [P]
    exact Finset.card_product_filter_lt
  have hcard : 2 * P.card = X.card * (X.card - 1) := by
    rw [hp]
    have h := Nat.descFactorial_eq_factorial_mul_choose X.card 2
    simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm] using h.symm
  have hbound' : P.card ≤ 2 * (m - 1) := by
    simpa [Finset.card_product, Nat.mul_comm] using hbound
  omega

/-- A table with an arbitrary bounded nonnegative perturbation at each index. -/
def perturbedMark (m M c d : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  mark m M c d i + u i

/-- Record the vertical-change sign and the bounded perturbation difference. -/
def perturbedCode (m c d R : ℕ) (u : ℕ → ℕ) (z : ℕ × ℕ) : (ℕ × Bool) × ℕ :=
  (pairCode m c d z, R + u z.2 - u z.1)

/-- Affine modular tables remain sparse even after arbitrary perturbations of
    range `R`.  No primality, monotonicity, or cyclic Sidon assumption is used. -/
theorem perturbed_affine_table_packing (m M c d R : ℕ) (hm : 0 < m)
    (X : Finset ℕ) (u : ℕ → ℕ) (hX : ∀ i ∈ X, i < m)
    (hu : ∀ i ∈ X, u i ≤ R)
    (hinj : Set.InjOn (perturbedMark m M c d u) (X : Set ℕ))
    (hs : IsSidon (((X.image (perturbedMark m M c d u)) : Finset ℕ) : Set ℕ)) :
    X.card * (X.card - 1) ≤ 4 * (m - 1) * (2 * R + 1) := by
  classical
  let P := (X ×ˢ X).filter (fun z => z.1 < z.2)
  have hbound : P.card ≤
      ((Finset.Ico 1 m ×ˢ (Finset.univ : Finset Bool)) ×ˢ Finset.range (2 * R + 1)).card := by
    apply Finset.card_le_card_of_injOn (perturbedCode m c d R u)
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzX, hlt⟩
      rcases Finset.mem_product.mp hzX with ⟨hi, hj⟩
      have hjm := hX z.2 hj
      have hui := hu z.1 hi
      have huj := hu z.2 hj
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_univ, Finset.mem_range, and_true, perturbedCode, pairCode]
      omega
    · intro z hz z' hz' he
      rcases z with ⟨i, j⟩
      rcases z' with ⟨i', j'⟩
      rcases Finset.mem_filter.mp hz with ⟨hzX, hij⟩
      rcases Finset.mem_filter.mp hz' with ⟨hzX', hi'j'⟩
      rcases Finset.mem_product.mp hzX with ⟨hi, hj⟩
      rcases Finset.mem_product.mp hzX' with ⟨hi', hj'⟩
      have hpcode : pairCode m c d (i, j) = pairCode m c d (i', j') := by
        have h := congrArg Prod.fst he
        simpa [perturbedCode] using h
      have hgap : j - i = j' - i' := by
        have h := congrArg Prod.fst hpcode
        simpa [pairCode] using h
      have hbit : (row m c d j < row m c d i) ↔
          (row m c d j' < row m c d i') := by
        have h := congrArg Prod.snd hpcode
        simpa [pairCode] using h
      have hoff : R + u j - u i = R + u j' - u i' := by
        have h := congrArg Prod.snd he
        simpa [perturbedCode] using h
      have huidiff : u j + u i' = u j' + u i := by
        have hu1 := hu i hi
        have hu2 := hu i' hi'
        omega
      have hdiff : mark m M c d j + mark m M c d i' =
          mark m M c d j' + mark m M c d i := by
        exact mark_difference_add_eq (M := M) hm (le_of_lt hij)
          (le_of_lt hi'j') hgap hbit
      have hpert : perturbedMark m M c d u j + perturbedMark m M c d u i' =
          perturbedMark m M c d u j' + perturbedMark m M c d u i := by
        simp only [perturbedMark]
        omega
      have hmemj : perturbedMark m M c d u j ∈ X.image (perturbedMark m M c d u) :=
        Finset.mem_image_of_mem _ hj
      have hmemi : perturbedMark m M c d u i ∈ X.image (perturbedMark m M c d u) :=
        Finset.mem_image_of_mem _ hi
      have hmemj' : perturbedMark m M c d u j' ∈ X.image (perturbedMark m M c d u) :=
        Finset.mem_image_of_mem _ hj'
      have hmemi' : perturbedMark m M c d u i' ∈ X.image (perturbedMark m M c d u) :=
        Finset.mem_image_of_mem _ hi'
      have hne : perturbedMark m M c d u j ≠ perturbedMark m M c d u i := by
        intro hh
        have := hinj hj hi hh
        omega
      have hp := Erdos30Upper.sidon_difference_unique hs hmemj hmemi hmemj' hmemi'
        hne hpert
      have hjj' : j = j' := hinj hj hj' hp.1
      have hii' : i = i' := hinj hi hi' hp.2
      simp [hii', hjj']
  have hp : P.card = X.card.choose 2 := by
    dsimp [P]
    exact Finset.card_product_filter_lt
  have hcard : 2 * P.card = X.card * (X.card - 1) := by
    rw [hp]
    have h := Nat.descFactorial_eq_factorial_mul_choose X.card 2
    simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm] using h.symm
  have hbound' : P.card ≤ 2 * (m - 1) * (2 * R + 1) := by
    simpa [Finset.card_product, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hbound
  calc
    X.card * (X.card - 1) = 2 * P.card := hcard.symm
    _ ≤ 2 * (2 * (m - 1) * (2 * R + 1)) := Nat.mul_le_mul_left 2 hbound'
    _ = 4 * (m - 1) * (2 * R + 1) := by ring

/-- The index is assigned one of the finitely many affine residue rules. -/
def piecewiseMark {ι : Type*} (m M : ℕ) (c d : ι → ℕ)
    (label : ℕ → ι) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  perturbedMark m M (c (label i)) (d (label i)) u i

/-- Piecewise affine modular tables, with `T.card` possible affine rules and
    arbitrary perturbations of range `R`, obey a uniform quadratic packing
    bound.  The partition and perturbation may depend on the whole set. -/
theorem piecewise_affine_table_packing {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (m M R : ℕ) (hm : 0 < m) (c d : ι → ℕ)
    (label : ℕ → ι) (X : Finset ℕ) (u : ℕ → ℕ)
    (hX : ∀ i ∈ X, i < m) (hu : ∀ i ∈ X, u i ≤ R)
    (hlabel : ∀ i ∈ X, label i ∈ T)
    (hinj : Set.InjOn (piecewiseMark m M c d label u) (X : Set ℕ))
    (hs : IsSidon (((X.image (piecewiseMark m M c d label u)) : Finset ℕ) : Set ℕ)) :
    X.card ^ 2 ≤ T.card * X.card + 4 * T.card ^ 2 * (m - 1) * (2 * R + 1) := by
  classical
  let rows : ι → Finset ℕ := fun t => X.filter (fun i => label i = t)
  have hrow (t : ι) (ht : t ∈ T) :
      (rows t).card * ((rows t).card - 1) ≤ 4 * (m - 1) * (2 * R + 1) := by
    apply perturbed_affine_table_packing m M (c t) (d t) R hm (rows t) u
    · intro i hi
      exact hX i (Finset.mem_filter.mp hi).1
    · intro i hi
      exact hu i (Finset.mem_filter.mp hi).1
    · intro i hi j hj heq
      have hiX := (Finset.mem_filter.mp hi).1
      have hjX := (Finset.mem_filter.mp hj).1
      have hit := (Finset.mem_filter.mp hi).2
      have hjt := (Finset.mem_filter.mp hj).2
      apply hinj hiX hjX
      simpa [piecewiseMark, hit, hjt] using heq
    · apply Set.IsSidon.subset hs
      intro y hy
      change y ∈ (rows t).image (perturbedMark m M (c t) (d t) u) at hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨i, (Finset.mem_filter.mp hi).1, ?_⟩
      have hit := (Finset.mem_filter.mp hi).2
      simp [piecewiseMark, hit]
  have hsum : (∑ t ∈ T, (rows t).card) = X.card := by
    have h := Erdos30ProductBarrier.column_degree_sum X T
      (fun i => ({label i} : Finset ι)) (by
        intro i hi j hj
        simp only [Finset.mem_singleton] at hj
        subst j
        exact hlabel i hi)
    simpa [Erdos30ProductBarrier.columnRows, rows, eq_comm] using h
  have hpair : (∑ t ∈ T, (rows t).card * ((rows t).card - 1)) ≤
      T.card * (4 * (m - 1) * (2 * R + 1)) := by
    calc
      (∑ t ∈ T, (rows t).card * ((rows t).card - 1)) ≤
          ∑ _t ∈ T, (4 * (m - 1) * (2 * R + 1)) := by
        apply Finset.sum_le_sum
        intro t ht
        exact hrow t ht
      _ = T.card * (4 * (m - 1) * (2 * R + 1)) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) T
    (fun t => (rows t).card) (fun _ => 1)
  have hcs' : (∑ t ∈ T, (rows t).card) ^ 2 ≤
      T.card * ∑ t ∈ T, (rows t).card ^ 2 := by
    simpa [mul_comm] using hcs
  have hsquare : (∑ t ∈ T, (rows t).card ^ 2) =
      (∑ t ∈ T, (rows t).card) +
        ∑ t ∈ T, (rows t).card * ((rows t).card - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    cases (rows t).card with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one]; ring
  rw [hsquare, hsum] at hcs'
  calc
    X.card ^ 2 ≤ T.card * (X.card + ∑ t ∈ T, (rows t).card * ((rows t).card - 1)) := hcs'
    _ ≤ T.card * (X.card + T.card * (4 * (m - 1) * (2 * R + 1))) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hpair _)
    _ = T.card * X.card + 4 * T.card ^ 2 * (m - 1) * (2 * R + 1) := by ring

/-- An explicit compressed prime-field example. -/
def compressed13 : Finset ℕ :=
  (Finset.range 12).image (fun i => i + 11 * ((i + 13 - (2 ^ i % 13)) % 13))

/-- The three visible marks form an arithmetic progression, so this exact
    finite compressed example is not Sidon. -/
theorem compressed13_not_sidon : ¬ IsSidon (compressed13 : Set ℕ) := by
  intro hs
  have h15 : 15 ∈ compressed13 := by
    apply Finset.mem_image.mpr
    refine ⟨4, by norm_num, ?_⟩
    norm_num
  have h53 : 53 ∈ compressed13 := by
    apply Finset.mem_image.mpr
    refine ⟨9, by norm_num, ?_⟩
    norm_num
  have h91 : 91 ∈ compressed13 := by
    apply Finset.mem_image.mpr
    refine ⟨3, by norm_num, ?_⟩
    norm_num
  have h := hs 15 h15 53 h53 91 h91 53 h53 (by norm_num)
  norm_num at h

end Erdos30RuzsaCompression
