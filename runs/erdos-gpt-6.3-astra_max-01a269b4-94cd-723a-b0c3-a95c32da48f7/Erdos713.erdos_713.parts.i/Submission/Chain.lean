import Submission.TestDef

/-!
# Dimension bounds and the chain rule for tests

The threshold test can single out the tails on which a given test has
large sections. Counting over these tails, or over their complement, gives
the two directions of the chain rule.
-/

namespace EP713.Tower
open Filter Finset
open scoped Classical

variable (T : Tower) {n : ℕ} {r : ℝ}

private lemma size_mono {W : ℕ → Type} {S : ∀ i, Finset (W i)} {s : ℝ}
    (h : T.sizeAtMost S r) (hrs : r ≤ s) : T.sizeAtMost S s :=
  Eventually.mono h fun i hi => hi.trans (Real.rpow_le_rpow_of_exponent_le (T.q_gt i).le hrs)

private lemma size_nonneg {W : ℕ → Type} {S : ∀ i, Finset (W i)}
    (h : T.sizeAtMost S r) (hne : ∀ᶠ i in uf, (S i).Nonempty) : 0 ≤ r := by
  obtain ⟨i, hp, hi⟩ := (hne.and h).exists
  apply (Real.rpow_le_rpow_left_iff (T.q_gt i)).mp
  rw [Real.rpow_zero]
  exact (Nat.one_le_cast.mpr (card_pos.mpr hp)).trans hi

private lemma bd_nonneg {a : Fin n → T.Point} (h : T.bd a r) : 0 ≤ r := by
  obtain ⟨R, hR, hsize⟩ := h
  exact T.size_nonneg hsize (Eventually.mono hR fun _ hi => ⟨_, hi⟩)

private lemma sb_nonneg {x : T.Point} {a : Fin n → T.Point} (h : T.sb x a r) : 0 ≤ r := by
  obtain ⟨R, hR, hsize⟩ := h
  exact T.size_nonneg hsize ((T.sat_vect a R x |>.mp hR).mono fun _ hi => ⟨_, hi⟩)

private lemma bd_top (a : Fin n → T.Point) : T.bd a (2*n) := by
  refine ⟨.top n, Eventually.of_forall (fun i => by simp [eval]), Eventually.of_forall fun i => ?_⟩
  simp only [eval, card_univ, Fintype.card_fun, Base, Fintype.card_fin, Nat.cast_pow]
  rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]

private lemma sb_top (x : T.Point) (a : Fin n → T.Point) : T.sb x a 2 := by
  refine ⟨.top (n+1), Eventually.of_forall (fun i => by simp [eval]),
    Eventually.of_forall fun i => ?_⟩
  calc
    _ ≤ (Fintype.card (T.Base i) : ℝ) := Nat.cast_le.mpr (card_le_univ _)
    _ = _ := by simp [Base]

lemma dim_le {a : Fin n → T.Point} (h : T.bd a r) : T.dim a ≤ r :=
  csInf_le (s := {t | T.bd a t}) ⟨0, fun _ ht => T.bd_nonneg ht⟩ h

lemma sd_le {x : T.Point} {a : Fin n → T.Point} (h : T.sb x a r) : T.sd x a ≤ r :=
  csInf_le (s := {t | T.sb x a t}) ⟨0, fun _ ht => T.sb_nonneg ht⟩ h

lemma dim_nonneg (a : Fin n → T.Point) : 0 ≤ T.dim a :=
  le_csInf (s := {t | T.bd a t}) ⟨_, T.bd_top a⟩ fun _ ht => T.bd_nonneg ht

lemma sd_nonneg (x : T.Point) (a : Fin n → T.Point) : 0 ≤ T.sd x a :=
  le_csInf (s := {t | T.sb x a t}) ⟨_, T.sb_top x a⟩ fun _ ht => T.sb_nonneg ht

lemma bd_of_lt {a : Fin n → T.Point} (h : T.dim a < r) : T.bd a r := by
  obtain ⟨t, ⟨R, hR, hsize⟩, ht⟩ := exists_lt_of_csInf_lt (s := {t | T.bd a t}) ⟨_, T.bd_top a⟩ h
  exact ⟨R, hR, T.size_mono hsize ht.le⟩

lemma sb_of_lt {x : T.Point} {a : Fin n → T.Point} (h : T.sd x a < r) : T.sb x a r := by
  obtain ⟨t, ⟨R, hR, hsize⟩, ht⟩ := exists_lt_of_csInf_lt (s := {t | T.sb x a t})
    ⟨_, T.sb_top x a⟩ h
  exact ⟨R, hR, T.size_mono hsize ht.le⟩

lemma dim_le_top (a : Fin n → T.Point) : T.dim a ≤ 2*n := T.dim_le (T.bd_top a)

private lemma mem_restrict (i : ℕ) (S : Test (n+1)) (R : Test n) (v : Fin (n+1) → T.Base i) :
    v ∈ T.eval i (.meet S (.pull Fin.succ R)) ↔ v ∈ T.eval i S ∧ v ∘ Fin.succ ∈ T.eval i R := by
  simp [eval]

/-- Count a test restricted to an arbitrary test on its tail, one slice at a time. -/
private lemma card_restrict (i : ℕ) (S : Test (n+1)) (R : Test n) :
    ((T.eval i (.meet S (.pull Fin.succ R))).card : ℝ) =
      ∑ b ∈ T.eval i R, ((slice (T.eval i S) b).card : ℝ) := by
  have heq : T.eval i (.meet S (.pull Fin.succ R)) =
      (T.eval i S).filter (fun v => v ∘ Fin.succ ∈ T.eval i R) := by
    ext v
    rw [T.mem_restrict, mem_filter]
  rw [heq, ← sum_card_fiberwise_eq_card_filter (T.eval i S) (T.eval i R)
    (fun v => v ∘ Fin.succ), Nat.cast_sum]
  refine sum_congr rfl fun b _ => congrArg (Nat.cast : ℕ → ℝ) ?_
  refine card_bij' (fun v _ => v 0) (fun y _ => vect y b) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hS, hb⟩ := mem_filter.mp hv
    simp only [slice, mem_filter, mem_univ, true_and]
    rw [← hb, show vect (v 0) (v ∘ Fin.succ) = v from Fin.cons_self_tail v]
    exact hS
  · intro y hy
    simp only [slice, mem_filter, mem_univ, true_and] at hy
    exact mem_filter.mpr ⟨hy, rfl⟩
  · intro v hv
    rw [← (mem_filter.mp hv).2]
    exact Fin.cons_self_tail v
  · intro _ _; rfl

private lemma mem_threshold (i : ℕ) (S : Test (n+1)) (s : ℚ) (b : Fin n → T.Base i) :
    b ∈ T.eval i (.threshold s S) ↔ (T.q i : ℝ)^(s:ℝ) ≤ (slice (T.eval i S) b).card := by
  simp [eval]

private lemma mem_small (i : ℕ) (R : Test n) (S : Test (n+1)) (s : ℚ) (b : Fin n → T.Base i) :
    b ∈ T.eval i (.meet R (.neg (.threshold s S))) ↔
      b ∈ T.eval i R ∧ ((slice (T.eval i S) b).card : ℝ) < (T.q i : ℝ)^(s:ℝ) := by
  simp [eval]

/-- For the upper bound, keep just the tails in `R` with small sections of `S`. -/
private lemma size_small (R : Test n) (S : Test (n+1)) (s : ℚ)
    (hR : T.sizeAtMost (fun i => T.eval i R) r) :
    T.sizeAtMost (fun i => T.eval i (.meet S (.pull Fin.succ (.meet R (.neg (.threshold s S))))))
      (r + (s:ℝ)) := by
  let A := Test.meet R (.neg (.threshold s S))
  refine Eventually.mono hR fun i hi => ?_
  have hsub : T.eval i A ⊆ T.eval i R := fun b hb => ((T.mem_small i R S s b).mp hb).1
  rw [T.card_restrict, Real.rpow_add (T.q_pos i)]
  calc
    _ ≤ ∑ _b ∈ T.eval i A, (T.q i:ℝ)^(s:ℝ) :=
      sum_le_sum fun b hb => ((T.mem_small i R S s b).mp hb).2.le
    _ = ((T.eval i A).card : ℝ) * (T.q i:ℝ)^(s:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans hi)
      (Real.rpow_nonneg (T.q_pos i).le _)

/-- For the lower bound, each tail in the threshold test accounts for at least `q^s`
members of `S`. -/
private lemma size_threshold (S : Test (n+1)) (s : ℚ)
    (hS : T.sizeAtMost (fun i => T.eval i S) r) :
    T.sizeAtMost (fun i => T.eval i (.threshold s S)) (r - (s:ℝ)) := by
  let A := Test.threshold s S
  refine Eventually.mono hS fun i hi => ?_
  rw [Real.rpow_sub (T.q_pos i), le_div_iff₀ (Real.rpow_pos_of_pos (T.q_pos i) _)]
  calc
    _ = ∑ _b ∈ T.eval i A, (T.q i:ℝ)^(s:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ T.eval i A, ((slice (T.eval i S) b).card : ℝ) :=
      sum_le_sum fun b hb => (T.mem_threshold i S s b).mp hb
    _ = _ := (T.card_restrict i S A).symm
    _ ≤ ((T.eval i S).card : ℝ) := Nat.cast_le.mpr (card_le_card (by rw [eval]; exact inter_subset_left))
    _ ≤ _ := hi

private lemma chain_upper (x : T.Point) (a : Fin n → T.Point) :
    T.dim (vect x a) ≤ T.dim a + T.sd x a := by
  by_contra! h
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (lt_sub_iff_add_lt'.mpr h)
  obtain ⟨r, ⟨R, hR, hsizeR⟩, hr⟩ := exists_lt_of_csInf_lt (s := {r | T.bd a r})
    ⟨_, T.bd_top a⟩ (lt_sub_comm.mp hs')
  obtain ⟨t, ⟨S, hS, hsizeS⟩, ht⟩ := exists_lt_of_csInf_lt (s := {t | T.sb x a t})
    ⟨_, T.sb_top x a⟩ hs
  apply (lt_sub_iff_add_lt.mp hr).not_ge
  refine T.dim_le ⟨_, ?_, T.size_small R S s hsizeR⟩
  refine (Eventually.and hS (Eventually.and hR hsizeS)).mono fun i hi => ?_
  rw [T.mem_restrict, T.mem_small]
  refine ⟨hi.1, ?_⟩
  rw [tuple_vect]
  exact ⟨hi.2.1, lt_of_le_of_lt hi.2.2 (Real.rpow_lt_rpow_of_exponent_lt (T.q_gt i) ht)⟩

private lemma chain_lower (x : T.Point) (a : Fin n → T.Point) :
    T.dim a + T.sd x a ≤ T.dim (vect x a) := by
  refine le_csInf (s := {r | T.bd (vect x a) r}) ⟨_, T.bd_top _⟩ ?_
  rintro t ⟨S, hS, hsize⟩
  by_contra! h
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (sub_lt_iff_lt_add'.mpr h)
  apply (sub_lt_comm.mp hs).not_ge
  refine T.dim_le ⟨.threshold s S, ?_, T.size_threshold S s hsize⟩
  have hnot : ¬ T.sizeAtMost (T.near a S) (s:ℝ) :=
    fun he => hs'.not_ge (T.sd_le ⟨S, hS, he⟩)
  have hlarge : ∀ᶠ i in uf, ¬ ((T.near a S i).card : ℝ) ≤ (T.q i:ℝ)^(s:ℝ) :=
    Ultrafilter.eventually_not.mpr hnot
  exact hlarge.mono fun i hi => (T.mem_threshold i S s _).mpr (lt_of_not_ge hi).le

lemma dim_chain (x : T.Point) (a : Fin n → T.Point) :
    T.dim (vect x a) = T.dim a + T.sd x a :=
  le_antisymm (T.chain_upper x a) (T.chain_lower x a)

end EP713.Tower
