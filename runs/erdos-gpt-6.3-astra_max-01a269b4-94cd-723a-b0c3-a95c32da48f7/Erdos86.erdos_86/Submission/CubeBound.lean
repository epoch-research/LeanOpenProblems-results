import FormalConjecturesUtil

/-!
# Square-free direction systems

`newDirections` is a weighted double count for *all* square-free systems. The
condition `Stable` is an extra hypothesis about the missing edges, not part of
the definition `Good`.
-/

open Finset SimpleGraph

namespace CubeBound

noncomputable section

variable {V ι : Type*} [DecidableEq ι]

structure Good (T : ι → Equiv.Perm V) (J : Finset ι) (S : V → Finset ι) : Prop where
  sub : ∀ x, S x ⊆ J
  sym : ∀ x i, i ∈ S (T i x) ↔ i ∈ S x
  sq : ∀ x i j, i ∈ S x → j ∈ S x → j ∈ S (T i x) → i ∈ S (T j x) → i = j

def Stable (T : ι → Equiv.Perm V) (J : Finset ι) (S : V → Finset ι) : Prop :=
  ∀ x i, i ∈ J → i ∉ S x → S (T i x) = S x

variable {T : ι → Equiv.Perm V} {J : Finset ι} {S : V → Finset ι}

/-- Among pairs of active directions, at most one of the two orders
can keep the second direction active. This includes the diagonal correction. -/
theorem Good.oldDirections (h : Good T J S) (x : V) :
    (∑ i ∈ S x, (#(S (T i x) ∩ S x) : ℝ)) ≤
      ((#(S x) : ℝ)^2 + #(S x)) / 2 := by
  let f (i j : ι) : ℝ := if j ∈ S (T i x) then 1 else 0
  have hc : ∀ i, (∑ j ∈ S x, f i j) = (#(S (T i x) ∩ S x) : ℝ) := by
    intro i
    simp only [f, sum_boole, filter_mem_eq_inter, inter_comm]
  have hd (i : ι) (hi : i ∈ S x) :
      (∑ j ∈ S x, (f i j + f j i)) ≤ ∑ j ∈ S x, ((1:ℝ) + if i = j then 1 else 0) := by
    refine sum_le_sum fun j hj ↦ ?_
    dsimp only [f]
    split_ifs <;> norm_num
    exact ‹i ≠ j› (h.sq x i j hi hj (by assumption) (by assumption))
  have he := sum_le_sum hd
  have ha (i : ι) (hi : i ∈ S x) :
      (∑ j ∈ S x, ((1:ℝ) + if i = j then 1 else 0)) = (#(S x) : ℝ) + 1 := by
    rw [sum_add_distrib, sum_ite_eq]
    simp [hi]
  rw [sum_congr rfl ha, sum_const, nsmul_eq_mul] at he
  simp only [sum_add_distrib] at he
  rw [sum_comm (f := fun i j ↦ f j i)] at he
  simp_rw [hc] at he
  linarith

variable [Fintype V] {w : V → ℝ}

theorem Good.reverse (h : Good T J S) (hw : ∀ x i, i ∈ J → w (T i x) = w x) (g : V → ℝ) :
    (∑ x, w x * ∑ i ∈ S x, g (T i x)) = ∑ x, w x * (#(S x) * g x) := by
  have reindex (u : V → ι → ℝ) :
      (∑ x, w x * ∑ i ∈ S x, u x i) =
        ∑ i ∈ J, ∑ x, if i ∈ S x then w x * u x i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, mul_sum, filter_mem_eq_inter, inter_eq_right.mpr (h.sub x)]
  calc
    _ = ∑ i ∈ J, ∑ x, if i ∈ S x then w x * g (T i x) else 0 := reindex (fun x i ↦ g (T i x))
    _ = ∑ i ∈ J, ∑ x, if i ∈ S x then w x * g x else 0 := by
      refine sum_congr rfl fun i hi ↦ ?_
      refine sum_equiv (T i) (by simp) fun x _ ↦ ?_
      simp only [h.sym, hw x i hi]
    _ = _ := by simpa [sum_const, nsmul_eq_mul] using (reindex (fun x _ ↦ g x)).symm

/-- Bound the second moment of the degree using activations of formerly
inactive directions. No assumption on the missing edges is needed. -/
theorem Good.newDirections (h : Good T J S) (hw : ∀ x i, i ∈ J → w (T i x) = w x)
    (hw0 : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (((#(S x) : ℝ)^2 - #(S x)) / 2)) ≤
      ∑ x, w x * ∑ i ∈ S x, (#(S (T i x) \ S x) : ℝ) := by
  have htot := h.reverse hw (fun x ↦ (#(S x) : ℝ))
  have hcard (x : V) (i : ι) : (#(S (T i x) \ S x) : ℝ) =
      #(S (T i x)) - (#(S (T i x) ∩ S x) : ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_inter (S (T i x)) (S x)
  simp_rw [hcard, sum_sub_distrib, mul_sub]
  rw [sum_sub_distrib, htot, ← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw0 x)
  linarith [h.oldDirections x]


/-- Each fiber of `S` contributes a smaller problem with directions `J \\ B`.
This inequality does not assume stability. -/
theorem Good.of_fiber_bounds (h : Good T J S) (hw : ∀ x i, i ∈ J → w (T i x) = w x)
    (hw0 : ∀ x, 0 ≤ w x) {a C : ℝ} (ha : 1 / 2 < a) (hC : 0 < C)
    (hlarge : 1 / 2 ≤ (a - 1 / 2) * (a * #J + C))
    (hb : ∀ B ⊆ J, ∀ i ∈ B,
      (∑ x ∈ univ with S x = B, w x * (#(S (T i x) \ B) : ℝ)) ≤
        (a * #(J \ B) + C) * ∑ x ∈ univ with S x = B, w x) :
    (∑ x, w x * (#(S x) : ℝ)) ≤ (a * #J + C) * ∑ x, w x := by
  have aux (B : Finset ι) (hB : B ⊆ J) :
      (∑ x ∈ univ with S x = B, w x * ∑ i ∈ S x, (#(S (T i x) \ S x) : ℝ)) ≤
        ∑ x ∈ univ with S x = B, w x * (#(S x) * (a * (#J - (#(S x) : ℝ)) + C)) := by
    have hr : (#(J \ B) : ℝ) = #J - (#B : ℝ) := by
      rw [card_sdiff_of_subset hB, Nat.cast_sub (card_le_card hB)]
    calc
      _ = ∑ i ∈ B, ∑ x ∈ univ with S x = B, w x * (#(S (T i x) \ B) : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [(mem_filter.mp hx).2, mul_sum]
      _ ≤ ∑ i ∈ B, (a * #(J \ B) + C) * ∑ x ∈ univ with S x = B, w x := sum_le_sum (hb B hB)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_sum, mul_sum]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [(mem_filter.mp hx).2, hr]
        ring
  have hf := sum_le_sum (s := J.powerset) fun B hB ↦ aux B (mem_powerset.mp hB)
  have hs (x : V) (_ : x ∈ (univ : Finset V)) : S x ∈ J.powerset := mem_powerset.mpr (h.sub x)
  rw [sum_fiberwise_of_maps_to hs, sum_fiberwise_of_maps_to hs] at hf
  have hineq := (h.newDirections hw hw0).trans hf
  let L : ℝ := a * #J + C
  have ha0 : 0 < a := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hpoint (m : ℝ) (hm : 0 ≤ m) :
      (a + 1/2) * L * (m - L) ≤ (m^2 - m)/2 - m * (a * (#J - m) + C) := by
    have h1 := mul_nonneg (sub_nonneg.mpr hlarge) hm
    have h2 := mul_nonneg (show 0 ≤ a + 1/2 by linarith) (sq_nonneg (m - L))
    dsimp only [L] at h2 ⊢
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < (a + 1 / 2) * L by positivity)
  rw [← sub_nonpos, ← mul_sub, mul_sum, ← sum_sub_distrib, mul_sum]
  apply le_trans _ (sub_nonpos.mpr hineq)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  calc
    _ = w x * ((a + 1 / 2) * L * ((#(S x) : ℝ) - L)) := by dsimp only [L]; ring
    _ ≤ _ := by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hpoint _ (by positivity)) (hw0 x)

omit [Fintype V] in
/-- Translate by `i`, then keep only the directions outside `B`. -/
theorem Good.translated (h : Good T J S) (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (B : Finset ι) (i : ι) : Good T (J \ B) (fun x ↦ S (T i x) \ B) where
  sub _ := sdiff_subset_sdiff (h.sub _) Subset.rfl
  sym x j := by simp only [mem_sdiff, comm i j x, h.sym]
  sq x j k hj hk hkj hjk := by
    simp only [mem_sdiff, comm i j x, comm i k x] at hj hk hkj hjk
    exact h.sq _ _ _ hj.1 hk.1 hkj.1 hjk.1

omit [Fintype V] in
theorem Stable.translated (h : Stable T J S) (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (B : Finset ι) (i : ι) : Stable T (J \ B) (fun x ↦ S (T i x) \ B) := by
  intro x j hj hj'
  obtain ⟨hjJ,hjB⟩ := mem_sdiff.mp hj
  have hn : j ∉ S (T i x) := fun he ↦ hj' (mem_sdiff.mpr ⟨he,hjB⟩)
  dsimp
  rw [comm, h _ _ hjJ hn]

omit [Fintype V] in
/-- Constancy across missing edges is used to make the fiber measure invariant. -/
theorem Stable.fiber (hs : Stable T J S) (hg : Good T J S)
    (hw : ∀ x i, i ∈ J → w (T i x) = w x) (B : Finset ι) (x : V) (j : ι) (hj : j ∈ J \ B) :
    (if S (T j x) = B then w (T j x) else 0) = if S x = B then w x else 0 := by
  obtain ⟨hjJ, hjB⟩ := mem_sdiff.mp hj
  rw [hw x j hjJ]
  by_cases hx : j ∈ S x
  · have hne : S x ≠ B := by rintro rfl; contradiction
    have hne' : S (T j x) ≠ B := fun he ↦ hjB (he ▸ (hg.sym x j).mpr hx)
    rw [if_neg hne, if_neg hne']
  · rw [hs _ _ hjJ hx]

/-- The finite weighted estimate for square-free systems stable at missing edges. -/
theorem stable_bound (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (hg : Good T J S) (hs : Stable T J S)
    (hw : ∀ x i, i ∈ J → w (T i x) = w x) (hw0 : ∀ x, 0 ≤ w x)
    {a C : ℝ} (ha : 1 / 2 < a) (hC : 0 < C) (hgap : 1 / 2 ≤ (a - 1/2) * C) :
    (∑ x, w x * (#(S x) : ℝ)) ≤ (a * #J + C) * ∑ x, w x := by
  induction J using Finset.strongInductionOn generalizing S w with
  | _ J ih =>
    refine hg.of_fiber_bounds hw hw0 ha hC ?_ ?_
    · have ha0 : 0 < a := by linarith
      apply hgap.trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by linarith)
    intro B hB i hi
    have := ih (J \ B) (sdiff_ssubset hB ⟨i,hi⟩) (w := fun x ↦ if S x = B then w x else 0)
      (hg.translated comm B i) (hs.translated comm B i) (hs.fiber hg hw B)
      (fun x ↦ by split <;> simp [hw0])
    simpa only [ite_mul, zero_mul, ← sum_filter] using this

/-- Unrestricted finite bound, without the stability hypothesis. -/
theorem Good.coarse (h : Good T J S) :
    (∑ x, (#(S x) : ℝ)) ≤ ((2 * #J + 1) / 3) * (Fintype.card V : ℝ) := by
  let m (x : V) := (#(S x) : ℝ)
  have hd (x : V) :
      (∑ i ∈ S x, (#(S (T i x) \ S x) : ℝ)) ≤ m x * (#J - m x) := by
    calc
      _ ≤ ∑ _ ∈ S x, (#(J \ S x) : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        exact_mod_cast card_le_card (sdiff_subset_sdiff (h.sub _) Subset.rfl)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (h.sub x),
                    Nat.cast_sub (card_le_card (h.sub x))]
  have hc : (∑ x, (m x ^ 2 - m x) / 2) ≤ ∑ x, m x * (#J - m x) := by
    have h₁ := h.newDirections (w := fun _ ↦ 1) (by simp) (by simp)
    simp only [one_mul] at h₁
    exact h₁.trans (sum_le_sum fun x _ ↦ hd x)
  let L : ℝ := (2 * #J + 1) / 3
  have hL : 0 < L := by dsimp [L]; positivity
  have hp (x : V) :
      3 * L / 2 * (m x - L) ≤ (m x ^ 2 - m x) / 2 - m x * (#J - m x) := by
    have hpos := sq_nonneg (m x - L)
    dsimp [L] at hpos ⊢
    linarith
  have he := sum_le_sum (s := univ) fun x _ ↦ hp x
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at he
  have hlt := nonpos_of_mul_nonpos_right (he.trans (sub_nonpos.mpr hc))
    (show 0 < 3 * L / 2 by positivity)
  rw [mul_comm L]
  exact sub_nonpos.mp hlt

/-- A sign for each edge, positive on the chosen ones. -/
def sign (S : V → Finset ι) (x : V) (i : ι) : ℝ := if i ∈ S x then 1 else -1

/-- Indicator of a face on which all four edges are absent. -/
def emptySq (T : ι → Equiv.Perm V) (S : V → Finset ι) (x : V) (i j : ι) : ℝ :=
  if i ∉ S x ∧ j ∉ S x ∧ j ∉ S (T i x) ∧ i ∉ S (T j x) then 1 else 0

/-- The face with two present opposite edges and no other present edges. -/
def opposite (T : ι → Equiv.Perm V) (S : V → Finset ι) (x : V) (i j : ι) : ℝ :=
  if (i ∈ S x ∧ j ∉ S x ∧ j ∉ S (T i x) ∧ i ∈ S (T j x)) ∨
    (i ∉ S x ∧ j ∈ S x ∧ j ∈ S (T i x) ∧ i ∉ S (T j x)) then 1 else 0

def excess (T : ι → Equiv.Perm V) (S : V → Finset ι) (x : V) (i j : ι) : ℝ :=
  if i = j then 1 else emptySq T S x i j - opposite T S x i j

omit [Fintype V] in
theorem Good.face (h : Good T J S) (x : V) (i j : ι) :
    (sign S x i + sign S (T j x) i) * (sign S x j + sign S (T i x) j) =
      4 * excess T S x i j := by
  by_cases hne : i = j
  · subst j
    by_cases hi : i ∈ S x <;> norm_num [excess, sign, h.sym, hi]
  have hsq := h.sq x i j
  by_cases hi : i ∈ S x <;> by_cases hj : j ∈ S x <;>
    by_cases hji : j ∈ S (T i x) <;> by_cases hij : i ∈ S (T j x) <;>
    norm_num [excess, hne, sign, emptySq, opposite, hi, hj, hji, hij]
  exact hne (hsq hi hj hji hij)

omit [Fintype V] in
theorem Good.sign_shift (h : Good T J S) (x : V) (i : ι) : sign S (T i x) i = sign S x i := by
  simp only [sign, h.sym]

theorem Good.pair_identity (h : Good T J S) (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (i j : ι) : (∑ x, sign S x i * sign S x j) = ∑ x, excess T S x i j := by
  let g (x : V) := sign S x i * sign S x j
  have hf (x : V) : g x + g (T i x) + (g (T j x) + g (T i (T j x))) = 4 * excess T S x i j := by
    have hij : sign S (T i (T j x)) j = sign S (T i x) j := by rw [comm, h.sign_shift]
    dsimp [g]
    rw [h.sign_shift, h.sign_shift, h.sign_shift, hij, ← h.face]
    ring
  have he := sum_congr (s₁ := univ) rfl fun x _ ↦ hf x
  have hs := Equiv.sum_comp (T j) (fun x ↦ g (T i x))
  simp only [sum_add_distrib, ← mul_sum] at he
  rw [hs, Equiv.sum_comp (T i) g, Equiv.sum_comp (T j) g] at he
  change (∑ x, g x) = _
  linarith

/-- Exact identity. The `i=j` contributions on the right are 1,
and all other terms are empty-face indicators minus opposite-pair indicators. -/
theorem Good.signed_count (h : Good T J S) (comm : ∀ i j x, T i (T j x) = T j (T i x)) :
    (∑ x, (2 * (#(S x) : ℝ) - #J)^2) = ∑ i ∈ J, ∑ j ∈ J, ∑ x, excess T S x i j := by
  have hsum (x : V) : 2 * (#(S x) : ℝ) - #J = ∑ i ∈ J, sign S x i := by
    have hs (i : ι) : sign S x i = 2 * (if i ∈ S x then 1 else 0) - 1 := by
      by_cases hi : i ∈ S x <;> norm_num [sign, hi]
    simp_rw [hs]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (h.sub x)]
    simp
  simp_rw [hsum, pow_two, sum_mul, mul_sum, ← h.pair_identity comm]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ ↦ sum_comm)


/- ### Quantitative bound for sparse violations of `Stable` -/

/-- Saturating a set of errors along the orbits of the directions in `J`
increases its total weight by at most `2 ^ #J`. -/
theorem saturate (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (inv : ∀ i x, T i (T i x) = x) (J : Finset ι)
    (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) :
    ∃ u : V → ℝ, (∀ x, b x ≤ u x) ∧ (∀ i ∈ J, ∀ x, u (T i x) = u x) ∧
      (∑ x, u x) = 2 ^ #J * ∑ x, b x := by
  induction J using Finset.induction_on with
  | empty => exact ⟨b, fun _ ↦ le_rfl, by simp, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨u,h1,h2,h3⟩ := ih
    refine ⟨fun x ↦ u x + u (T i x), fun x ↦ (h1 x).trans (le_add_of_nonneg_right
      ((hb _).trans (h1 _))), ?_, ?_⟩
    · intro j hj x
      rcases mem_insert.mp hj with rfl | hj
      · dsimp; rw [inv, add_comm]
      · dsimp; rw [comm i j, h2 j hj, h2 j hj]
    · rw [sum_add_distrib, Equiv.sum_comp (T i) u, h3, card_insert_of_notMem hi, pow_succ]
      ring

/-- Indicator that `i` is missing at `x`, but following this missing edge
changes the activity of direction `j`. -/
def change (T : ι → Equiv.Perm V) (S : V → Finset ι) (x : V) (i j : ι) : ℝ :=
  if i ∉ S x ∧ ¬ (j ∈ S x ↔ j ∈ S (T i x)) then 1 else 0

def defect (T : ι → Equiv.Perm V) (S : V → Finset ι) (J : Finset ι) : ℝ :=
  ∑ x, ∑ i ∈ J, ∑ j ∈ J, change T S x i j

omit [Fintype V] in
lemma change_nonneg (x : V) (i j : ι) : 0 ≤ change T S x i j := by
  unfold change; split <;> norm_num

/-- Quantify the error in the weighted estimate when the field need not
be stable. This first bound is for a single dimension, before averaging. -/
theorem Good.with_errors (h : Good T J S)
    (comm : ∀ i j x, T i (T j x) = T j (T i x)) (inv : ∀ i x, T i (T i x) = x)
    {a C : ℝ} (ha : 1 / 2 < a) (hC : 0 < C) (hgap : 1 / 2 ≤ (a - 1/2) * C) :
    (∑ x, (#(S x) : ℝ)) ≤ (a * #J + C) * Fintype.card V + #J * 2 ^ #J * defect T S J := by
  let b (x : V) := ∑ i ∈ J, ∑ j ∈ J, change T S x i j
  have hb (x : V) : 0 ≤ b x :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ change_nonneg _ _ _
  obtain ⟨u, hub, hu, hsum⟩ := saturate comm inv J b hb
  have heq (x : V) (i : ι) (hi : i ∈ J) (hu' : u x < 1) (hni : i ∉ S x) :
      S (T i x) = S x := by
    ext j
    by_cases hj : j ∈ J
    · by_contra hn
      have hy : change T S x i j = 1 := by rw [change, if_pos ⟨hni, mt Iff.symm hn⟩]
      apply (not_le.mpr hu')
      rw [← hy]
      apply le_trans _ (hub x)
      apply le_trans _ (single_le_sum (f := fun k ↦ ∑ l ∈ J, change T S x k l)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ change_nonneg _ _ _) hi)
      exact single_le_sum (f := change T S x i) (fun _ _ ↦ change_nonneg _ _ _) hj
    · exact iff_of_false (mt (h.sub _ ·) hj) (mt (h.sub _ ·) hj)
  let R (x : V) := if u x < 1 then S x else ∅
  have hsub (x : V) : R x ⊆ S x := by unfold R; split <;> simp
  have hr : Good T J R := by
    refine ⟨fun x ↦ (hsub x).trans (h.sub x), ?_, ?_⟩
    · intro x i
      by_cases hi : i ∈ J
      · simp only [R, hu i hi]; split <;> simp [h.sym]
      · exact iff_of_false (mt ((hsub _).trans (h.sub _) ·) hi) (mt ((hsub _).trans (h.sub _) ·) hi)
    · intro x i j hi hj hji hij
      exact h.sq x i j (hsub _ hi) (hsub _ hj) (hsub _ hji) (hsub _ hij)
  have hs : Stable T J R := by
    intro x i hi hni
    by_cases hz : u x < 1
    · simp only [R, hu i hi, if_pos hz] at hni ⊢
      exact heq x i hi hz hni
    · simp [R, hu i hi, hz]
  have hstable := stable_bound comm hr hs (w := fun _ ↦ 1) (by simp) (by simp) ha hC hgap
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at hstable
  have hp (x : V) : (#(S x) : ℝ) ≤ #(R x) + #J * u x := by
    dsimp only [R]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((hb _).trans (hub _)))
    · rename_i hz
      have h1 : (#(S x) : ℝ) ≤ #J := by exact_mod_cast card_le_card (h.sub x)
      have h2 : (#J : ℝ) ≤ #J * u x := le_mul_of_one_le_right (by positivity) (not_lt.mp hz)
      simpa using h1.trans h2
  apply (sum_le_sum (s := univ) fun x _ ↦ hp x).trans
  rw [sum_add_distrib, ← mul_sum, hsum, ← mul_assoc]
  exact add_le_add_left hstable _


omit [Fintype V] in
lemma erase_sum (J : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ J, ∑ j ∈ J.erase i, f j) = ((#J : ℝ) - 1) * ∑ j ∈ J, f j := by
  have hh (i : ι) (hi : i ∈ J) : ∑ j ∈ J.erase i, f j = (∑ j ∈ J, f j) - f i :=
    eq_sub_of_add_eq (sum_erase_add _ _ hi)
  rw [sum_congr rfl hh, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

omit [Fintype V] in
lemma erase_pairs (J : Finset ι) (f : ι → ι → ℝ) (hf : ∀ i, f i i = 0) :
    (∑ i ∈ J, ∑ j ∈ J.erase i, ∑ k ∈ J.erase i, f j k) =
    ((#J : ℝ) - 2) * ∑ j ∈ J, ∑ k ∈ J, f j k := by
  have hi (i : ι) (hi : i ∈ J) :
      (∑ j ∈ J.erase i, ∑ k ∈ J.erase i, f j k) =
      (∑ j ∈ J, ∑ k ∈ J, f j k) - ∑ j ∈ J, f i j - ∑ j ∈ J, f j i := by
    have h1 (j : ι) : (∑ k ∈ J.erase i, f j k) = (∑ k ∈ J, f j k) - f j i :=
      eq_sub_of_add_eq (sum_erase_add _ _ hi)
    simp_rw [h1]
    rw [sum_sub_distrib, ← sum_erase_add _ _ hi,
      ← sum_erase_add _ (fun j ↦ f j i) hi, hf]
    ring
  rw [sum_congr rfl hi, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_comm (f := fun i j ↦ f j i)]
  ring

omit [Fintype V] in
theorem Good.restrict (h : Good T J S) (i : ι) : Good T (J.erase i) (fun x ↦ (S x).erase i) where
  sub x := erase_subset_erase _ (h.sub x)
  sym x j := by simp [h.sym]
  sq x j k hj hk hkj hjk := h.sq _ _ _ (mem_of_mem_erase hj) (mem_of_mem_erase hk)
    (mem_of_mem_erase hkj) (mem_of_mem_erase hjk)

omit [Fintype V] in
theorem Good.erase_card (h : Good T J S) (x : V) :
    (∑ i ∈ J, (#((S x).erase i) : ℝ)) = ((#J : ℝ) - 1) * #(S x) := by
  have hh (i : ι) : (∑ j ∈ J.erase i, if j ∈ S x then (1:ℝ) else 0) =
      #((S x).erase i) := by
    rw [sum_boole, filter_mem_eq_inter]
    congr 2
    ext j
    simp only [mem_inter, mem_erase]
    exact ⟨fun h' ↦ ⟨h'.1.1,h'.2⟩, fun h' ↦ ⟨⟨h'.1,h.sub x h'.2⟩, h'.2⟩⟩
  simp_rw [← hh]
  rw [erase_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (h.sub x)]

theorem Good.erase_defect (h : Good T J S) :
    (∑ i ∈ J, defect T (fun x ↦ (S x).erase i) (J.erase i)) =
      ((#J : ℝ) - 2) * defect T S J := by
  unfold defect
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← erase_pairs J (change T S x) (by intro i; simp [change, h.sym])]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ ?_
  simp [change, (mem_erase.mp hj).1, (mem_erase.mp hk).1]

theorem Good.restriction_estimate (h : Good T J S)
    (comm : ∀ i j x, T i (T j x) = T j (T i x)) (inv : ∀ i x, T i (T i x) = x)
    {a C b : ℝ} (ha : 1 / 2 < a) (hC : 0 < C) (hgap : 1 / 2 ≤ (a - 1/2) * C)
    (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ #J) (hb : a * m + C ≤ b * m) :
    ((#J : ℝ) - 1) * (∑ x, (#(S x) : ℝ)) ≤
      ((#J : ℝ) - 1) * (b * #J * Fintype.card V) + m * ((m:ℝ) - 1) * 2^m * defect T S J := by
  induction J using Finset.strongInductionOn generalizing S with
  | _ J ih =>
    by_cases he : m = #J
    · rw [← he]
      have h1 := h.with_errors comm inv ha hC hgap
      rw [← he] at h1
      have h2 := h1.trans (add_le_add_left
        (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ Fintype.card V)) _)
      have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
      apply (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (m:ℝ) - 1)).trans
      exact le_of_eq (by ring)
    have hJ : 2 < #J := by omega
    have hJR : (2:ℝ) < #J := by exact_mod_cast hJ
    have hstep (i : ι) (hi : i ∈ J) :
        ((#J : ℝ) - 2) * (∑ x, (#((S x).erase i) : ℝ)) ≤
          ((#J : ℝ) - 2) * (b * (#J - (1:ℝ)) * Fintype.card V) +
            m * ((m:ℝ) - 1) * 2^m * defect T (fun x ↦ (S x).erase i) (J.erase i) := by
      have hc : (#(J.erase i) : ℝ) = #J - (1:ℝ) := by
        rw [card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one]
      have h2 := ih (J.erase i) (erase_ssubset hi) (h.restrict i) (by
        rw [card_erase_of_mem hi]; omega)
      rw [hc, show (#J:ℝ)-1-1 = #J-2 by ring] at h2
      exact h2
    have h3 := sum_le_sum hstep
    rw [← mul_sum, sum_comm, sum_add_distrib, sum_const, ← mul_sum, h.erase_defect,
        nsmul_eq_mul] at h3
    simp_rw [h.erase_card] at h3
    rw [← mul_sum] at h3
    apply le_of_mul_le_mul_left _ (show 0 < (#J:ℝ) - 2 by linarith)
    linarith

section Cube
variable {n : ℕ}

abbrev Vertex (n : ℕ) := Fin n → Bool

def toggle (i : Fin n) (x : Vertex n) : Vertex n := fun j ↦ if j = i then !x j else x j

@[simp] theorem toggle_twice (i : Fin n) (x : Vertex n) : toggle i (toggle i x) = x := by
  funext j
  by_cases hj : j = i <;> simp [toggle, hj]

def step (i : Fin n) : Equiv.Perm (Vertex n) := Function.Involutive.toPerm _ (toggle_twice i)

@[simp] theorem step_apply (i : Fin n) (x : Vertex n) : step i x = toggle i x := rfl

theorem step_comm (i j : Fin n) (x : Vertex n) : step i (step j x) = step j (step i x) := by
  funext k
  simp only [step_apply, toggle]
  split_ifs <;> rfl

theorem toggle_ne (i : Fin n) (x : Vertex n) : toggle i x ≠ x := by
  intro h
  simpa [toggle] using congrFun h i

theorem toggle_inj (x : Vertex n) {i j : Fin n} (e : toggle i x = toggle j x) : i = j := by
  by_contra h
  simpa [toggle, h] using congrFun e i

def dirs (H : SimpleGraph (Vertex n)) (x : Vertex n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i ↦ H.Adj x (toggle i x))

@[simp] theorem mem_dirs {H : SimpleGraph (Vertex n)} {x : Vertex n} {i : Fin n} :
    i ∈ dirs H x ↔ H.Adj x (toggle i x) := by
  classical
  simp [dirs]

theorem of_adj {x y : Vertex n} (h : (hypercube n).Adj x y) : ∃ i, toggle i x = y := by
  rw [hypercube_adj, card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  funext j
  have hiff : x j ≠ y j ↔ j = i := by
    have := Finset.ext_iff.mp hi j
    simpa using this
  by_cases hj : j = i
  · have hne := hiff.mpr hj
    simp only [toggle, if_pos hj]
    cases hx : x j <;> cases hy : y j <;> simp_all
  · simp [toggle, hj, not_not.mp (mt hiff.mp hj)]

theorem dirs_count (H : SimpleGraph (Vertex n)) (hle : H ≤ hypercube n) :
    (∑ x, (#(dirs H x) : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
  classical
  have hd (x : Vertex n) : #(dirs H x) = H.degree x := by
    unfold SimpleGraph.degree
    apply card_bij (fun i _ ↦ toggle i x)
    · simp
    · exact fun _ _ _ _ ↦ toggle_inj x
    · intro y hy
      rw [mem_neighborFinset] at hy
      obtain ⟨i, rfl⟩ := of_adj (hle hy)
      exact ⟨i, mem_dirs.mpr hy, rfl⟩
  have he : H.edgeSet.ncard = #H.edgeFinset := by
    simpa only [coe_edgeFinset] using Set.ncard_coe_finset H.edgeFinset
  rw [he]
  simp_rw [hd]
  exact_mod_cast H.sum_degrees_eq_twice_card_edges

theorem four {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (e₁ : H.Adj a b) (e₂ : H.Adj b c) (e₃ : H.Adj c d) (e₄ : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ⊑ H := by
  let f : Fin 4 → W := ![a,b,c,d]
  have hf : ∀ {u v : Fin 4}, (cycleGraph 4).Adj u v → H.Adj (f u) (f v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact e₁
      | exact e₂
      | exact e₃
      | exact e₄
      | exact e₁.symm
      | exact e₂.symm
      | exact e₃.symm
      | exact e₄.symm
      | exact absurd huv (by decide)
  have inj : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v <;>
      first
      | rfl
      | exact absurd h e₁.ne
      | exact absurd h e₂.ne
      | exact absurd h e₃.ne
      | exact absurd h e₄.ne
      | exact absurd h hac
      | exact absurd h hbd
      | exact absurd h e₁.ne.symm
      | exact absurd h e₂.ne.symm
      | exact absurd h e₃.ne.symm
      | exact absurd h e₄.ne.symm
      | exact absurd h hac.symm
      | exact absurd h hbd.symm
  exact ⟨⟨⟨f, hf⟩, inj⟩⟩

theorem dirs_good (H : SimpleGraph (Vertex n)) (hn : ¬cycleGraph 4 ⊑ H) :
    Good step univ (dirs H) where
  sub _ := subset_univ _
  sym x i := by simp only [step_apply, mem_dirs, toggle_twice]; exact SimpleGraph.adj_comm _ _ _
  sq x i j hi hj hji hij := by
    simp only [mem_dirs, step_apply] at hi hj hji hij
    have hc : toggle i (toggle j x) = toggle j (toggle i x) := step_comm i j x
    rw [hc] at hij
    by_contra hne
    apply hn
    refine four hi hji hij.symm hj.symm ?_ ?_
    · intro h
      have h' := congrArg (toggle j) h
      rw [toggle_twice] at h'
      exact hne (toggle_inj x h'.symm)
    · exact fun h ↦ hne (toggle_inj x h)

/-- Convert a pointwise finite bound on the directed degree sum to the
edge-density normalization in Erdős 86. -/
theorem transfer {a C b : ℝ} (hab : a < b)
    (P : ∀ {n : ℕ}, SimpleGraph (Vertex n) → Prop)
    (bound : ∀ {n : ℕ} (H : SimpleGraph (Vertex n)), P H → Good step univ (dirs H) →
      (∑ x, (#(dirs H x) : ℝ)) ≤ (a * n + C) * 2^n) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Vertex n), H ≤ hypercube n → P H →
      b * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (b - a))
  refine Filter.eventually_atTop.mpr ⟨N + 1, ?_⟩
  intro n hn H hle hP he
  by_contra hn'
  have h1 : C / (b - a) < n := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega))
  have h2 : a * n + C < b * n := by linarith [(div_lt_iff₀ (by linarith : 0 < b-a)).mp h1]
  have h3 := bound H hP (dirs_good H hn')
  rw [dirs_count H hle] at h3
  have hp : (2:ℝ)^n = 2^(n-1) * 2 := by
    calc
      _ = (2:ℝ)^(n-1+1) := congrArg (fun m : ℕ ↦ (2:ℝ)^m) (by omega)
      _ = _ := pow_succ _ _
  apply (not_lt.mpr (show b * n * 2^n ≤ 2 * (H.edgeSet.ncard : ℝ) by rw [hp]; linarith))
  exact lt_of_le_of_lt h3 (mul_lt_mul_of_pos_right h2 (by positivity))

/-- Restricted case of the conjecture: no active-direction changes on a
missing edge. In particular this applies to the crossing graph of a partition
into subcubes. -/
theorem stable_case :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → Stable step univ (dirs H) →
        (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
          cycleGraph 4 ⊑ H := by
  intro ε hε
  refine transfer (a := 1/2 + ε/2) (C := 1/ε) (by linarith)
    (fun H ↦ Stable step univ (dirs H)) ?_
  intro n H hS hg
  have h := stable_bound step_comm hg hS (w := fun _ ↦ 1) (by simp) (by simp)
    (a := 1/2 + ε/2) (C := 1/ε) (by linarith) (by positivity)
    (by apply le_of_eq; field_simp; ring)
  simpa [Vertex, Fintype.card_fun] using h

/-- Consequence for arbitrary subgraphs at a threshold greater than 2/3. -/
theorem coarse_case (b : ℝ) (hb : 2 / 3 < b) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      b * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  have hf := transfer (C := 1/3) hb (fun _ ↦ True) (by
    intro n H _ hg
    simpa [Vertex, Fintype.card_fun, div_eq_mul_inv, add_mul, mul_assoc, mul_comm, mul_left_comm]
      using hg.coarse)
  simpa [Vertex] using hf

def emptySurplus {n : ℕ} (H : SimpleGraph (Vertex n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ x, if i = j then (0 : ℝ) else
    emptySq step (dirs H) x i j - opposite step (dirs H) x i j

/-- Positive edge-density excess forces a quadratic surplus of empty faces
relative to faces with just two opposite edges, up to the diagonal term `n`. -/
theorem necessary_surplus (ε : ℝ) (hε : 0 < ε) (hn : 1 ≤ n)
    (H : SimpleGraph (Vertex n)) (hle : H ≤ hypercube n)
    (he : (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ))
    (hsq : ¬cycleGraph 4 ⊑ H) :
    ((2 * ε * n)^2 - n) * 2^n ≤ emptySurplus H := by
  have hg := dirs_good H hsq
  have hcard : Fintype.card (Vertex n) = 2^n := by simp [Vertex]
  have hcount := hg.signed_count step_comm
  have hh (i j : Fin n) (x : Vertex n) :
      excess step (dirs H) x i j = (if i = j then (1:ℝ) else 0) +
        (if i = j then 0 else emptySq step (dirs H) x i j - opposite step (dirs H) x i j) := by
    by_cases hh : i = j <;> simp [excess, hh]
  have hdiag (i : Fin n) : (∑ j : Fin n, ∑ _ : Vertex n, if i = j then (1:ℝ) else 0) = 2^n := by
    rw [sum_comm]
    simp [hcard]
  simp only [hh, sum_add_distrib, hdiag] at hcount
  simp only [sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcount
  let s (x : Vertex n) := 2 * (#(dirs H x) : ℝ) - (n : ℝ)
  have hcount' : ∑ x, (s x)^2 = n * (2:ℝ)^n + emptySurplus H := hcount
  have hab : ((2 * ε * n) * 2^n) ≤ ∑ x, s x := by
    dsimp only [s]
    rw [sum_sub_distrib, ← mul_sum, dirs_count H hle, sum_const, card_univ,
      nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have hp : (2:ℝ)^n = 2^(n-1) * 2 := by
      calc
        _ = (2:ℝ)^(n-1+1) := congrArg (fun m : ℕ ↦ (2:ℝ)^m) (by omega)
        _ = _ := pow_succ _ _
    rw [hp]
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := s)
  rw [hcount', card_univ, hcard, Nat.cast_pow, Nat.cast_ofNat] at hcs
  have htot := (pow_le_pow_left₀ (by positivity) hab 2).trans hcs
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  linarith


/-- The same threshold as in Erdős 86 suffices if the surplus of empty
squares over opposite pairs is at most `2 ε²` of all ordered rooted pairs. -/
theorem few_empty_case (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      emptySurplus H ≤ 2 * ε^2 * n^2 * 2^n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (2 * ε^2))
  refine Filter.eventually_atTop.mpr ⟨N + 1, ?_⟩
  intro n hn H hle he₁ he₂
  by_contra hsq
  have h1 : 1 / (2 * ε^2) < n := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega))
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < 2 * ε^2)).mp h1) hn0
  have h3 := (necessary_surplus ε hε (by omega) H hle he₂ hsq).trans he₁
  linarith [le_of_mul_le_mul_right h3 (show 0 < (2:ℝ)^n by positivity)]

/-- Every fixed excess above 1/2 forces a positive proportion of ordered
triples `(x,i,j)` with activity in `j` changing along a missing `i`-edge. -/
theorem necessary_instability (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      ¬cycleGraph 4 ⊑ H →
      δ * n * ((n:ℝ) - 1) * 2^n ≤ defect step (dirs H) univ := by
  let a := 1 / 2 + ε / 4
  let b := 1 / 2 + ε / 2
  let C := 2 / ε
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 1 / 2 ≤ (a - 1/2) * C := by
    dsimp [a, C]; apply le_of_eq; field_simp; ring
  have hba : 0 < b - a := by dsimp [b, a]; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (b-a))
  let m := k + 2
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : a * m + C ≤ b * m := by
    have hh : C / (b - a) < m := hk.trans_le (by exact_mod_cast (show k ≤ m by unfold m; omega))
    linarith [(div_lt_iff₀ hba).mp hh]
  let L : ℝ := m * ((m:ℝ) - 1) * 2^m
  have hL : 0 < L := by
    have hpos : 0 < (m:ℝ) - 1 := by linarith
    have hpos' : (0:ℝ) < m := by linarith
    unfold L; positivity
  refine ⟨ε / 2 / L, by positivity, Filter.eventually_atTop.mpr ⟨m, ?_⟩⟩
  intro n hn H hle he hsq
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he' : (1 / 2 + ε) * n * 2 ^ n ≤ 2 * (H.edgeSet.ncard : ℝ) := by
    have hp : (2:ℝ)^n = 2^(n-1) * 2 := by
      calc
        _ = (2:ℝ)^(n-1+1) := congrArg (fun m : ℕ ↦ (2:ℝ)^m) (by omega)
        _ = _ := pow_succ _ _
    rw [hp]; linarith
  have hg := dirs_good H hsq
  have hbound := hg.restriction_estimate step_comm (by simp) ha hC hc m hm (by simpa using hn) hb
  have hcard : (Fintype.card (Vertex n) : ℝ) = 2^n := by simp [Vertex]
  rw [dirs_count H hle, card_univ, Fintype.card_fin, hcard] at hbound
  have hineq := (mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hn')).trans hbound
  apply le_of_mul_le_mul_left _ hL
  rw [show L * (ε / 2 / L * n * ((n:ℝ) - 1) * 2^n) = ε / 2 * n * ((n:ℝ) - 1) * 2^n by
    field_simp]
  dsimp only [L, b] at hineq ⊢
  linarith

end Cube

end
end CubeBound
