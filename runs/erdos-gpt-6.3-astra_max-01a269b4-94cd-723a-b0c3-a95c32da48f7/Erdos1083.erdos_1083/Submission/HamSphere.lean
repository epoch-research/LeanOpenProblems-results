import Submission.HamLabel

/-!
# An antipodal labeling obstruction

The coordinate subspheres of the ℓ¹ sphere are indexed by subsets of `J`.
Adding one coordinate lets us cone a subsphere to a point while remaining
on the sphere. Subdividing the time interval of this homotopy makes the
prism identity applicable to cochains defined by a local condition.
-/

open Finset

namespace Erdos1083.Ham

noncomputable section

/-- Unit ℓ¹ sphere, with the ambient metric on the function space. -/
def shell (J : Type) [Fintype J] : Set (J → ℝ) := {x | ∑ j, |x j| = 1}

variable {I J : Type} [Fintype J]

lemma compact_shell : IsCompact (shell J) := by
  have hc : Continuous (fun x : J → ℝ => ∑ j, |x j|) := by
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).abs
  refine (isCompact_closedBall (0 : J → ℝ) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (mem_univ j)).trans_eq hx

lemma shell_neg {x : J → ℝ} (hx : x ∈ shell J) : -x ∈ shell J := by
  change ∑ j, |(-x) j| = 1
  simpa only [Pi.neg_apply, abs_neg] using (show ∑ j, |x j| = 1 from hx)

lemma shell_ne_zero {x : J → ℝ} (hx : x ∈ shell J) : x ≠ 0 := by
  rintro rfl
  simp [shell] at hx

private def OnFace (S : Finset J) (x : J → ℝ) : Prop :=
  x ∈ shell J ∧ ∀ i ∉ S, x i = 0

/-- A simplex on the subsphere supported on `S`, of diameter less than `r`. -/
private def Fine (S : Finset J) (r : ℝ) (l : List (J → ℝ)) : Prop :=
  (∀ x ∈ l, OnFace S x) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < r

private lemma Fine.neg {S : Finset J} {r : ℝ} {l : List (J → ℝ)} (hl : Fine S r l) :
    Fine S r (l.map Neg.neg) := by
  constructor
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    refine ⟨shell_neg (hl.1 a ha).1, fun j hj => ?_⟩
    simp [Pi.neg_apply, (hl.1 a ha).2 j hj]
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    rw [dist_neg_neg]
    exact hl.2 a ha b hb

private lemma Fine.mono {S T : Finset J} {r r' : ℝ} {l : List (J → ℝ)}
    (hl : Fine S r l) (hst : S ⊆ T) (hr : r ≤ r') : Fine T r' l := by
  constructor
  · exact fun x hx => ⟨(hl.1 x hx).1, fun i hi => (hl.1 x hx).2 i (mt (@hst i) hi)⟩
  · exact fun x hx y hy => (hl.2 x hx y hy).trans_le hr

section Cone

variable [DecidableEq J]

private def pole (j : J) : J → ℝ := Pi.single j 1

private lemma pole_mem (j : J) : pole j ∈ shell J := by
  simp [pole, shell, Pi.single_apply, apply_ite abs]

private lemma pole_fine (j : J) {S : Finset J} (hj : j ∈ S) {r : ℝ} (hr : 0 < r) :
    Fine S r [pole j] := by
  have h : OnFace S (pole j) := by
    refine ⟨pole_mem j, fun i hi => ?_⟩
    have hne : i ≠ j := by rintro rfl; contradiction
    simp [pole, hne]
  simp [Fine, h, hr]

private def move (j : J) (t : ℝ) (x : J → ℝ) : J → ℝ :=
  t • x + (1 - t) • pole j

private lemma move_onFace {j : J} {S : Finset J} (hj : j ∉ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : J → ℝ} (hx : OnFace S x) :
    OnFace (insert j S) (move j t x) := by
  constructor
  · have h : ∀ i, |move j t x i| = t * |x i| + (1 - t) * |pole j i| := by
      intro i
      by_cases he : i = j
      · subst i
        simp [move, hx.2 j hj, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      · simp [move, pole, he, abs_mul, abs_of_nonneg ht.1]
    change ∑ i, |move j t x i| = 1
    have e₁ : ∑ i, |x i| = 1 := hx.1
    have e₂ : ∑ i, |pole j i| = 1 := pole_mem j
    simp only [h, sum_add_distrib, ← mul_sum, e₁, e₂, mul_one, add_sub_cancel]
  · intro i hi
    have he : i ≠ j := fun he => hi (mem_insert.mpr (Or.inl he))
    have hn : i ∉ S := fun h => hi (mem_insert.mpr (Or.inr h))
    simp [move, hx.2 i hn, pole, he]

/-- Both the time step and the mesh on the equator can be taken small enough
that the images of close vertices at neighboring times are close. -/
private lemma move_uniform (j : J) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ shell J, ∀ y ∈ shell J, dist t u < δ → dist x y < δ →
        dist (move j t x) (move j u y) < r := by
  have hc : Continuous (fun p : ℝ × (J → ℝ) => move j p.1 p.2) := by
    unfold move
    fun_prop
  have hu := (isCompact_Icc.prod compact_shell).uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) 1 ×ˢ shell J) hc.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  refine ⟨δ, hδ, fun t ht u hu x hx y hy htu hxy => ?_⟩
  apply hd (t, x) ⟨ht, hx⟩ (u, y) ⟨hu, hy⟩
  exact Prod.dist_eq.trans_lt (max_lt htu hxy)

private lemma small_steps {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t N = 1 ∧ (∀ k ≤ N, t k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k < N, dist (t k) (t (k + 1)) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let t := fun k : ℕ => (k : ℝ) / ((n : ℝ) + 1)
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨n + 1, t, by simp [t], by simp [t, div_self hp.ne'], ?_, ?_⟩
  · intro k hk
    exact ⟨div_nonneg (Nat.cast_nonneg k) hp.le, (div_le_one hp).mpr (by exact_mod_cast hk)⟩
  · intro k _
    rw [dist_comm, Real.dist_eq]
    have he : t (k + 1) - t k = 1 / ((n : ℝ) + 1) := by
      simp only [t, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]
    rw [he, abs_of_pos (by positivity)]
    exact hn

/-- A cocycle on small simplices becomes symmetric modulo a coboundary
on the equator. The homotopy need not respect the antipodal action: its
constant endpoint already gives a symmetric cochain. -/
private theorem contract {j : J} {S : Finset J} (hj : j ∉ S) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ q : Co (J → ℝ),
      (∀ l, Fine (insert j S) r l → d q l = 0) → SymEx Neg.neg (Fine S δ) q := by
  obtain ⟨δ, hδ, hd⟩ := move_uniform j hr
  obtain ⟨N, t, ht₀, htN, ht, hs⟩ := small_steps hδ
  let u := fun m : ℕ => move j (t m)
  refine ⟨δ, hδ, fun q hq => ?_⟩
  have hp : ∀ m < N, ∀ l, Fine S δ l → prism (u m) (u (m + 1)) (d q) l = 0 := by
    intro m hm l hl
    apply prism_zero
    intro k hk
    have hk' : ∀ y ∈ k, ∃ x ∈ l, ∃ i : ℕ, (i = m ∨ i = m + 1) ∧ y = u i x := by
      intro y hy
      obtain ⟨x, hx, e | e⟩ := hk y hy
      · exact ⟨x, hx, m, Or.inl rfl, e⟩
      · exact ⟨x, hx, m + 1, Or.inr rfl, e⟩
    have htime : ∀ i, i = m ∨ i = m + 1 → t i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi
      exact ht _ (by omega)
    apply hq
    constructor
    · intro y hy
      obtain ⟨x, hx, i, hi, rfl⟩ := hk' y hy
      exact move_onFace hj (htime i hi) (hl.1 x hx)
    · intro y hy z hz
      obtain ⟨a, ha, i, hi, rfl⟩ := hk' y hy
      obtain ⟨b, hb, i', hi', rfl⟩ := hk' z hz
      apply hd _ (htime _ hi) _ (htime _ hi') _ (hl.1 _ ha).1 _ (hl.1 _ hb).1 _ (hl.2 _ ha _ hb)
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · simpa only [dist_self] using hδ
      · exact hs _ hm
      · rw [dist_comm]; exact hs _ hm
      · simpa only [dist_self] using hδ
  obtain ⟨g, hg⟩ := prism_steps u N q (Fine S δ) hp
  have eu₀ : u 0 = fun _ => pole j := by funext x; simp [u, ht₀, move]
  have euN : u N = id := by funext x; simp [u, htN, move]
  have e : ∀ l, Fine S δ l → q l + d g l = q (List.replicate l.length (pole j)) := by
    intro l hl
    rw [hg _ hl, eu₀, euN, List.map_const', List.map_id, add_comm _ (q l),
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine ⟨g, fun l hl => ?_⟩
  rw [e _ hl, e _ hl.neg, List.length_map]

end Cone

/-- If the cochains start with one on the empty list and each successive
cochain splits the coboundary into two antipodal parts, the cochain at the
number of coordinates cannot be symmetric modulo a coboundary. -/
private theorem obstruction (F : ℕ → Co (J → ℝ)) (hbase : F 0 [] = 1) (r : ℝ)
    (hsplit : ∀ n l, Fine univ r l → F (n + 1) l + F (n + 1) (l.map Neg.neg) = d (F n) l)
    (S : Finset J) (hne : S.Nonempty) (ρ : ℝ) (hρ : 0 < ρ) (hle : ρ ≤ r) :
    ¬ SymEx Neg.neg (Fine S ρ) (F S.card) := by
  classical
  induction S using Finset.induction_on generalizing ρ with
  | empty => simp at hne
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj]
    intro hs
    by_cases hm : S.Nonempty
    · obtain ⟨δ, hδ, hc⟩ := contract hj hρ
      have hstep := descent Neg.neg neg_involutive _ _ hc (F S.card) (F (S.card + 1))
        (fun l hl => hsplit _ l (hl.mono (subset_univ _) hle)) hs
      obtain ⟨g, hg⟩ := hstep
      apply ih hm (min δ r) (lt_min hδ (hρ.trans_le hle)) (min_le_right _ _)
      exact ⟨g, fun l hl => hg _ (hl.mono (Subset.refl _) (min_le_left _ _))⟩
    · have he := not_nonempty_iff_eq_empty.mp hm
      subst S
      rw [card_empty] at hs
      obtain ⟨g, hg⟩ := hs
      have hl := pole_fine j (mem_insert_self j ∅) hρ
      have e := hg _ hl
      have eq := hsplit 0 _ (hl.mono (subset_univ _) hle)
      simp only [List.map_cons, List.map_nil, d, add_zero] at e eq
      rw [add_right_cancel e, CharTwo.add_self_eq_zero, hbase] at eq
      exact zero_ne_one eq

/-- An odd labeling by signed colors on the sphere cannot avoid complementary
labels at small distances when there are fewer colors than coordinates. -/
theorem no_label [Fintype I] (hc : Fintype.card I < Fintype.card J)
    (lab : (J → ℝ) → I × Bool) {r : ℝ} (hr : 0 < r)
    (anti : ∀ x ∈ shell J, lab (-x) = opp (lab x))
    (agree : ∀ x ∈ shell J, ∀ y ∈ shell J, dist x y < r →
      (lab x).1 = (lab y).1 → lab x = lab y) : False := by
  let F : ℕ → Co (J → ℝ) := fun n => pull lab (fan I n)
  have coherent : ∀ l, Fine univ r l → Coherent (l.map lab) := by
    intro l hl a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact agree _ (hl.1 _ hx).1 _ (hl.1 _ hy).1 (hl.2 _ hx _ hy)
  have flip : ∀ l, Fine univ r l → (l.map Neg.neg).map lab = (l.map lab).map opp := by
    intro l hl
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => anti _ (hl.1 _ hx).1
  have split : ∀ n l, Fine univ r l →
      F (n + 1) l + F (n + 1) (l.map Neg.neg) = d (F n) l := by
    intro n l hl
    unfold F
    rw [d_pull]
    unfold pull
    rw [flip l hl, fan_split _ _ (coherent _ hl)]
  have hJ : (univ : Finset J).Nonempty := by
    rw [← card_pos, card_univ]
    exact lt_of_le_of_lt (Nat.zero_le _) hc
  apply obstruction F rfl r split univ hJ r hr le_rfl
  have hz : ∀ l, Fine univ r l → F (univ : Finset J).card l = 0 := by
    intro l hl
    rw [card_univ]
    exact fan_vanish hc _ (coherent _ hl)
  refine ⟨0, fun l hl => ?_⟩
  rw [hz _ hl, hz _ hl.neg, d_zero, d_zero]

end

end Erdos1083.Ham
