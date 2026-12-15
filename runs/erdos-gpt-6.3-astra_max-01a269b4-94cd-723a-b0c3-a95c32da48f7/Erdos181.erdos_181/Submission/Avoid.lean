import Submission.Exchange

/-!
# Local avoidance

A weighted local lemma, together with a criterion for sampling many distinct
values. In the latter criterion the cost of collisions is estimated separately
for pairs using shared randomness and pairs that are independent.
-/

namespace Erdos181.Law
open Finset
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I]

/-- No event in `s` occurs. -/
def Avoid (e : I → Ω → Prop) (s : Finset I) (x : Ω) := ∀ i ∈ s, ¬ e i x

omit [Fintype I] [Fintype Ω] in
lemma avoid_mono {e : I → Ω → Prop} {s t : Finset I} (h : s ⊆ t) {x : Ω}
    (hx : Avoid e t x) : Avoid e s x := fun i hi ↦ hx i (h hi)

omit [Fintype I] in
/-- A convenient local lemma: each event has an assigned upper bound on its
probability and the sum of these bounds in each closed dependency neighbourhood
is at most a quarter. -/
theorem local_rates (μ : Law Ω) (e : I → Ω → Prop) (cost : I → ℝ) (d : I → Finset I)
    (he : ∀ i, μ.P (e i) ≤ cost i) (hd : ∀ i, i ∈ d i)
    (hs : ∀ i, ∑ j ∈ d i, cost j ≤ 1 / 4)
    (hind : ∀ i t, (∀ j ∈ t, j ∉ d i) →
      μ.P (fun x ↦ e i x ∧ Avoid e t x) ≤ μ.P (e i) * μ.P (Avoid e t)) :
    (∀ s : Finset I, 0 < μ.P (Avoid e s)) ∧
      ∀ (s : Finset I) (i : I), i ∉ s →
        μ.P (fun x ↦ e i x ∧ Avoid e s x) ≤ 2 * cost i * μ.P (Avoid e s) := by
  classical
  have hw (i) : 0 ≤ cost i := (P_nonneg μ _).trans (he i)
  have hc (i) : cost i ≤ 1 / 4 :=
    (single_le_sum (fun j _ ↦ hw j) (hd i)).trans (hs i)
  have hu (s : Finset I) (i : I) (hi : i ∉ s) :
      μ.P (fun x ↦ e i x ∧ Avoid e s x) ≤ 2 * cost i * μ.P (Avoid e s) := by
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      let t := s \ d i
      have ht : t ⊆ s := sdiff_subset
      have h₁ : μ.P (fun x ↦ e i x ∧ Avoid e s x) ≤ cost i * μ.P (Avoid e t) := by
        refine (P_mono (fun x hx ↦ And.intro hx.1 (avoid_mono ht hx.2))).trans ?_
        exact (hind i t (fun _ hj ↦ (mem_sdiff.mp hj).2)).trans
          (mul_le_mul_of_nonneg_right (he i) (μ.P_nonneg _))
      have h₂ : μ.P (Avoid e t) ≤ 2 * μ.P (Avoid e s) := by
        rcases eq_or_ssubset_of_subset ht with hts | hts
        · rw [hts]
          linarith [μ.P_nonneg (Avoid e s)]
        have hb : μ.P (Avoid e t) ≤ μ.P (Avoid e s) +
            ∑ j ∈ d i, μ.P (fun x ↦ e j x ∧ Avoid e t x) := by
          let q (x : Ω) := ∃ j ∈ d i, e j x ∧ Avoid e t x
          refine (P_mono (q := fun x ↦ Avoid e s x ∨ q x) ?_).trans <|
            (P_or _ _ _).trans <| add_le_add le_rfl (P_exists μ (d i) (fun j x ↦ e j x ∧ Avoid e t x))
          intro x hx
          by_cases hy : Avoid e s x
          · exact Or.inl hy
          · unfold Avoid at hy
            push Not at hy
            obtain ⟨j, hj, hj'⟩ := hy
            exact Or.inr ⟨j, by_contra fun hn ↦ hx j (mem_sdiff.mpr ⟨hj, hn⟩) hj', hj', hx⟩
        have hb' : (∑ j ∈ d i, μ.P (fun x ↦ e j x ∧ Avoid e t x)) ≤
            2 * (1 / 4) * μ.P (Avoid e t) := by
          calc
            _ ≤ ∑ j ∈ d i, 2 * cost j * μ.P (Avoid e t) :=
              sum_le_sum fun j hj ↦ ih t hts j (fun h ↦ (mem_sdiff.mp h).2 hj)
            _ = 2 * (∑ j ∈ d i, cost j) * μ.P (Avoid e t) := by
              rw [Finset.mul_sum, Finset.sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hs i) (by norm_num)) (μ.P_nonneg _)
        linarith
      exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (hw i)).trans_eq (by ring))
  have hp (s : Finset I) : 0 < μ.P (Avoid e s) := by
    induction s using Finset.induction_on with
    | empty => rw [show Avoid e ∅ = fun _ ↦ True by funext; simp [Avoid], P_true]; norm_num
    | @insert i s hi ih =>
      have heq : μ.P (Avoid e (insert i s)) =
          μ.P (Avoid e s) - μ.P (fun x ↦ e i x ∧ Avoid e s x) := by
        rw [show (fun x ↦ e i x ∧ Avoid e s x) = fun x ↦ Avoid e s x ∧ e i x by
          funext x; exact propext and_comm, ← P_diff]
        apply P_congr
        simp [Avoid, and_comm]
      rw [heq]
      linarith [hu s i hi, mul_le_mul_of_nonneg_right (hc i) ih.le]
  exact ⟨hp,hu⟩

theorem local_lemma (μ : Law Ω) (e : I → Ω → Prop) (cost : I → ℝ) (d : I → Finset I)
    (he : ∀ i, μ.P (e i) ≤ cost i) (hd : ∀ i, i ∈ d i)
    (hs : ∀ i, ∑ j ∈ d i, cost j ≤ 1 / 4)
    (hind : ∀ i t, (∀ j ∈ t, j ∉ d i) →
      μ.P (fun x ↦ e i x ∧ Avoid e t x) ≤ μ.P (e i) * μ.P (Avoid e t)) :
    ∃ x, 0 < μ.mass x ∧ ∀ i, ¬ e i x := by
  have hp := (local_rates μ e cost d he hd hs hind).1
  obtain ⟨x,hx,ha⟩ := exists_of_pos (hp univ)
  exact ⟨x,hx,fun i ↦ ha i (mem_univ _)⟩

private lemma sum_pairs {f : I → I → ℝ} [DecidableEq I] (s : Finset I)
    (t : Finset (I × I)) (ht : ∀ ij ∈ t, ij.1 ∈ s ∨ ij.2 ∈ s)
    (hn : ∀ i j, 0 ≤ f i j) (hsy : ∀ i j, f i j = f j i)
    {b : ℝ} (hb : ∀ i, ∑ j, f i j ≤ b) :
    ∑ ij ∈ t, f ij.1 ij.2 ≤ 2 * s.card * b := by
  have hsub : t ⊆ (s ×ˢ univ) ∪ (univ ×ˢ s) := by
    intro ij hij
    simp only [mem_union, mem_product, mem_univ, true_and, and_true]
    exact ht ij hij
  have h₁ : ∑ i ∈ s, ∑ j, f i j ≤ s.card * b := by
    refine (sum_le_sum fun i _ ↦ hb i).trans_eq ?_
    simp
  calc
    _ ≤ ∑ ij ∈ (s ×ˢ univ) ∪ (univ ×ˢ s), f ij.1 ij.2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hn _ _
    _ ≤ (∑ ij ∈ s ×ˢ univ, f ij.1 ij.2) + (∑ ij ∈ univ ×ˢ s, f ij.1 ij.2) :=
      by rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ hn _ _)
    _ ≤ s.card * b + s.card * b := by
      rw [sum_product, sum_product, sum_comm (s := univ)]
      exact add_le_add h₁ <| le_trans (le_of_eq (sum_congr rfl fun j _ ↦
        sum_congr rfl fun i _ ↦ hsy i j)) h₁
    _ = _ := by ring

/-- Local avoidance for pairs of sites. Diagonal events can be used for local
failure, and off-diagonal events for collisions. -/
theorem local_pairs (μ : Law Ω) (e : I → I → Ω → Prop) (d : I → Finset I)
    (hrefl : ∀ i, i ∈ d i) (hsym : ∀ i j, e i j = e j i)
    {D : ℕ} (hD : ∀ i, #(d i) ≤ D) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : 16 * D * b ≤ 1) (hrow : ∀ i, ∑ j, μ.P (e i j) ≤ b)
    (hex : ∀ i j, ∃ s : Cut μ, (∀ x y, e i j (s.take x y) ↔ e i j x) ∧
      ∀ k l, k ∉ d i → k ∉ d j → l ∉ d i → l ∉ d j → ∀ x y,
        e k l (s.take x y) ↔ e k l y) :
    ∃ x, 0 < μ.mass x ∧ ∀ i j, ¬e i j x := by
  classical
  let e' (ij : I × I) := e ij.1 ij.2
  let d' (ij : I × I) : Finset (I × I) :=
    {kl | kl.1 ∈ d ij.1 ∪ d ij.2 ∨ kl.2 ∈ d ij.1 ∪ d ij.2}
  suffices ∃ x, 0 < μ.mass x ∧ ∀ ij, ¬ e' ij x by
    obtain ⟨x,hx,h⟩ := this
    exact ⟨x,hx,fun i j ↦ h (i,j)⟩
  refine local_lemma μ e' (fun ij ↦ μ.P (e' ij)) d' (fun _ ↦ le_rfl) ?_ ?_ ?_
  · exact fun _ ↦ mem_filter.mpr ⟨mem_univ _, Or.inl (mem_union_left _ (hrefl _))⟩
  · intro ⟨i,j⟩
    have hu : (#(d i ∪ d j) : ℝ) ≤ D + (D : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add (hD i) (hD j))
    have hp := sum_pairs (f := fun k l ↦ μ.P (e k l)) (d i ∪ d j) (d' (i,j))
      (fun _ h ↦ (mem_filter.mp h).2) (fun _ _ ↦ P_nonneg _ _)
      (fun k l ↦ congrArg μ.P (hsym k l)) hrow
    exact hp.trans <| by nlinarith [mul_le_mul_of_nonneg_right hu hb]
  · intro ⟨i,j⟩ t ht
    obtain ⟨s,h₁,h₂⟩ := hex i j
    apply le_of_eq
    apply s.prob_independent h₁
    intro x y
    unfold Avoid
    refine forall_congr' (fun kl ↦ forall_congr' fun h ↦ not_congr ?_)
    have hn := ht kl h
    simp only [d', mem_filter, mem_univ, true_and, mem_union, not_or] at hn
    exact h₂ _ _ hn.1.1 hn.1.2 hn.2.1 hn.2.2 x y

/-- Split a sum into the diagonal, close pairs, and all other pairs. -/
lemma sum_near_far (f : I → ℝ) (i : I) (s : Finset I) (b c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hi : f i ≤ b)
    (hn : ∀ j ∈ s, j ≠ i → f j ≤ c) (hf : ∀ j ∉ s, j ≠ i → f j ≤ d) :
    ∑ j, f j ≤ b + #s * c + Fintype.card I * d := by
  classical
  have h : ∀ j, f j ≤ (if i = j then b else 0) + (if j ∈ s then c else 0) + d := by
    intro j
    by_cases he : j = i
    · subst j
      rw [if_pos rfl]
      split <;> linarith
    · rw [if_neg (Ne.symm he)]
      split
      · rename_i h
        linarith [hn j h he]
      · rename_i h
        linarith [hf j h he]
  exact (sum_le_sum (fun j _ ↦ h j)).trans_eq (by
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ← sum_filter]
    simp)

end
end Erdos181.Law
