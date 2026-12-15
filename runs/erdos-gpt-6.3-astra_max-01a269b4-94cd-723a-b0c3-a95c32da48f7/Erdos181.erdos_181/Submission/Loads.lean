import Submission.Matching
import Submission.Choice

/-!
# From near-product row assignments to column injections

A moment bound controls the total demand at each column label. A new factor
in the expansion of a moment is independent under the reference law unless
it meets the coordinates already used. After finding a row injection with
all demands at most one, we obtain a column injection by Hall's theorem.
-/

noncomputable section
namespace Erdos181
open Law Finset
namespace Loads
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {t d : ℕ} {ν : Law (I → X)} {q : I → Law X} {c : ℝ}

def Local (S : Finset I) (g : (I → X) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y

lemma compare (b : ν.Bounded q t c) {S : Finset I} (hs : #S ≤ t)
    {g : (I → X) → ℝ} (hg : Local S g) (h : ∀ x, 0 ≤ g x) :
    ν.E g ≤ c * (Law.pi q).E g := by
  classical
  let T := univ.image g
  have hd (μ : Law (I → X)) : μ.E g = ∑ r ∈ T, r * μ.P (fun x ↦ g x = r) := by
    unfold P
    simp_rw [← E_mul']
    rw [← E_sum μ T (fun r x ↦ r * ind (g x = r))]
    exact E_congr fun x ↦ by simp [ind, T]
  rw [hd, hd, mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨x, _, rfl⟩ := mem_image.mp hr
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (b S hs _ fun u v huv ↦ by rw [hg u v huv]) (h x)

variable [Fintype J] [DecidableEq J]

lemma step (q : I → Law X) (D : Scope J I d) (f : J → (I → X) → ℝ)
    {a L : ℝ} (ha : 0 ≤ a) (hf : ∀ j x, 0 ≤ f j x) (hu : ∀ j x, f j x ≤ a)
    (hl : ∀ j, Local (D.uses j) (f j)) (he : ∑ j, (Law.pi q).E (f j) ≤ L)
    {S : Finset I} (hs : #S ≤ t) {g : (I → X) → ℝ} (hg : Local S g) (h : ∀ x, 0 ≤ g x) :
    ∑ j, (Law.pi q).E (fun x ↦ g x * f j x) ≤
      (Law.pi q).E g * (L + (t:ℝ) * d * a) := by
  classical
  let μ := Law.pi q
  let T := S.biUnion D.users
  have hT : #T ≤ t*d := calc
    _ ≤ ∑ i ∈ S, #(D.users i) := card_biUnion_le
    _ ≤ ∑ _i ∈ S, d := sum_le_sum fun i _ ↦ D.rev i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right d hs
  have hn := E_nonneg (μ := μ) h
  calc
    _ ≤ ∑ j, μ.E g * (μ.E (f j) + if j ∈ T then a else 0) := by
      refine sum_le_sum fun j _ ↦ ?_
      split
      · refine le_trans (E_le (g := fun x ↦ g x * a)
          (fun x ↦ mul_le_mul_of_nonneg_left (hu j x) (h x))) ?_
        rw [E_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (E_nonneg (hf j))) hn
      · rename_i hj
        have h₁ (x y) : g ((Cut.coord q S).take x y) = g x :=
          hg _ _ fun i hi ↦ by simp [hi]
        have h₂ (x y) : f j ((Cut.coord q S).take x y) = f j y := by
          apply hl
          intro i hi
          have ni : i ∉ S := fun hh ↦ hj (mem_biUnion.mpr ⟨i,hh,(D.spec j i).mp hi⟩)
          simp [ni]
        rw [← (Cut.coord q S).taken (fun x ↦ g x * f j x)]
        simp only [μ, h₁, h₂, E_mul', E_mul, add_zero, le_refl]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add he
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ha)) hn

lemma moment_aux (b : ν.Bounded q t c) (hc : 0 ≤ c) (D : Scope J I d)
    (f : J → (I → X) → ℝ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hf : ∀ j x, 0 ≤ f j x) (hu : ∀ j x, f j x ≤ a)
    (hl : ∀ j, Local (D.uses j) (f j)) (he : ∑ j, (Law.pi q).E (f j) ≤ L)
    (k : ℕ) (S : Finset I) (hs : #S + k*d ≤ t)
    (g : (I → X) → ℝ) (hg : Local S g) (h : ∀ x, 0 ≤ g x) :
    ν.E (fun x ↦ g x * (∑ j, f j x)^k) ≤
      c * (Law.pi q).E g * (L + (t:ℝ) * d * a)^k := by
  induction k generalizing S g with
  | zero => simpa using compare b (by omega : #S ≤ t) hg h
  | succ k ih =>
    let W := L + (t:ℝ) * d * a
    have hw : 0 ≤ W := by unfold W; positivity
    rw [Nat.succ_mul] at hs
    calc
      _ = ∑ j, ν.E (fun x ↦ (g x * f j x) * (∑ i, f i x)^k) := by
        rw [← E_sum ν univ (fun j x ↦ (g x * f j x) * (∑ i, f i x)^k)]
        exact E_congr fun x ↦ by rw [← sum_mul, ← mul_sum, pow_succ']; ring
      _ ≤ ∑ j, c * (Law.pi q).E (fun x ↦ g x * f j x) * W^k := by
        refine sum_le_sum fun j _ ↦ ih (S ∪ D.uses j) ?_ _ ?_ (fun x ↦ mul_nonneg (h x) (hf j x))
        · have := card_union_le S (D.uses j)
          have := D.fwd j
          omega
        · intro x y hxy
          dsimp only
          rw [hg x y (fun i hi ↦ hxy i (mem_union_left _ hi)),
            hl j x y (fun i hi ↦ hxy i (mem_union_right _ hi))]
      _ ≤ _ := by
        rw [← sum_mul, ← mul_sum, pow_succ', ← mul_assoc, mul_assoc c _ (L + _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (step q D f ha hf hu hl he (by omega : #S ≤ t) hg h) hc) (pow_nonneg hw _)

variable {Y : Type} [Fintype Y]

/-- The column weights may be subprobabilities away from valid assignments. -/
lemma feasible (b : ν.Bounded q t c) (hc : 0 ≤ c) (D : Scope J I d)
    (w : J → (I → X) → Y → ℝ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hf : ∀ j x y, 0 ≤ w j x y) (hu : ∀ j x y, w j x y ≤ a)
    (hl : ∀ j y, Local (D.uses j) (fun x ↦ w j x y))
    (he : ∀ y, ∑ j, (Law.pi q).E (fun x ↦ w j x y) ≤ L)
    (k : ℕ) (ht : k*d ≤ t)
    (hn : Fintype.card Y * (c * (L + (t:ℝ) * d * a)^k) < 1) :
    ∃ x, 0 < ν.mass x ∧ ∀ y, ∑ j, w j x y ≤ 1 := by
  classical
  have hm (y : Y) : ν.E (fun x ↦ (∑ j, w j x y)^k) ≤ c * (L + (t:ℝ) * d * a)^k := by
    simpa using moment_aux b hc D (fun j x ↦ w j x y) ha hL (fun j x ↦ hf j x y)
      (fun j x ↦ hu j x y) (fun j ↦ hl j y) (he y) k ∅ (by simpa) (fun _ ↦ 1)
      (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  apply exists_of_pos
  by_contra! hz
  have hb : 1 ≤ ν.E (fun x ↦ ∑ y, (∑ j, w j x y)^k) := by
    have hi : 1 ≤ ν.E (fun x ↦ ind (∀ y, ∑ j, w j x y ≤ 1) + ∑ y, (∑ j, w j x y)^k) := by
      conv_lhs => rw [← E_const ν 1]
      apply E_le
      intro x
      have hp (y : Y) (_ : y ∈ univ) : 0 ≤ (∑ j, w j x y)^k :=
        pow_nonneg (sum_nonneg fun j _ ↦ hf j x y) _
      by_cases h : ∀ y, ∑ j, w j x y ≤ 1
      · rw [ind_of_true h]; exact le_add_of_nonneg_right (sum_nonneg hp)
      · rw [ind_of_false h, zero_add]
        push Not at h
        obtain ⟨y, hy⟩ := h
        exact (one_le_pow₀ hy.le).trans (single_le_sum hp (mem_univ y))
    rw [E_add] at hi
    unfold P at hz
    linarith
  rw [E_sum ν univ (fun y x ↦ (∑ j, w j x y)^k)] at hb
  apply hn.not_ge
  exact hb.trans ((sum_le_sum (fun y _ ↦ hm y)).trans_eq (by simp))

omit [DecidableEq J] in
lemma hall [DecidableEq Y] (w : J → Y → ℝ) (h : ∀ j y, 0 ≤ w j y)
    (ht : ∀ j, ∑ y, w j y = 1) (hl : ∀ y, ∑ j, w j y ≤ 1) :
    ∃ z : J ↪ Y, ∀ j, 0 < w j (z j) := by
  classical
  let s (j : J) : Finset Y := {y | 0 < w j y}
  have he : ∀ A : Finset J, #A ≤ #(A.biUnion s) := by
    intro A
    suffices (#A:ℝ) ≤ #(A.biUnion s) by exact_mod_cast this
    calc
      _ = ∑ j ∈ A, ∑ y ∈ A.biUnion s, w j y := by
        conv_lhs => rw [← mul_one (#A:ℝ), ← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro j hj
        rw [← ht j]
        symm
        apply sum_subset (subset_univ _)
        intro y _ hy
        exact le_antisymm (le_of_not_gt (fun h' ↦ hy (mem_biUnion.mpr
          ⟨j,hj,mem_filter.mpr ⟨mem_univ y,h'⟩⟩))) (h j y)
      _ ≤ _ := by
        rw [sum_comm]
        have hu (y) : ∑ j ∈ A, w j y ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun j _ _ ↦ h j y)).trans (hl y)
        exact (sum_le_sum (fun y _ ↦ hu y)).trans_eq (by simp)
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_exists_injective s).mp he
  exact ⟨⟨f,hf⟩,fun j ↦ (mem_filter.mp (hs j)).2⟩

end Loads

open Loads
variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq U] {K M k t R n d : ℕ} {p : Palette K} {ε a c e L τ H : ℝ} [NeZero M]

/-- A criterion using only local tests and expected, not worst-case, total
loads at each physical label. Positive column weights on valid row assignments
must give common neighbours of the entire star. -/
theorem double_of_loads (rel : X → Y → Prop)
    (config : MatchConfig p M R k t (Fintype.card X) ε c e L)
    (E : Tests U (Vertex n) X k) (q : Vertex n → Law X)
    (ha : ∀ i y, (q i).mass y ≤ a) (hr : ∀ y, ∑ i, (q i).mass y ≤ L)
    (hatom : M * (M * a) ≤ ε)
    (hb : ∀ j, (Law.pi q).P (E.bad j) ≤ ε / c^t * ε)
    (D : Scope (Vertex n) (Vertex n) d) (w : Vertex n → (Vertex n → X) → Y → ℝ)
    (hτ : 0 ≤ τ) (hH : 0 ≤ H) (hf : ∀ j x y, 0 ≤ w j x y) (hu : ∀ j x y, w j x y ≤ τ)
    (hl : ∀ j y, Local (D.uses j) (fun x ↦ w j x y))
    (he : ∀ y, ∑ j, (Law.pi q).E (fun x ↦ w j x y) ≤ H)
    (r : ℕ) (ht : r*d ≤ t)
    (hn : Fintype.card Y * (c^(t+3) * (H + (t:ℝ) * d * τ)^r) < 1)
    (hw : ∀ x, Valid E x → ∀ v, ∑ y, w v x y = 1)
    (hs : ∀ x, Valid E x → ∀ v y, 0 < w v x y → ∀ i, rel (x (star v i)) y) :
    HasDouble n rel := by
  obtain ⟨ν,hν,hbound⟩ := config.matching E q ha hr hatom hb
  obtain ⟨x,hx,hload⟩ := feasible hbound (pow_nonneg (zero_le_one.trans config.scale) _)
    D w hτ hH hf hu hl he r ht hn
  have valid := hν x hx
  obtain ⟨z,hz⟩ := hall (fun j ↦ w j x) (fun j ↦ hf j x) (hw x valid) hload
  exact ⟨⟨x,valid.1⟩,z,fun v ↦ hs x valid v (z v) (hz v)⟩

end Erdos181
