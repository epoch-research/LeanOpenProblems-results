import Submission.Weighted

/-! Transfer between fractional selections and induced subgraphs. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Selecting the mass on `s`. -/
def pick (w : V → ℝ) (s : Set V) (i : V) : ℝ := if i ∈ s then w i else 0

omit [Fintype V] in
lemma pick_pos {w : V → ℝ} (hw : 0 ≤ w) (s : Set V) : 0 ≤ pick w s := by
  intro i; unfold pick; split
  · exact hw i
  · exact le_rfl

omit [Fintype V] in
lemma pick_le {w : V → ℝ} (hw : 0 ≤ w) (s : Set V) : pick w s ≤ w := by
  intro i; unfold pick; split
  · exact le_rfl
  · exact hw i

lemma sum_pick (x f : V → ℝ) (s : Set V) [Fintype s] :
    ∑ i, pick x s i * f i = ∑ i : s, x i * f i := by
  rw [← sum_subtype s.toFinset (fun _ => Set.mem_toFinset) (fun i => x i * f i)]
  have h : s.toFinset = univ.filter (· ∈ s) := by ext; simp
  rw [h, sum_filter]; simp [pick, ite_mul]

lemma mass_pick_const (c : ℝ) (s : Set V) :
    mass (pick (fun _ => c) s) = (s.ncard : ℝ) * c := by
  simpa [mass, Set.ncard_eq_toFinset_card', Set.toFinset_card] using
    sum_pick (fun _ => c) (fun _ => 1) s

lemma E_pick_const (G : SimpleGraph V) (c : ℝ) (s : Set V) :
    E G (pick (fun _ => c) s) (pick (fun _ => c) s) =
      (2 : ℝ) * (G.induce s).edgeSet.ncard * c ^ 2 := by
  have h (i : V) : nb G (pick (fun _ => c) s) i =
      ∑ j : s, c * (if G.Adj i j then 1 else 0) := by
    rw [← sum_pick (fun _ => c) (fun j => if G.Adj i j then 1 else 0) s]
    simp [nb, mul_ite]
  unfold E
  rw [sum_pick]
  simp_rw [h]
  have hcard : (2 : ℝ) * (G.induce s).edgeSet.ncard =
      ∑ i : s, ∑ j : s, if G.Adj i j then (1 : ℝ) else 0 := by
    have hc := (G.induce s).two_mul_card_edgeFinset
    rw [card_filter, Fintype.sum_prod_type] at hc
    rw [Set.ncard_eq_toFinset_card']
    change (2 : ℝ) * ((G.induce s).edgeFinset.card : ℝ) = _
    exact_mod_cast hc
  rw [hcard]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- The entries which have been assigned only part of their available mass. -/
def splitSet (w x : V → ℝ) := univ.filter fun i => 0 < x i ∧ x i < w i

lemma round_step {w x : V → ℝ} (hx : 0 ≤ x) (hw : x ≤ w) {i j : V}
    (hi : i ∈ splitSet w x) (hj : j ∈ splitSet w x) (hne : i ≠ j)
    (hd : nb G x i ≤ nb G x j) :
    ∃ y, 0 ≤ y ∧ y ≤ w ∧ mass y = mass x ∧ E G y y ≤ E G x x ∧
      (splitSet w y).card < (splitSet w x).card := by
  obtain ⟨hi₀, hi₁⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₀, hj₁⟩ := (mem_filter.mp hj).2
  let a := min (w i - x i) (x j)
  have ha : 0 ≤ a := le_min (sub_nonneg.mpr hi₁.le) hj₀.le
  have hi' : a ≤ w i - x i := min_le_left _ _
  have hj' : a ≤ x j := min_le_right _ _
  let y := x + atom i a - atom j a
  have yi : y i = x i + a := by simp [y, atom, hne.symm]
  have yj : y j = x j - a := by simp [y, atom, hne]
  have yk (k : V) (u : i ≠ k) (v : j ≠ k) : y k = x k := by simp [y, atom, u, v]
  refine ⟨y, ?_, ?_, by simp [y], ?_, ?_⟩
  · intro k; change 0 ≤ y k
    by_cases u : i = k
    · rw [← u, yi]; exact add_nonneg hi₀.le ha
    by_cases v : j = k
    · rw [← v, yj]; exact sub_nonneg.mpr hj'
    rw [yk k u v]; exact hx k
  · intro k
    by_cases u : i = k
    · rw [← u, yi]; linarith
    by_cases v : j = k
    · rw [← v, yj]; linarith
    rw [yk k u v]; exact hw k
  · have ht := E_pos G (atom_pos i ha) (atom_pos j ha)
    have hc := E_comm G (atom i a) (atom j a)
    simp only [E_atom_left] at ht hc
    simp only [y, E_sub_left, E_sub_right, E_add_left, E_add_right]
    simp only [E_atom_left,
      E_atom_right, nb_atom_self]
    linarith [mul_le_mul_of_nonneg_left hd ha]
  · apply card_lt_card
    constructor
    · intro k hk
      by_cases u : i = k
      · exact u ▸ hi
      by_cases v : j = k
      · exact v ▸ hj
      simpa only [splitSet, mem_filter, yk k u v] using hk
    · intro he
      have u := (mem_filter.mp (he hi)).2.2
      have v := (mem_filter.mp (he hj)).2.1
      rw [yi] at u; rw [yj] at v
      rcases min_choice (w i - x i) (x j) with h|h <;> change a = _ at h <;> linarith

/-- Greedily transfer mass to the point of smaller marginal cost. -/
theorem round_half (G : SimpleGraph V) {w x : V → ℝ} (hx : 0 ≤ x) (hw : x ≤ w) :
    ∃ y, 0 ≤ y ∧ y ≤ w ∧ mass y = mass x ∧ E G y y ≤ E G x x ∧
      (splitSet w y).card ≤ 1 := by
  induction n : (splitSet w x).card using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hs : (splitSet w x).card ≤ 1
    · exact ⟨x, hx, hw, rfl, le_rfl, hs⟩
    obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp (not_le.mp hs)
    obtain ⟨y, hy, hw', hm, he, hl⟩ := (le_total (nb G x i) (nb G x j)).elim
      (round_step hx hw hi hj hne) (round_step hx hw hj hi hne.symm)
    rw [n] at hl
    obtain ⟨z, hz, hzw, hzm, hze, hzc⟩ := ih _ hl hy hw' rfl
    exact ⟨z, hz, hzw, hzm.trans hm, hze.trans he, hzc⟩

lemma floor_size {x : V → ℝ} {c : ℝ} (hc : 0 < c) (_hx : 0 ≤ x)
    (hw : x ≤ fun _ => c) (hs : (splitSet (fun _ => c) x).card ≤ 1)
    (hm : (Fintype.card V : ℝ) * c ≤ 2 * mass x) :
    2 * {i | x i = c}.ncard + 1 ≥ Fintype.card V := by
  let S := {i | x i = c}
  let y := pick (fun _ => c) S
  have he : mass x < mass y + c := by
    by_cases h : (splitSet (fun _ => c) x).Nonempty
    · obtain ⟨i, hi⟩ := h
      have hu := (mem_filter.mp hi).2
      have hy : x ≤ y + atom i (x i) := by
        intro j; simp only [y, pick, Pi.add_apply, atom, S, Set.mem_ofPred_eq]
        by_cases h' : i = j
        · subst j; rw [if_pos (rfl : i = i)]; split <;> linarith
        rw [if_neg h', add_zero]
        by_cases hj : x j = c
        · simp [hj]
        rw [if_neg hj]
        by_contra! hk
        exact h' (card_le_one.mp hs _ hi _ (mem_filter.mpr
          ⟨mem_univ _, hk, lt_of_le_of_ne (hw j) hj⟩))
      have h₁ := mass_le hy
      rw [mass_add, mass_atom] at h₁
      exact lt_of_le_of_lt h₁ (add_lt_add_right hu.2 _)
    · have hy : x ≤ y := by
        intro i; simp only [y, pick, S, Set.mem_ofPred_eq]
        split
        · exact hw i
        · rename_i hh
          by_contra! h'
          exact h ⟨i, mem_filter.mpr ⟨mem_univ _, h', lt_of_le_of_ne (hw i) hh⟩⟩
      linarith [mass_le hy]
  rw [show mass y = (S.ncard : ℝ) * c from mass_pick_const c S] at he
  have h : (Fintype.card V : ℝ) < 2 * (S.ncard : ℝ) + 2 := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith
  have h' : Fintype.card V < 2 * S.ncard + 2 := by exact_mod_cast h
  exact Nat.le_of_lt_succ h'

def uniform (V : Type*) [Fintype V] : V → ℝ := fun _ => 10 / Fintype.card V

/-- Every counterexample would yield a bad weighting, including in odd order. -/
theorem bad_of_counterexample (cf : G.CliqueFree 3)
    (hd : ∀ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce s).edgeSet.ncard > Fintype.card V ^ 2) : Bad G (uniform V) := by
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have h0 : Fintype.card V = 0 := Nat.eq_zero_of_le_zero h
    have h₁ := hd ∅ (by omega)
    have h₂ : (G.induce ∅).edgeSet = ∅ := by ext e; exact iff_of_false (isEmptyElim e) id
    simp [h0, h₂] at h₁
  have hv : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  let c : ℝ := 10 / Fintype.card V
  have hc : 0 < c := by unfold c; positivity
  have ht : (Fintype.card V : ℝ) * c = 10 := mul_div_cancel₀ _ hv.ne'
  have hw : 0 ≤ uniform V := fun _ => hc.le
  refine ⟨cf, hw, ?_, ?_⟩
  · simpa [uniform, mass, c] using ht
  intro x hx hx' hm
  obtain ⟨y, hy, hy', hym, hye, hys⟩ := round_half G hx hx'
  let S := {i | y i = c}
  have hs := floor_size hc hy hy' hys (by linarith)
  have h₁ : (Fintype.card V : ℝ)^2 < 50 * ((G.induce S).edgeSet.ncard : ℝ) := by
    exact_mod_cast hd S hs
  have h₂ : pick (uniform V) S ≤ y := by
    intro i; unfold pick; split
    · rename_i hi; exact le_of_eq (Eq.symm (show y i = c from hi))
    · exact hy i
  refine lt_of_lt_of_le ?_ ((E_le G (pick_pos hw S) (pick_pos hw S) h₂ h₂).trans hye)
  change 4 < E G (pick (fun _ => c) S) (pick (fun _ => c) S)
  rw [E_pick_const]
  have h₃ := mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hc)
  nlinarith only [h₃, congrArg (fun a : ℝ => a ^ 2) ht]

end Erdos128
