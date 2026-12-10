import Submission.Proof.HamTuckerParity

/-! # Exact subdivision along a linear hyperplane

If the first vertex has strictly opposite evaluation to another vertex, cone
from a positive linear combination of the two with evaluation zero. Otherwise
cone from the first vertex. The construction commutes with the antipode, and
preserves every previously imposed weak (or strict) homogeneous halfspace.
-/
namespace HamPartition
open Chain
noncomputable section
abbrev V (d : ℕ) := Fin d → ℝ
abbrev Form (d : ℕ) := V d →ₗ[ℝ] ℝ
variable {d n : ℕ}

def Side (l : Form d) (s : Tup (V d) n) := All (fun x => 0 ≤ l x) s ∨ All (fun x => l x ≤ 0) s
def Sep (s : Tup (V d) n) := ∃ l : Form d, All (fun x => 0 < l x) s

private def oppIdx (u : Fin (n+1) → ℝ) : Fin (n+1) :=
  if h : ∃ j, u j < 0 then h.choose else 0

private theorem oppIdx_lt (u : Fin (n+1) → ℝ) (h : ∃ j, u j < 0) : u (oppIdx u) < 0 := by
  simp [oppIdx, dif_pos h, h.choose_spec]

private def opp (l : Form d) (s : Tup (V d) (n+1)) := oppIdx (fun j => l (s 0) * l (s j))

def cut (l : Form d) : Apex (V d) (V d) := fun _ s =>
  let j := opp l s
  if l (s 0) * l (s j) < 0 then |l (s j)| • s 0 + |l (s 0)| • s j else s 0

theorem cut_equiv (l : Form d) (k : ℕ) (s : Tup (V d) (k+1)) :
    cut l k (Neg.neg ∘ s) = -cut l k s := by
  have he : opp l (Neg.neg ∘ s) = opp l s := by simp [opp]
  simp only [cut, he, Function.comp_apply, map_neg, neg_mul_neg, abs_neg, smul_neg, ← neg_add]
  split <;> rfl

/-- Closure under strictly positive combinations suffices, so this works for
strict halfspaces as well as closed ones. -/
theorem cut_all (l : Form d) {P : V d → Prop}
    (hc : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x y, P x → P y → P (a • x + b • y))
    (s : Tup (V d) n) (hs : All P s) : Carr (All P) (refine (cut l) n (gen s)) := by
  refine refine_all _ (P := P) ?_ s hs
  intro k t ht
  unfold cut
  dsimp only
  split
  next h =>
    apply hc _ _ (abs_pos.mpr ?_) (abs_pos.mpr ?_) _ _ (ht _) (ht _)
    · intro e; simp [e] at h
    · intro e; simp [e] at h
  next => exact ht _

private theorem cut_zero_or_side (l : Form d) (s : Tup (V d) (n+1)) :
    l (cut l n s) = 0 ∨ Side l s := by
  let j := opp l s
  by_cases h : l (s 0) * l (s j) < 0
  · left
    simp only [cut, show opp l s = j from rfl, if_pos h, map_add, map_smul, smul_eq_mul]
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_neg hb, abs_of_pos ha]; ring
    · rw [abs_of_pos hb, abs_of_neg ha]; ring
  · have hn : ∀ i, 0 ≤ l (s 0) * l (s i) := by
      intro i
      by_contra! hx
      exact h (oppIdx_lt (fun i => l (s 0) * l (s i)) ⟨i, hx⟩)
    rcases lt_trichotomy (l (s 0)) 0 with ha | ha | ha
    · exact Or.inr (Or.inr (fun i => nonpos_of_mul_nonneg_right (hn i) ha))
    · left; simpa only [cut, show opp l s = j from rfl, if_neg h] using ha
    · exact Or.inr (Or.inl (fun i => nonneg_of_mul_nonneg_right (hn i) ha))

theorem cut_preserves_side (l g : Form d) (s : Tup (V d) n) (hs : Side g s) :
    Carr (Side g) (refine (cut l) n (gen s)) := by
  rcases hs with h | h
  · exact (cut_all l (fun a b ha hb x y hx hy => by
      simp only [map_add, map_smul, smul_eq_mul]; positivity) s h).mono (fun _ => Or.inl)
  · exact (cut_all l (fun a b ha hb x y hx hy => by
      simp only [map_add, map_smul, smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hx) (mul_nonpos_of_nonneg_of_nonpos hb.le hy)) s h).mono (fun _ => Or.inr)

theorem cut_preserves_sep (l : Form d) (s : Tup (V d) n) (hs : Sep s) :
    Carr Sep (refine (cut l) n (gen s)) := by
  obtain ⟨g,h⟩ := hs
  exact (cut_all l (P := fun x => 0 < g x) (fun _ _ ha hb _ _ hx hy => by
    simp only [map_add, map_smul, smul_eq_mul]; positivity) s h).mono (fun _ ht => ⟨g,ht⟩)

theorem cut_side (l : Form d) (s : Tup (V d) n) : Carr (Side l) (refine (cut l) n (gen s)) := by
  induction n with
  | zero => rw [refine_zero_gen]; exact carr_gen (Or.inl (fun i => i.elim0))
  | succ n ih =>
    rcases cut_zero_or_side l s with hz | hside
    · rw [refine_succ_gen]
      refine carr_map (cone _) (carr_map (refine _ _) (carr_bd_gen s) (fun t _ => ih t)) ?_
      intro t ht
      rw [extend_gen]
      apply carr_gen
      rcases ht with hp | hn
      · exact Or.inl (Fin.cases hz.ge hp)
      · exact Or.inr (Fin.cases hz.le hn)
    · exact cut_preserves_side l l s hside

/-- Perform all cuts; no generic-position conditions on the list of forms. -/
def cutFlag (F : Flag (V d) Neg.neg) : List (Form d) → Flag (V d) Neg.neg
  | [] => F
  | l :: ls => (cutFlag F ls).sub (cut l) (cut_equiv l)

theorem cutFlag_sep (F : Flag (V d) Neg.neg) (ls : List (Form d)) (h : Carr Sep (F.chain n)) :
    Carr Sep ((cutFlag F ls).chain n) := by
  induction ls with
  | nil => exact h
  | cons l ls ih => exact carr_map (refine _ _) ih (cut_preserves_sep l)

theorem cutFlag_side (F : Flag (V d) Neg.neg) (ls : List (Form d)) (g : Form d) (hg : g ∈ ls) :
    Carr (Side g) ((cutFlag F ls).chain n) := by
  induction ls with
  | nil => simp at hg
  | cons l ls ih =>
    rcases List.mem_cons.mp hg with e | hmem
    · subst g; exact carr_map (refine _ _) (c := (cutFlag F ls).chain n) (P := fun _ => True)
        (fun _ _ => trivial) (fun s _ => cut_side l s)
    · exact carr_map (refine _ _) (ih hmem) (cut_preserves_side l g)

end
end HamPartition
