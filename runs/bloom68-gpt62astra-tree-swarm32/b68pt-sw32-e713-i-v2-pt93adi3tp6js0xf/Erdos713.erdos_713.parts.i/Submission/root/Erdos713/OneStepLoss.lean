import Submission.Erdos713.PPath

/-! # Mass lost to the forbidden uses of a single gate -/

namespace E713.PPath

open Finset
open scoped Classical

variable {Ω X V W : Type*}

noncomputable def oneLoss [Fintype Ω] (wt : Ω → ℝ) (p : Ω → Prop) : ℝ :=
  ∑ x, if p x then wt x else 0

lemma oneLoss_le_on_support [Fintype Ω] {wt : Ω → ℝ} (hn : ∀ ω, 0 ≤ wt ω) {p q : Ω → Prop}
    (h : ∀ x, 0 < wt x → p x → q x) : oneLoss wt p ≤ oneLoss wt q := by
  apply sum_le_sum; intro x _
  by_cases hx : wt x = 0
  · simp [hx]
  have hpos : 0 < wt x := lt_of_le_of_ne (hn x) (Ne.symm hx)
  by_cases hp : p x <;> by_cases hq : q x <;> simp_all

private lemma loss_or [Fintype Ω] {wt : Ω → ℝ} (hn : ∀ ω, 0 ≤ wt ω) (p q : Ω → Prop) :
    oneLoss wt (fun x => p x ∨ q x) ≤ oneLoss wt p + oneLoss wt q := by
  unfold oneLoss; rw [← sum_add_distrib]
  apply sum_le_sum; intro x _
  by_cases hp : p x <;> by_cases hq : q x <;> simp_all

private lemma loss_ex [Fintype Ω] {wt : Ω → ℝ} (hn : ∀ ω, 0 ≤ wt ω)
    (s : Finset X) (r : X → Ω → Prop) :
    oneLoss wt (fun x => ∃ a ∈ s, r a x) ≤ ∑ a ∈ s, oneLoss wt (r a) := by
  unfold oneLoss; rw [sum_comm (s := s)]
  apply sum_le_sum; intro x _
  split
  · rename_i he; obtain ⟨a,ha,hr⟩ := he
    apply le_trans _ (single_le_sum (s := s) (f := fun b => if r b x then wt x else 0)
      (fun b _ => by split <;> simp [hn]) ha)
    simp [hr]
  · apply sum_nonneg; intro a _; split <;> simp [hn]

lemma oneLoss_ex_le [Fintype Ω] {wt : Ω → ℝ} (hn : ∀ ω, 0 ≤ wt ω) (s : Finset X)
    (r : X → Ω → Prop) {δ : ℝ} (h : ∀ a ∈ s, oneLoss wt (r a) ≤ δ) :
    oneLoss wt (fun x => ∃ a ∈ s, r a x) ≤ s.card * δ :=
  (loss_ex hn s r).trans (by simpa using (sum_le_sum h : _ ≤ ∑ _ ∈ s, δ))

/-- The three possible conflicts with an earlier portion of a path. -/
def rowBad [DecidableEq W] (marks : V → V → Finset W) (near : W → Finset V)
    (F : Finset V) (M : Finset W) (g : V × (V × V × V)) : Prop :=
  (∃ c, node g c ∈ F) ∨ ¬ Disjoint M (mr marks g) ∨ ∃ w ∈ M, g.1 ∈ near w

variable [Fintype V] [DecidableEq W] (marks : V → V → Finset W) (near : W → Finset V)
    (wt : V × (V × V × V) → ℝ) (hn : ∀ g, 0 ≤ wt g)

include hn in
theorem row_bad_le (F : Finset V) (M : Finset W) (cur : V) (hl : ∀ w ∈ M, cur ∉ near w)
    {emit touch nout : ℝ} (hcore : ∀ c z, oneLoss wt (fun g => node g c = z) ≤ emit)
    (htouch : ∀ w ∈ M, cur ∉ near w → oneLoss wt (fun g => w ∈ mr marks g) ≤ touch)
    (hout : ∀ w ∈ M, oneLoss wt (fun g => g.1 ∈ near w) ≤ nout) :
    oneLoss wt (rowBad marks near F M) ≤
      (4 * F.card * emit + M.card * touch + M.card * nout : ℝ) := by
  have hc (c : Pattern.Cell) : oneLoss wt (fun g => node g c ∈ F) ≤ F.card * emit := by
    simpa only [exists_prop,exists_eq_right'] using
      oneLoss_ex_le hn F (fun z g => node g c = z) (fun z _ => hcore c z)
  have hc' := oneLoss_ex_le hn univ (fun c g => node g c ∈ F) (fun c _ => hc c)
  have hcc : Fintype.card Pattern.Cell = 4 := by decide
  simp only [mem_univ,true_and,card_univ,hcc,Nat.cast_ofNat] at hc'
  have hm := oneLoss_ex_le hn M (fun w g => w ∈ mr marks g) (fun w hw => htouch w hw (hl w hw))
  have hm' : oneLoss wt (fun g => ¬ Disjoint M (mr marks g)) ≤ M.card * touch := by
    simpa only [Finset.not_disjoint_iff] using hm
  have ho := oneLoss_ex_le hn M (fun w g => g.1 ∈ near w) hout
  unfold rowBad
  apply le_trans (loss_or hn _ _)
  have h := loss_or hn (fun g => ¬Disjoint M (mr marks g)) (fun g => ∃ w ∈ M, g.1 ∈ near w)
  linarith

omit [DecidableEq W] in
include hn in
/-- A pointwise output marginal suffices when the near sets have bounded cardinal. -/
theorem oneLoss_output_near_le (w : W) {B : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : (near w).card ≤ B) (hout : ∀ z, oneLoss wt (fun g => g.1 = z) ≤ δ) :
    oneLoss wt (fun g => g.1 ∈ near w) ≤ B * δ := by
  have h := oneLoss_ex_le hn (near w) (fun z g => g.1 = z) (fun z _ => hout z)
  simp only [exists_eq_right'] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hδ)

end E713.PPath
