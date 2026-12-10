import Submission.FrameSplit29
import Submission.RollCell23
import Submission.RollCore

/-! # Exact propagation of local carry-kernel equalities in the common wall -/
namespace Erdos66.Roll
open Finset Erdos66.NearFrame
variable (M : Model)

private def span29 (a b : ℕ) := M.U b / M.U a
private lemma mul_span29 {a b : ℕ} (hab : a≤b) : M.U a * span29 M a b = M.U b :=
  Nat.mul_div_cancel' (M.U_dvd_U hab)
private lemma span29_pos {a b : ℕ} (hab : a≤b) : 0<span29 M a b :=
  Nat.div_pos (Nat.le_of_dvd (M.U_pos _) (M.U_dvd_U hab)) (M.U_pos _)
private lemma span29_succ {a b : ℕ} (hab : a≤b) : span29 M a (b+1) = span29 M a b * M.rad b := by
  apply Nat.eq_of_mul_eq_mul_left (M.U_pos a)
  rw [mul_span29 M (by omega : a≤b+1),←Nat.mul_assoc,mul_span29 M hab,M.U_succ]

private lemma dig29_restrict (v : ℕ) {c t : ℕ} (hct : c<t) :
    M.dig23 c (v % M.U t) = M.dig23 c v := by
  unfold Model.dig23 Model.block
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd, Nat.mod_mul_right_div_self]
  exact M.U_dvd_U (by omega : c+1 ≤ t)

private def wordOK29 (a b i j : ℕ) (u v : ℕ → ℕ×ℕ×ℕ) (x y : ℕ) : Prop :=
    ∀ c ∈ Ico a b, M.cellOK23 c i (u c) (M.dig23 c (M.U a * x)) ∧
      M.cellOK23 c j (v c) (M.dig23 c (M.U a * y))

private lemma wordOK_split29 {a t : ℕ} (hat : a≤t) (i j : ℕ) (u v : ℕ → ℕ×ℕ×ℕ)
    (x y : Fin (span29 M a t * M.rad t)) :
    wordOK29 M a (t+1) i j u v x y ↔ wordOK29 M a t i j u v (x.val%span29 M a t) (y.val%span29 M a t) ∧
      M.cellOK23 t i (u t) (x.val/span29 M a t) ∧ M.cellOK23 t j (v t) (y.val/span29 M a t) := by
  have hrest (c z : ℕ) (hc : c<t) : M.dig23 c (M.U a*(z%span29 M a t)) = M.dig23 c (M.U a*z) := by
    rw [←Nat.mul_mod_mul_left, mul_span29 M hat, dig29_restrict M _ hc]
  have hlast (z : Fin (span29 M a t * M.rad t)) : M.dig23 t (M.U a*z) = z.val / span29 M a t := by
    unfold Model.dig23 Model.block
    rw [←mul_span29 M hat,Nat.mul_div_mul_left _ _ (M.U_pos _), Nat.mod_eq_of_lt]
    exact (Nat.div_lt_iff_lt_mul (span29_pos M hat)).mpr (z.isLt.trans_eq (Nat.mul_comm _ _))
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro c hc; have hc' := mem_Ico.mp hc
      rw [hrest c _ hc'.2,hrest c _ hc'.2]
      exact h c (mem_Ico.mpr (by omega))
    · rw [←hlast x,←hlast y]; exact h t (mem_Ico.mpr (by omega))
  · rintro ⟨h,hx,hy⟩ c hc
    have hc' := mem_Ico.mp hc
    by_cases he : c=t
    · subst c; simpa only [hlast] using And.intro hx hy
    · have hct : c<t := by omega
      rw [←hrest c x.val hct,←hrest c y.val hct]; exact h _ (mem_Ico.mpr ⟨hc'.1,hct⟩)

/-- Number of carry-channel pairs in `[a,t)` subject to all the given per-place raw/tag tests. -/
noncomputable def Model.middleCount29 (a t n i j : ℕ) (u v : ℕ → ℕ×ℕ×ℕ) (cin cout : ℕ) : ℕ :=
    (middlePairs (M.U t / M.U a) (n/M.U a % (M.U t/M.U a)) cin cout (fun x y ↦
      ∀ c ∈ Ico a t, M.cellOK23 c i (u c) (M.dig23 c (M.U a*x)) ∧
        M.cellOK23 c j (v c) (M.dig23 c (M.U a*y)))).card

/-- Splitting off the last active place gives the exact two-state transition. -/
lemma Model.middleCount29_succ {a t : ℕ} (hat : a≤t) (n i j : ℕ) (u v : ℕ → ℕ×ℕ×ℕ)
    {cin cout : ℕ} (hc : cin<2) : M.middleCount29 a (t+1) n i j u v cin cout =
      ∑ d : Fin 2, M.middleCount29 a t n i j u v cin d * M.kern23 t n i j (u t) (v t) d cout := by
  classical
  change (middlePairs (span29 M a (t+1)) (n/M.U a % span29 M a (t+1)) cin cout
    (wordOK29 M a (t+1) i j u v)).card = _
  rw [span29_succ M hat, middlePairs_split (span29_pos M hat) hc _ (wordOK29 M a t i j u v)
    (fun x y => M.cellOK23 t i (u t) x ∧ M.cellOK23 t j (v t) y) (wordOK_split29 M hat i j u v)]
  simp only [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,mul_span29 M hat]
  apply sum_congr rfl; intro d _
  apply congrArg ((M.middleCount29 a t n i j u v cin d) * ·)
  unfold Model.kern23
  apply congrArg Finset.card
  ext e; classical simp only [middlePairs,mem_filter,mem_univ,true_and, Model.dig23,Model.block]
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩

/-- Equality of local kernels on `[a,t)` gives equality of all middle-frame counts.
The two target integers need not have equal digits at any active factor. -/
theorem Model.middleCount29_congr {a t n n' i j : ℕ} (hat : a≤t) (u v : ℕ → ℕ×ℕ×ℕ)
    (h : ∀ c ∈ Ico a t, ∀ d<2, ∀ e<2, M.kern23 c n i j (u c) (v c) d e = M.kern23 c n' i j (u c) (v c) d e)
    {cin cout : ℕ} (hd : cin<2) (he : cout<2) :
    M.middleCount29 a t n i j u v cin cout = M.middleCount29 a t n' i j u v cin cout := by
  induction t, hat using Nat.le_induction generalizing cin cout with
  | base => simp only [Model.middleCount29, Nat.div_self (M.U_pos a),Nat.mod_one]
  | succ t hat ih =>
    rw [M.middleCount29_succ hat _ i j u v hd,M.middleCount29_succ hat _ i j u v hd]
    apply sum_congr rfl; intro d _
    congr 1
    · apply ih _ hd d.isLt
      exact fun c hc => h c (mem_Ico.mpr (by have := mem_Ico.mp hc; omega))
    · exact h t (mem_Ico.mpr (by omega)) d d.isLt cout he

end Erdos66.Roll
