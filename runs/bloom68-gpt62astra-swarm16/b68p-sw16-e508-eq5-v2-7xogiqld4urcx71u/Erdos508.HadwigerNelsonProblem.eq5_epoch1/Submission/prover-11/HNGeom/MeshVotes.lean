import Mathlib

/-!
# A parity test on tagged chart triangles
If distinct blocks of triangles share no tag edge, the ordinary lower-half-plane
crossing parity can be erased on the whole central block. A grid filling would
then have total boundary parity both zero and one. Needs no winding numbers.
-/

noncomputable section
open Finset Set
namespace MeshVotes

/-- Tag points of a chart triangle are within two of the common chart root.
Only edges *on triangles* must determine a unique root. -/
structure Data (α : Type*) where
  pos : α → ℂ
  Tri : ℂ → Finset α → Prop
  near : ∀ {x s}, Tri x s → ∀ a ∈ s, ‖pos a - x‖ ≤ 2
  sole : ∀ {x y s t a b}, Tri x s → Tri y t → a ≠ b → a ∈ s → b ∈ s → a ∈ t → b ∈ t → x = y

variable {α : Type*} [DecidableEq α]

/-- A root is central if both coordinates have absolute value at most five. -/
def central (x : ℂ) := |x.re| ≤ 5 ∧ |x.im| ≤ 5

def Data.erased (D : Data α) (e : Finset α) := ∃ x, central x ∧ ∃ s, D.Tri x s ∧ e ⊆ s

def Data.sign (D : Data α) (a : α) : ZMod 2 := if 0 ≤ (D.pos a).re then 1 else 0

def Data.vote (D : Data α) (a b : α) : ZMod 2 := by
  classical
  exact if D.erased {a,b} then 0 else
    if (D.pos a).im ≤ 0 ∧ (D.pos b).im ≤ 0 then D.sign a + D.sign b else 0

@[simp] lemma Data.vote_self (D : Data α) (a : α) : D.vote a a = 0 := by
  classical
  simp [Data.vote, ZModModule.add_self]

lemma Data.vote_comm (D : Data α) (a b : α) : D.vote a b = D.vote b a := by
  classical
  simp [Data.vote, Finset.pair_comm a b, and_comm, add_comm]

private lemma re_close (x y : ℂ) (h : ‖x-y‖ ≤ 2) : -2 ≤ x.re-y.re ∧ x.re-y.re ≤ 2 :=
  abs_le.mp <| (Complex.abs_re_le_norm (x-y)).trans h

private lemma im_close (x y : ℂ) (h : ‖x-y‖ ≤ 2) : -2 ≤ x.im-y.im ∧ x.im-y.im ≤ 2 :=
  abs_le.mp <| (Complex.abs_im_le_norm (x-y)).trans h

private lemma Data.vote_erase (D : Data α) {x s} (hc : central x) (ht : D.Tri x s)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : D.vote a b = 0 := by
  classical
  have he : D.erased {a,b} := ⟨x, hc, s, ht, by simp [Finset.insert_subset_iff, ha, hb]⟩
  simp [Data.vote, he]

private lemma Data.vote_keep (D : Data α) {x s} (hc : ¬ central x) (ht : D.Tri x s)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : D.vote a b =
    if (D.pos a).im ≤ 0 ∧ (D.pos b).im ≤ 0 then D.sign a + D.sign b else 0 := by
  classical
  rcases eq_or_ne a b with rfl | h
  · simp [ZModModule.add_self]
  · have hn : ¬D.erased {a,b} := by
      rintro ⟨y,hy,t,h't,he⟩
      exact hc ((D.sole ht h't h ha hb (he (by simp)) (he (by simp))) ▸ hy)
    simp [Data.vote, hn]

private lemma add_three (a b c : ZMod 2) : (a+b)+(b+c)+(c+a)=0 := by
  calc _ = (a+a)+(b+b)+(c+c) := by ac_rfl
       _ = 0 := by simp [ZModModule.add_self]

/-- Every chart triangle has zero parity. -/
lemma Data.vote_triangle (D : Data α) {x s} (ht : D.Tri x s) {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : D.vote a b + D.vote b c + D.vote c a = 0 := by
  by_cases h : central x
  · rw [D.vote_erase h ht ha hb, D.vote_erase h ht hb hc, D.vote_erase h ht hc ha]; simp
  rw [D.vote_keep h ht ha hb, D.vote_keep h ht hb hc, D.vote_keep h ht hc ha]
  rcases not_and_or.mp h with hx | hx
  · have h1 := re_close _ _ (D.near ht a ha)
    have h2 := re_close _ _ (D.near ht b hb)
    have h3 := re_close _ _ (D.near ht c hc)
    simp only [abs_le, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · simp [Data.sign, show ¬0 ≤ (D.pos a).re by linarith,
        show ¬0 ≤ (D.pos b).re by linarith, show ¬0 ≤ (D.pos c).re by linarith]
    · simp [Data.sign, show 0 ≤ (D.pos a).re by linarith,
        show 0 ≤ (D.pos b).re by linarith, show 0 ≤ (D.pos c).re by linarith, ZModModule.add_self]
  · have h1 := im_close _ _ (D.near ht a ha)
    have h2 := im_close _ _ (D.near ht b hb)
    have h3 := im_close _ _ (D.near ht c hc)
    simp only [abs_le, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · simp [show (D.pos a).im ≤ 0 by linarith, show (D.pos b).im ≤ 0 by linarith,
        show (D.pos c).im ≤ 0 by linarith, add_three]
    · simp [show ¬(D.pos a).im ≤ 0 by linarith, show ¬(D.pos b).im ≤ 0 by linarith,
        show ¬(D.pos c).im ≤ 0 by linarith]

lemma Data.vote_bottom (D : Data α) {a b : α} (ha : (D.pos a).im ≤ -8)
    (hb : (D.pos b).im ≤ -8) : D.vote a b = D.sign a + D.sign b := by
  classical
  have hn : ¬D.erased {a,b} := by
    rintro ⟨x, hx, s, hs, he⟩
    rcases abs_le.mp hx.2 with ⟨hl,hr⟩
    have h1 := im_close _ _ (D.near hs a (he (by simp)))
    linarith
  simp [Data.vote, hn, show (D.pos a).im ≤ 0 by linarith, show (D.pos b).im ≤ 0 by linarith]

lemma Data.vote_left (D : Data α) {a b : α} (ha : (D.pos a).re < 0)
    (hb : (D.pos b).re < 0) : D.vote a b = 0 := by
  classical
  simp [Data.vote, Data.sign, ha.not_ge, hb.not_ge]

lemma Data.vote_right (D : Data α) {a b : α} (ha : 0 ≤ (D.pos a).re)
    (hb : 0 ≤ (D.pos b).re) : D.vote a b = 0 := by
  classical
  simp [Data.vote, Data.sign, ha, hb, ZModModule.add_self]

lemma Data.vote_top (D : Data α) {a b : α} (ha : 0 < (D.pos a).im) : D.vote a b = 0 := by
  classical
  simp [Data.vote, ha.not_ge]

/-- A linear cochain, on the same `Finset α → ZMod 2` chain model used by `GridFill`. -/
def Data.weight (D : Data α) (e : Finset α) : ZMod 2 := by
  classical
  exact if e.card=2 ∧ ¬D.erased e ∧ ∀a∈e,(D.pos a).im ≤ 0 then ∑a∈e,D.sign a else 0

def Data.test [Fintype α] (D : Data α) : (Finset α → ZMod 2) →+ ZMod 2 where
  toFun C := ∑e, D.weight e * C e
  map_zero' := by simp
  map_add' C C' := by simp [mul_add, Finset.sum_add_distrib]

lemma Data.test_edge [Fintype α] (D : Data α) (a b : α) :
    D.test (if a=b then 0 else Pi.single ({a,b}:Finset α) 1) = D.vote a b := by
  classical
  by_cases h : a=b
  · subst b; simp
  · simp only [h, if_false, Data.test, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Fintype.sum_eq_single {a,b} (fun e hn => by simp [hn])]
    simp [Data.weight, Data.vote, h, Finset.card_pair h,
      ite_and, ite_not, Finset.mem_insert, Finset.mem_singleton]

/-- Scalar evaluation on a path of vertices with given endpoints. -/
def Data.path (D : Data α) (a : α) (l : List α) (b : α) : ZMod 2 :=
  match l with
  | [] => D.vote a b
  | c :: r => D.vote a c + D.path c r b

lemma Data.path_bottom (D : Data α) {a b : α} (l : List α) (ha : (D.pos a).im ≤ -8)
    (hl : ∀t∈l,(D.pos t).im ≤ -8) (hb : (D.pos b).im ≤ -8) : D.path a l b = D.sign a + D.sign b := by
  induction l generalizing a with
  | nil => exact D.vote_bottom ha hb
  | cons c r ih =>
    simp only [List.forall_mem_cons] at hl
    rw [Data.path, D.vote_bottom ha hl.1, ih hl.1 hl.2]
    calc _ = (D.sign c + D.sign c) + (D.sign a + D.sign b) := by ac_rfl
         _ = _ := by simp [ZModModule.add_self]

lemma Data.path_zero (D : Data α) {S : Set α} (hz : ∀a∈S,∀b∈S, D.vote a b = 0)
    {a b : α} (l : List α) (ha : a∈S) (hl : ∀t∈l,t∈S) (hb : b∈S) : D.path a l b = 0 := by
  induction l generalizing a with
  | nil => exact hz a ha b hb
  | cons c r ih =>
    simp only [List.forall_mem_cons] at hl
    simp [Data.path, hz a ha c hl.1, ih hl.1 hl.2]

/-- Discrete rectangle integration, mod two; applies when each grid edge has already been
replaced by a tag walk. The bottom-row potential `s i` is the sign of the `i`th corner label. -/
theorem rectangle (N : ℕ) (H V : ℕ → ℕ → ZMod 2) (s : ℕ → ZMod 2)
    (faces : ∀i<N,∀j<N, H i j + V (i+1) j + H i (j+1) + V i j = 0)
    (left : ∀j<N, V 0 j = 0) (right : ∀j<N, V N j = 0) (top : ∀i<N, H i N = 0)
    (bottom : ∀i<N, H i 0 = s i + s (i+1)) : s N = s 0 := by
  let r (j : ℕ) := ∑i∈Finset.range N,H i j
  have step (j : ℕ) (hj : j < N) : r (j+1) = r j := by
    apply sub_eq_zero.mp
    calc
      _ = ∑i∈Finset.range N,(H i (j+1) - H i j) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑i∈Finset.range N,(V (i+1) j - V i j) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        apply sub_eq_zero.mp
        simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm, add_left_comm,
          add_assoc] using faces i (Finset.mem_range.mp hi) j hj
      _ = V N j - V 0 j := Finset.sum_range_sub (fun i => V i j) _
      _ = 0 := by rw [left j hj, right j hj, sub_self]
  have ht : r N = 0 := Finset.sum_eq_zero fun i hi => top i (Finset.mem_range.mp hi)
  have he : r N - r 0 = ∑ j ∈ Finset.range N, (r (j+1)-r j) := (Finset.sum_range_sub _ _).symm
  have hr : r N = r 0 := sub_eq_zero.mp (he.trans (Finset.sum_eq_zero fun j hj => by rw [step j (Finset.mem_range.mp hj), sub_self]))
  apply sub_eq_zero.mp
  calc _ = ∑i∈Finset.range N,(s (i+1)-s i) := (Finset.sum_range_sub _ _).symm
       _ = r 0 := by
         apply Finset.sum_congr rfl; intro i hi
         rw [bottom i (Finset.mem_range.mp hi), sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
       _ = 0 := hr.symm.trans ht

#print axioms Data.vote_triangle
#print axioms Data.test_edge
#print axioms rectangle
end MeshVotes
