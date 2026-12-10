import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! A small binary-resolution proof checker. Each clause is stored as two masks of variables. -/
namespace HN508.Tangent
abbrev Clause := ℕ × ℕ

def Sat (v : ℕ → Prop) (c : Clause) : Prop := ∃ i, (c.1.testBit i = true ∧ v i) ∨ (c.2.testBit i = true ∧ ¬v i)

def remBit (a k : ℕ) := a ^^^ (a &&& 2 ^ k)

def res (c d : Clause) (i : ℕ) : Clause :=
  (remBit c.1 i ||| d.1, c.2 ||| remBit d.2 i)

lemma res_sound {v : ℕ → Prop} {c d : Clause} (i : ℕ) (hc : Sat v c) (hd : Sat v d) : Sat v (res c d i) := by
  classical
  by_cases h : v i
  · rcases hd with ⟨j,hj | hj⟩
    · exact ⟨j, Or.inl ⟨by simp [res, hj.1], hj.2⟩⟩
    · have hij : i ≠ j := by rintro rfl; exact hj.2 h
      exact ⟨j, Or.inr ⟨by simp [res, remBit, Nat.testBit_two_pow, hij, hj.1], hj.2⟩⟩
  · rcases hc with ⟨j,hj | hj⟩
    · have hij : i ≠ j := by rintro rfl; exact h hj.2
      exact ⟨j, Or.inl ⟨by simp [res, remBit, Nat.testBit_two_pow, hij, hj.1], hj.2⟩⟩
    · exact ⟨j, Or.inr ⟨by simp [res, hj.1], hj.2⟩⟩

def contained (a b : Clause) : Bool := ((a.1 &&& b.1) == a.1) && ((a.2 &&& b.2) == a.2)
lemma contained_sound {a b : Clause} {v : ℕ → Prop} (hh : contained a b) (ha : Sat v a) : Sat v b := by
  simp only [contained, Bool.and_eq_true, beq_iff_eq] at hh
  rcases ha with ⟨i, h|h⟩
  · have h₁ := congrArg (fun n : ℕ => n.testBit i) hh.1
    simp [h.1] at h₁
    exact ⟨i, Or.inl ⟨h₁,h.2⟩⟩
  · have h₁ := congrArg (fun n : ℕ => n.testBit i) hh.2
    simp [h.1] at h₁
    exact ⟨i, Or.inr ⟨h₁,h.2⟩⟩

/-- A chain starts at a clause index then resolves with further clauses.
The parity of `r` determines which parent supplies the positive literal at variable `r/2`. -/
abbrev Chain := ℕ × List (ℕ × ℕ)

def chainStep (get : ℕ → Clause) (c : Clause) (qr : ℕ × ℕ) : Clause :=
  if qr.2 % 2 = 0 then res c (get qr.1) (qr.2/2) else res (get qr.1) c (qr.2/2)

def chainVal (get : ℕ → Clause) (s : Chain) := s.2.foldl (chainStep get) (get s.1)

def checkOne (get : ℕ → Clause) (i : ℕ) (s : Chain) : Bool :=
  (s.1 < i) && s.2.all (fun q => q.1 < i) && contained (chainVal get s) (get i)

theorem checkOne_sound {v : ℕ → Prop} {get : ℕ → Clause} {s : Chain} {i : ℕ}
    (hh : checkOne get i s) (prev : ∀ j < i, Sat v (get j)) : Sat v (get i) := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
  refine contained_sound hh.2 ?_
  apply List.foldlRecOn s.2 _ (motive := Sat v) (prev s.1 hh.1.1)
  intro c hc qr hq
  unfold chainStep
  split
  · exact res_sound _ hc (prev _ (hh.1.2 qr hq))
  · exact res_sound _ (prev _ (hh.1.2 qr hq)) hc

theorem certificate {v : ℕ → Prop} {get : ℕ → Clause} {first count : ℕ} {proof : ℕ → Chain}
    (base : ∀ j < first, Sat v (get j))
    (steps : ∀ j < count, checkOne get (first+j) (proof j))
    (emptyCert : get (first + (count-1)) = (0,0)) (hcount : 0 < count) : False := by
  have H (i : ℕ) (h : i < first+count) : Sat v (get i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hb : i < first
      · exact base i hb
      · have he : first+(i-first) = i := by omega
        exact checkOne_sound (he ▸ steps (i-first) (by omega)) (fun j hj => ih j hj (by omega))
  have hf := H (first+(count-1)) (by omega)
  rw [emptyCert] at hf
  simpa [Sat] using hf
end HN508.Tangent
