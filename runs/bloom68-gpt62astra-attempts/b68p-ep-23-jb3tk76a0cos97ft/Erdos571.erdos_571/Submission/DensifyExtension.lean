import Submission.DensifyUpper

/-! # The full extension with `k` adjacent anchor pairs

In KKL's notation this is `F(k)`: `k` new vertices on each side, with all
cross edges among new vertices and to opposite-side old vertices. Iterating
one pair gives the defect `a/(b+k*a)`, i.e. reciprocal defect `b/a+k`.
-/

namespace E571.Densify
open SimpleGraph
universe u
variable {V : Type u}

/-- The complete two-sided `k`-extension. As for `cone`, the Boolean
label of an anchor names the old colour class it is joined to. -/
def extension (F : SimpleGraph V) (c : V → Bool) (k : ℕ) : SimpleGraph (V ⊕ Fin k × Bool) where
  Adj
    | .inl v, .inl w => F.Adj v w
    | .inl v, .inr (_,s) | .inr (_,s), .inl v => c v = s
    | .inr (_,s), .inr (_,t) => s ≠ t
  symm := ⟨by rintro (v|⟨_,s⟩) (w|⟨_,t⟩) h; exacts [h.symm,h,h,Ne.symm h]⟩
  loopless := ⟨by rintro (v|⟨_,s⟩); exacts [F.loopless.irrefl _,fun h => h rfl]⟩

lemma extension_zero (F : SimpleGraph V) (c : V → Bool) : extension F c 0 ⊑ F := by
  let e := Equiv.sumEmpty V (Fin 0 × Bool)
  refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
  rintro (v|⟨i,_⟩) (w|⟨j,_⟩) h
  · exact h
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0

private def splitPair {k : ℕ} : (V ⊕ Fin (k+1) × Bool) → ((V ⊕ Bool) ⊕ Fin k × Bool)
  | .inl v => .inl (.inl v)
  | .inr (i,s) => Fin.cases (.inl (.inr s)) (fun j => .inr (j,s)) i

lemma extension_succ (F : SimpleGraph V) (c : V → Bool) (k : ℕ) :
    extension F c (k+1) ⊑ extension (cone F c) (Sum.elim c (!·)) k := by
  let back : ((V ⊕ Bool) ⊕ Fin k × Bool) → (V ⊕ Fin (k+1) × Bool)
    | .inl (.inl v) => .inl v
    | .inl (.inr s) => .inr (0,s)
    | .inr (j,s) => .inr (j.succ,s)
  have hi : Function.LeftInverse back splitPair := by
    rintro (v|⟨i,s⟩)
    · rfl
    · cases i using Fin.cases <;> rfl
  refine ⟨⟨⟨splitPair,?_⟩,hi.injective⟩⟩
  rintro (v|⟨i,s⟩) (w|⟨j,t⟩) h
  · exact h
  · cases j using Fin.cases <;> exact h
  · cases i using Fin.cases <;> exact h
  · have diff : ∀ b e : Bool, b ≠ e → (!b) = e := by decide
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact h
    · exact diff _ _ h
    · exact diff _ _ (Ne.symm h)
    · exact h

/-- Erdős–Simonovits upper for any fixed number of new vertices *per side*.
The input and the output are ordinary graph upper bounds. -/
theorem extension_upper (regularize : RegularizeBridge.{u}) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {F : SimpleGraph V} {c : V → Bool} (hc : F.Connected) (hp : Proper F c)
    (h : Upper F (2 - (a:ℝ)/b)) (k : ℕ) : Upper (extension F c k) (2 - (a:ℝ)/(b+k*a:ℕ)) := by
  induction k generalizing V b with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using upper_of_contained (extension_zero F c) h
  | succ k ih =>
    have h' := cone_upper regularize ha hab hc hp h
    have u := ih (V := V ⊕ Bool) (b := a+b) (Nat.le_add_right _ _) (cone_connected F c) (cone_proper hp)
      (by simpa only [Nat.cast_add] using h')
    rw [show b+(k+1)*a = a+b+k*a by ring]
    exact upper_of_contained (extension_succ F c k) u

end E571.Densify
