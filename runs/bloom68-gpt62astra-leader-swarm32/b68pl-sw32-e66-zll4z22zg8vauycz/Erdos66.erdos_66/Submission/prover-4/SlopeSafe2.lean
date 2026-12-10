import FormalConjecturesUtil

/-! # Large characteristic preserves finite slope layers

One explicit characteristic cutoff guarantees that all the slope labels stay distinct and
that the denominators of normalized chords are nonzero. It applies to any auxiliary field as
well as the prime field itself. -/

namespace Erdos66.HueCoeff

noncomputable section

variable {I : Type*} [Fintype I] (u : I → ℤ)

/-- A simultaneous cutoff for label denominators, pair denominators, and specialization
injectivity. It also applies when the given finite label set is empty. -/
def slopeBound : ℕ := 2 * Finset.univ.sup (fun i => (u i).natAbs)

/-- All denominators and distinctions of slope labels survive sufficiently large
characteristic. Pair sum positivity is used only here, and not in the chord algebra. -/
theorem slope_bound_spec {u : I → ℤ} (hpos : ∀ i, 0 < u i) (hinj : Function.Injective u)
    {p : ℕ} (hp : slopeBound u < p) (F : Type*) [Field F] [CharP F p] :
    (∀ i, (u i : F) ≠ 0) ∧ (∀ i j, (u i : F) + u j ≠ 0) ∧
    Function.Injective (fun i => (u i : F)) := by
  let m := Finset.univ.sup (fun i => (u i).natAbs)
  have hmp : (2:ℤ) * m < p := by exact_mod_cast hp
  have h₀ : (0:ℤ) ∈ Set.Ico 0 (p:ℤ) := ⟨le_rfl,by omega⟩
  have hm i : u i ≤ m := by
    have h := Finset.le_sup (f:=fun i => (u i).natAbs) (Finset.mem_univ i)
    calc _ ≤ |u i| := le_abs_self _
         _ = ((u i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
         _ ≤ _ := by exact_mod_cast h
  have hmem i : u i ∈ Set.Ico 0 (p:ℤ) := ⟨(hpos i).le,by have := hm i; omega⟩
  have hfield := CharP.intCast_injOn_Ico F p
  refine ⟨fun i h => (hpos i).ne' (hfield (hmem i) h₀ (by simpa using h)), ?_, ?_⟩
  · intro i j h
    have h₁ : 0 < u i + u j := add_pos (hpos _) (hpos _)
    have h₂ : u i + u j ≤ 2*m := by have := hm i; have := hm j; omega
    exact h₁.ne' (hfield ⟨h₁.le,h₂.trans_lt hmp⟩ h₀ (by simpa using h))
  · exact fun i j h => hinj (hfield (hmem i) (hmem j) h)

/-- The slopes `a(i+1)-1`, of which the signed template slopes are an instance. -/
def apSlope (a : ℕ) {k : ℕ} (i : Fin k) : ℤ := (a*((i:ℕ)+1)-1 : ℕ)

lemma apSlope_eq (a : ℕ) (ha : 0<a) {k : ℕ} (i : Fin k) :
    apSlope a i = (a:ℤ)*((i:ℕ)+1)-1 := by
  unfold apSlope
  have h := Nat.mul_pos ha (Nat.succ_pos i.val)
  rw [Nat.cast_sub (show 1 ≤ a*((i:ℕ)+1) from h)]
  push_cast
  rfl

lemma apSlope_data {a k : ℕ} (ha : 2≤a) :
    (∀ i : Fin k, 0 < apSlope a i) ∧ (Function.Injective (apSlope a (k:=k))) ∧
    ∀ (i j r s : Fin k), (i:ℕ)+j = (r:ℕ)+s → apSlope a i + apSlope a j = apSlope a r + apSlope a s := by
  have ha' : 0<a := by omega
  have haℤ : (2:ℤ) ≤ a := by exact_mod_cast ha
  have hacast : (a:ℤ) ≠ 0 := by omega
  simp only [apSlope_eq a ha']
  refine ⟨?_, ?_, ?_⟩
  · intro i
    nlinarith [Int.natCast_nonneg (i:ℕ), mul_nonneg (le_of_lt (show (0:ℤ) < a by omega)) (Int.natCast_nonneg (i:ℕ))]
  · intro i j h
    simp only [apSlope_eq a ha'] at h
    have h' : (a:ℤ)*((i:ℕ)+1) = (a:ℤ)*((j:ℕ)+1) := sub_left_inj.mp h
    have h'' : ((i:ℕ):ℤ) = ((j:ℕ):ℤ) := add_right_cancel (mul_left_cancel₀ hacast h')
    exact Fin.ext (by exact_mod_cast h'')
  · intro i j r s h
    have h' : ((i:ℕ):ℤ)+j.val = r.val+s.val := by exact_mod_cast h
    linear_combination (a:ℤ)*h'

end
end Erdos66.HueCoeff
