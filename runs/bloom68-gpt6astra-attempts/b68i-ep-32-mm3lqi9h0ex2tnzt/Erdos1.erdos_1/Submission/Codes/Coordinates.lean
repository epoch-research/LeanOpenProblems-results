import Submission.Codes.Packing

/-! Coordinate realization of the recursive words and the balanced integer code. -/

open scoped BigOperators
set_option autoImplicit false

namespace Erdos1Counterexample
namespace Codes

def Index : ℕ → Type
  | 0 => Unit
  | l+1 => Index l ⊕ (Index l ⊕ Unit)

instance indexFintype : (l : ℕ) → Fintype (Index l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l+1 => by
    letI := indexFintype l
    exact inferInstanceAs (Fintype (Index l ⊕ (Index l ⊕ Unit)))

@[simp] theorem card_index (l : ℕ) : Fintype.card (Index l) = dim l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change Fintype.card (Index l ⊕ (Index l ⊕ Unit)) = dim (l+1)
    simp only [Fintype.card_sum, Fintype.card_unit, ih, dim_succ]
    omega

def first : (l : ℕ) → Index l
  | 0 => ()
  | l+1 => Sum.inl (first l)

/-- The scalar coefficients, in the audited column order. -/
def coeff : {l : ℕ} → Index l → ℤ
  | 0, _ => 1
  | l+1, Sum.inl i => 2 * (cap l : ℤ) * coeff i
  | l+1, Sum.inr (Sum.inl i) => 2 * ((cap l : ℤ) - root l) * coeff i
  | l+1, Sum.inr (Sum.inr _) => root (l+1)

def bits : {l : ℕ} → Word l → Index l → Bool
  | 0, w, _ => w
  | _+1, (x,_,_), Sum.inl i => bits x i
  | _+1, (_,y,_), Sum.inr (Sum.inl i) => bits y i
  | _+1, (_,_,b), Sum.inr (Sum.inr _) => b

def ofBits : {l : ℕ} → (Index l → Bool) → Word l
  | 0, f => f ()
  | _+1, f => (ofBits (fun i => f (Sum.inl i)),
      ofBits (fun i => f (Sum.inr (Sum.inl i))), f (Sum.inr (Sum.inr ())))

@[simp] theorem bits_ofBits {l : ℕ} (f : Index l → Bool) : bits (ofBits f) = f := by
  induction l with
  | zero => funext i; cases i; rfl
  | succ l ih =>
    funext i
    rcases i with i | i
    · exact congrFun (ih (fun i => f (Sum.inl i))) i
    · rcases i with i | i
      · exact congrFun (ih (fun i => f (Sum.inr (Sum.inl i)))) i
      · cases i; rfl

theorem size_sum {l : ℕ} (w : Word l) : size w = ∑ i, bitVal (bits w i) := by
  induction l with
  | zero => simp [size, bits]
  | succ l ih =>
    rcases w with ⟨x,y,b⟩
    change size x + size y + bitVal b =
      ∑ i : Index l ⊕ (Index l ⊕ Unit), bitVal (bits (l := l+1) (x,y,b) i)
    simp only [Fintype.sum_sum_type, bits, Fintype.sum_unique, ih]
    ring

theorem value_sum {l : ℕ} (w : Word l) : value w = ∑ i, coeff i * bitVal (bits w i) := by
  induction l with
  | zero => simp [value, bits, coeff]
  | succ l ih =>
    rcases w with ⟨x,y,b⟩
    change 2 * (cap l : ℤ) * value x + 2 * ((cap l : ℤ) - root l) * value y +
      (root (l+1) : ℤ) * bitVal b =
      ∑ i : Index l ⊕ (Index l ⊕ Unit), coeff (l := l+1) i * bitVal (bits (l := l+1) (x,y,b) i)
    simp only [Fintype.sum_sum_type, coeff, bits, Fintype.sum_unique, ih,
      Finset.mul_sum, mul_assoc]
    ring

theorem first_coeff_power (l : ℕ) : ∃ k : ℕ, coeff (first l) = (2 : ℤ)^k := by
  induction l with
  | zero => exact ⟨0,rfl⟩
  | succ l ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨dim l + k + 1, ?_⟩
    change 2 * (cap l : ℤ) * coeff (first l) = _
    rw [hk, cap, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_add]
    ring

theorem first_coeff_coprime (l : ℕ) : IsCoprime (coeff (first l)) (root l : ℤ) := by
  obtain ⟨k,hk⟩ := first_coeff_power l
  rw [hk]
  have h : IsCoprime (2 : ℤ) (root l : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (root_odd l).coprime_two_left
  exact h.pow_left

/-- Ternary balanced relations vanish in the recursive coordinate system. -/
theorem balanced_index (l : ℕ) (z : Index l → ℤ)
    (hb : ∀ i, -1 ≤ z i ∧ z i ≤ 1)
    (hs : (∑ i, z i) = 0) (hd : (root l : ℤ) ∣ ∑ i, coeff i * z i) : z = 0 := by
  classical
  let x : Index l → Bool := fun i => decide (z i = 1)
  let y : Index l → Bool := fun i => decide (z i = -1)
  let wx : Word l := ofBits x
  let wy : Word l := ofBits y
  have hz (i : Index l) : z i = bitVal (bits wx i) - bitVal (bits wy i) := by
    simp only [wx, wy, bits_ofBits]
    have hi := hb i
    by_cases hp : z i = 1
    · simp [x, y, hp, bitVal]
    · by_cases hn : z i = -1
      · simp [x, y, hn, bitVal]
      · simp [x, y, hp, hn, bitVal]
        omega
  have hsize : size wx = size wy := by
    rw [size_sum, size_sum]
    have heq : (∑ i, z i) = (∑ i, bitVal (bits wx i)) - ∑ i, bitVal (bits wy i) := by
      simp only [hz, Finset.sum_sub_distrib]
    rw [heq] at hs
    exact sub_eq_zero.mp hs
  have hvalue : (∑ i, coeff i * z i) = value wx - value wy := by
    rw [value_sum, value_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hz]
    ring
  have hres : residue wx = residue wy := by
    apply sub_eq_zero.mp
    change (value wx : ZMod (root l)) - (value wy : ZMod (root l)) = 0
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rwa [hvalue] at hd
  have hxy := balanced_words hsize hres
  funext i
  change z i = 0
  rw [hz, hxy, sub_self]

/-- Reindexing preserves the exact `BalancedMod` interface of `Core`. -/
theorem balanced_fin {l n : ℕ} (e : Fin n ≃ Index l) :
    BalancedMod (fun i => coeff (e i)) (root l) := by
  classical
  intro z hb hs hd
  let z' : Index l → ℤ := fun j => z (e.symm j)
  have hb' (j) : -1 ≤ z' j ∧ z' j ≤ 1 := hb (e.symm j)
  have hs' : (∑ j, z' j) = 0 := by
    dsimp [z']
    rw [e.symm.sum_comp]
    exact hs
  have heq : (∑ j, coeff j * z' j) = ∑ i, coeff (e i) * z i := by
    simpa [z'] using (e.sum_comp (fun j => coeff j * z' j)).symm
  have hz := balanced_index l z' hb' hs' (heq ▸ hd)
  funext i
  have hi := congrFun hz (e i)
  simpa [z'] using hi

end Codes
end Erdos1Counterexample
