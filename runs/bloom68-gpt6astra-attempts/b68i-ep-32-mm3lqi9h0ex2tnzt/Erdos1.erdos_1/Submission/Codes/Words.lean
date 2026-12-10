import Submission.Codes.Arithmetic

/-! Recursive Boolean words and detecting tags.  A tag is represented by its
unique word of maximum cardinality; counting these representatives avoids any
choice of interval endpoints. -/

open scoped BigOperators
set_option autoImplicit false

namespace Erdos1Counterexample
namespace Codes

def Word : ℕ → Type
  | 0 => Bool
  | l+1 => Word l × Word l × Bool

instance wordFintype : (l : ℕ) → Fintype (Word l)
  | 0 => inferInstanceAs (Fintype Bool)
  | l+1 => by
    letI := wordFintype l
    exact inferInstanceAs (Fintype (Word l × Word l × Bool))

instance wordNonempty : (l : ℕ) → Nonempty (Word l)
  | 0 => inferInstanceAs (Nonempty Bool)
  | l+1 => by
    let := wordNonempty l
    exact inferInstanceAs (Nonempty (Word l × Word l × Bool))

def Tag : ℕ → Type
  | 0 => Unit
  | l+1 => ℤ × Tag l × Tag l

def bitVal (b : Bool) : ℤ := if b then 1 else 0
@[simp] theorem bitVal_false : bitVal false = 0 := rfl
@[simp] theorem bitVal_true : bitVal true = 1 := rfl

theorem bitVal_bounds (b : Bool) : 0 ≤ bitVal b ∧ bitVal b ≤ 1 := by
  cases b <;> norm_num

def size : {l : ℕ} → Word l → ℤ
  | 0, b => bitVal b
  | _+1, (x,y,b) => size x + size y + bitVal b

def tag : {l : ℕ} → Word l → Tag l
  | 0, _ => ()
  | _+1, (x,y,_) => (size x - size y, tag x, tag y)

/-- The maximum-cardinality word in a tag fiber. -/
def IsPeak : {l : ℕ} → Word l → Prop
  | 0, b => b = true
  | _+1, (x,y,b) => b = true ∧ (IsPeak x ∨ IsPeak y)

def Peak (l : ℕ) := {w : Word l // IsPeak w}

noncomputable instance peakFintype (l : ℕ) : Fintype (Peak l) := by
  classical
  dsimp [Peak]
  infer_instance

@[simp] theorem card_word (l : ℕ) : Fintype.card (Word l) = cap l := by
  induction l with
  | zero => exact Fintype.card_bool
  | succ l ih =>
    change Fintype.card (Word l × Word l × Bool) = cap (l+1)
    simp only [Fintype.card_prod, Fintype.card_bool, ih, cap_succ]
    ring

/-- Cardinality and tag together detect the entire Boolean word. -/
theorem tag_size_injective {l : ℕ} {x y : Word l}
    (ht : tag x = tag y) (hs : size x = size y) : x = y := by
  induction l with
  | zero => cases x <;> cases y <;> simp_all [size, bitVal] <;> rfl
  | succ l ih =>
    rcases x with ⟨x₁,x₂,b⟩
    rcases y with ⟨y₁,y₂,b'⟩
    change (size x₁ - size x₂, tag x₁, tag x₂) =
      (size y₁ - size y₂, tag y₁, tag y₂) at ht
    obtain ⟨hq, htt⟩ := Prod.mk.inj ht
    obtain ⟨htx, hty⟩ := Prod.mk.inj htt
    change size x₁ + size x₂ + bitVal b = size y₁ + size y₂ + bitVal b' at hs
    have hb : b = b' := by
      cases b <;> cases b' <;> simp only [bitVal_false, bitVal_true] at hs
      all_goals first | rfl | omega
    subst b'
    have hx : x₁ = y₁ := ih htx (by omega)
    have hy : x₂ = y₂ := ih hty (by omega)
    subst y₁; subst y₂; rfl

/-- Every peak dominates the cardinalities of all words with its tag. -/
theorem peak_dominates {l : ℕ} {x y : Word l} (hx : IsPeak x)
    (ht : tag x = tag y) : size y ≤ size x := by
  induction l with
  | zero =>
    change x = true at hx
    subst x
    exact (bitVal_bounds y).2
  | succ l ih =>
    rcases x with ⟨x₁,x₂,b⟩
    rcases y with ⟨y₁,y₂,b'⟩
    obtain ⟨hb,hp⟩ := hx
    subst b
    change (size x₁ - size x₂, tag x₁, tag x₂) =
      (size y₁ - size y₂, tag y₁, tag y₂) at ht
    obtain ⟨hq, htt⟩ := Prod.mk.inj ht
    obtain ⟨htx, hty⟩ := Prod.mk.inj htt
    change size y₁ + size y₂ + bitVal b' ≤ size x₁ + size x₂ + 1
    have hb' := (bitVal_bounds b').2
    rcases hp with hp | hp
    · have h := ih hp htx
      omega
    · have h := ih hp hty
      omega

/-- A nonmaximum word advances by exactly one within the same tag fiber. -/
theorem advance_nonpeak {l : ℕ} (w : Word l) (hw : ¬ IsPeak w) :
    ∃ w' : Word l, tag w' = tag w ∧ size w' = size w + 1 := by
  induction l with
  | zero =>
    cases w
    · exact ⟨true, rfl, rfl⟩
    · exact (hw rfl).elim
  | succ l ih =>
    rcases w with ⟨x,y,b⟩
    cases b with
    | false =>
      refine ⟨(x,y,true), rfl, ?_⟩
      simp [size]
    | true =>
      have hx : ¬ IsPeak x := fun hx => hw ⟨rfl, Or.inl hx⟩
      have hy : ¬ IsPeak y := fun hy => hw ⟨rfl, Or.inr hy⟩
      obtain ⟨x',htx,hsx⟩ := ih x hx
      obtain ⟨y',hty,hsy⟩ := ih y hy
      refine ⟨(x',y',false), ?_, ?_⟩
      · simp only [tag, htx, hty, hsx, hsy]
        congr 1; omega
      · simp only [size, bitVal_false, bitVal_true, hsx, hsy]
        omega

/-- Each tag has a peak representative. -/
theorem exists_peak {l : ℕ} (w : Word l) :
    ∃ p : Peak l, tag p.val = tag w := by
  classical
  let s := Finset.univ.filter (fun v : Word l => tag v = tag w)
  have hne : s.Nonempty := ⟨w, by simp [s]⟩
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image size hne
  have htag : tag v = tag w := (Finset.mem_filter.mp hv).2
  have hp : IsPeak v := by
    by_contra hn
    obtain ⟨v',ht,hs⟩ := advance_nonpeak v hn
    have hv' : v' ∈ s := by simp [s, ht, htag]
    have := hmax v' hv'
    omega
  exact ⟨⟨v,hp⟩, htag⟩

theorem peak_tag_injective (l : ℕ) :
    Function.Injective (fun p : Peak l => tag p.val) := by
  intro p q h
  apply Subtype.ext
  exact tag_size_injective h (le_antisymm (peak_dominates q.property h.symm)
    (peak_dominates p.property h))

/-- A disjoint decomposition of the new maximum words. -/
noncomputable def peakEquiv (l : ℕ) :
    Peak (l+1) ≃ (Peak l × Word l) ⊕ ({w : Word l // ¬ IsPeak w} × Peak l) := by
  classical
  refine {
    toFun := fun p => if hx : IsPeak p.val.1 then
      Sum.inl (⟨p.val.1,hx⟩, p.val.2.1)
      else Sum.inr (⟨p.val.1,hx⟩, ⟨p.val.2.1,p.property.2.resolve_left hx⟩)
    invFun := fun p => match p with
      | Sum.inl (x,y) => ⟨(x.val,y,true), rfl, Or.inl x.property⟩
      | Sum.inr (x,y) => ⟨(x.val,y.val,true), rfl, Or.inr y.property⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨x,y,b⟩,hp⟩
    obtain ⟨hb,hp⟩ := hp
    subst b
    dsimp
    by_cases hx : IsPeak x <;> simp [hx] <;> rfl
  · rintro (⟨⟨x,hx⟩,y⟩ | ⟨⟨x,hx⟩,⟨y,hy⟩⟩) <;> simp [hx]

/-- The exact number of tags, counted using their unique peak representatives. -/
@[simp] theorem card_peak (l : ℕ) : Fintype.card (Peak l) = root l := by
  classical
  induction l with
  | zero =>
    exact (Fintype.card_congr (show Peak 0 ≃ {b : Bool // b = true} from
      Equiv.refl _)).trans (Fintype.card_subtype_eq true)
  | succ l ih =>
    have hc := Fintype.card_congr (peakEquiv l)
    have hcompl : Fintype.card {w : Word l // ¬ IsPeak w} = cap l - root l := by
      rw [Fintype.card_subtype_compl, card_word]
      change cap l - Fintype.card (Peak l) = cap l - root l
      rw [ih]
    simp only [Fintype.card_sum, Fintype.card_prod, ih, card_word, hcompl] at hc
    have h := root_bounds l
    have hs := Nat.sub_add_cancel (Nat.le_of_lt h.2)
    have hs' := Nat.sub_add_cancel (root_sub_le l)
    rw [hc, root_succ]
    nlinarith

end Codes
end Erdos1Counterexample
