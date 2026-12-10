import Submission.PathCountingAvoidance

/-! Supports, reversal, concatenation, and greedy fresh paths in a minimum-degree core. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset
attribute [local instance] Classical.propDecidable

namespace OrderedPath

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {j : ℕ}

def support (p : OrderedPath G j) : Finset V := univ.image p

def interiorSet (p : OrderedPath G j) : Finset V := univ.image p.interior

@[simp] theorem mem_support (p : OrderedPath G j) (v : V) : v ∈ p.support ↔ ∃ i, p i = v := by
  simp [support]

@[simp] theorem mem_interiorSet (p : OrderedPath G j) (v : V) :
    v ∈ p.interiorSet ↔ ∃ i, p.interior i = v := by simp [interiorSet]

@[simp] theorem card_support (p : OrderedPath G j) : p.support.card = j + 1 := by
  simp [support, card_image_of_injective _ p.injective]

theorem interior_injective (p : OrderedPath G j) : Function.Injective p.interior := by
  intro i i' hh
  have hv := congrArg Fin.val (p.injective hh)
  apply Fin.ext
  dsimp [interior] at hv
  omega

@[simp] theorem card_interiorSet (p : OrderedPath G j) : p.interiorSet.card = j - 1 := by
  simp [interiorSet, card_image_of_injective _ p.interior_injective]

def reverse (p : OrderedPath G j) : OrderedPath G j :=
  ⟨fun i => p i.rev, p.injective.comp Fin.rev_injective,
    fun i => by simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.adj i.rev).symm⟩

@[simp] theorem reverse_apply (p : OrderedPath G j) (i : Fin (j + 1)) :
    p.reverse i = p i.rev := rfl

@[simp] theorem first_reverse (p : OrderedPath G j) : p.reverse.first = p.last := by
  simp [first, last, reverse]

@[simp] theorem last_reverse (p : OrderedPath G j) : p.reverse.last = p.first := by
  simp [first, last, reverse]

@[simp] theorem support_reverse (p : OrderedPath G j) : p.reverse.support = p.support := by
  ext v
  simp only [mem_support, reverse_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩⟩

/-- Extend a simple path by one fresh neighbour of its final vertex. -/
def extend (p : OrderedPath G j) (v : V) (hadj : G.Adj p.last v)
    (hv : v ∉ p.support) : OrderedPath G (j + 1) :=
  ⟨Fin.lastCases v p, (by
    intro i i' hh
    induction i using Fin.lastCases <;> induction i' using Fin.lastCases
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hh
      exact False.elim (hv ((mem_support _ _).mpr ⟨_, hh.symm⟩))
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hh
      exact False.elim (hv ((mem_support _ _).mpr ⟨_, hh⟩))
    · simp only [Fin.lastCases_castSucc] at hh
      exact congrArg Fin.castSucc (p.injective hh)), (by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [last] using hadj
    | cast i => simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using p.adj i)⟩

@[simp] theorem extend_castSucc (p : OrderedPath G j) (v : V) (hadj : G.Adj p.last v)
    (hv : v ∉ p.support) (i : Fin (j + 1)) : p.extend v hadj hv i.castSucc = p i :=
  by simp [extend]

@[simp] theorem last_extend (p : OrderedPath G j) (v : V) (hadj : G.Adj p.last v)
    (hv : v ∉ p.support) : (p.extend v hadj hv).last = v := by simp [last, extend]

@[simp] theorem first_extend (p : OrderedPath G j) (v : V) (hadj : G.Adj p.last v)
    (hv : v ∉ p.support) : (p.extend v hadj hv).first = p.first := by
  change Fin.lastCases (motive := fun _ => V) v p ((0 : Fin (j + 1)).castSucc) = _
  rw [Fin.lastCases_castSucc]
  rfl

@[simp] theorem support_extend (p : OrderedPath G j) (v : V) (hadj : G.Adj p.last v)
    (hv : v ∉ p.support) : (p.extend v hadj hv).support = insert v p.support := by
  ext w
  simp only [mem_support, mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (by simpa [last, extend] using hi.symm)
    | cast i => exact Or.inr ⟨i, by simpa using hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨Fin.last _, by simp [extend]⟩
    · exact ⟨i.castSucc, by simpa using hi⟩

/-- Joining paths whose only common vertex is the joining endpoint. -/
def append {a b : ℕ} (p : OrderedPath G a) (q : OrderedPath G b)
    (hjoin : p.last = q.first)
    (hdisj : ∀ i l, p i = q l → i.val = a ∧ l.val = 0) : OrderedPath G (a + b) := by
  let f : Fin (a + b + 1) → V := fun i =>
    if h : i.val < a then p ⟨i.val, by omega⟩ else q ⟨i.val - a, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i i' hh
    by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
    · simp only [f, dif_pos hi, dif_pos hi'] at hh
      apply Fin.ext
      exact congrArg (fun x : Fin (a + 1) => x.val) (p.injective hh)
    · simp only [f, dif_pos hi, dif_neg hi'] at hh
      have hh' := (hdisj _ _ hh).1
      dsimp at hh'
      omega
    · simp only [f, dif_neg hi, dif_pos hi'] at hh
      have hh' := (hdisj _ _ hh.symm).1
      dsimp at hh'
      omega
    · simp only [f, dif_neg hi, dif_neg hi'] at hh
      have hh' := congrArg Fin.val (q.injective hh)
      apply Fin.ext
      dsimp at hh'
      omega
  · intro i
    by_cases hi : i.val + 1 < a
    · have hi₀ : i.val < a := by omega
      simpa [f, hi, hi₀] using p.adj ⟨i.val, hi₀⟩
    · by_cases hi₀ : i.val < a
      · have he : i.val + 1 = a := by omega
        have hp := p.adj ⟨i.val, hi₀⟩
        have hp' : G.Adj (p ⟨i.val, by omega⟩) p.last := by
          simpa [last, Fin.last, he] using hp
        rw [hjoin] at hp'
        simpa [f, hi, hi₀, he, first] using hp'
      · have hb : i.val - a < b := by omega
        have he : i.val + 1 - a = i.val - a + 1 := by omega
        simpa [f, hi, hi₀, he] using q.adj ⟨i.val - a, hb⟩

@[simp] theorem append_apply {a b : ℕ} (p : OrderedPath G a) (q : OrderedPath G b)
    (hjoin : p.last = q.first)
    (hdisj : ∀ i l, p i = q l → i.val = a ∧ l.val = 0) (i : Fin (a + b + 1)) :
    p.append q hjoin hdisj i =
      if h : i.val < a then p ⟨i.val, by omega⟩ else q ⟨i.val - a, by omega⟩ := rfl

@[simp] theorem first_append {a b : ℕ} (p : OrderedPath G a) (q : OrderedPath G b)
    (hjoin : p.last = q.first)
    (hdisj : ∀ i l, p i = q l → i.val = a ∧ l.val = 0) (ha : 0 < a) :
    (p.append q hjoin hdisj).first = p.first := by simp [first, ha]

@[simp] theorem last_append {a b : ℕ} (p : OrderedPath G a) (q : OrderedPath G b)
    (hjoin : p.last = q.first)
    (hdisj : ∀ i l, p i = q l → i.val = a ∧ l.val = 0) :
    (p.append q hjoin hdisj).last = q.last := by
  simp [last, Fin.last, show ¬a + b < a by omega]

theorem append_interior_avoids {a b : ℕ} (p : OrderedPath G a) (q : OrderedPath G b)
    (hjoin : p.last = q.first)
    (hdisj : ∀ i l, p i = q l → i.val = a ∧ l.val = 0) (F : Finset V)
    (hp : ∀ i, p.interior i ∉ F) (hq : ∀ i : Fin (b + 1), i.val < b → q i ∉ F) :
    ∀ i, (p.append q hjoin hdisj).interior i ∉ F := by
  intro i
  dsimp only [interior]
  rw [append_apply]
  split_ifs with hi
  · change i.val + 1 < a at hi
    exact hp ⟨i.val, by omega⟩
  · change ¬ i.val + 1 < a at hi
    exact hq ⟨i.val + 1 - a, by omega⟩ (by change i.val + 1 - a < b; omega)

/-- The usual disjoint-support criterion for concatenation, in a form suitable
for the forbidden-interior selection lemma. -/
theorem disjoint_for_append {a b : ℕ} (p : OrderedPath G a) (q : OrderedPath G b)
    (hjoin : p.last = q.first) (hfirst : p.first ∉ q.support)
    (hint : ∀ i, p.interior i ∉ q.support) :
    ∀ i l, p i = q l → i.val = a ∧ l.val = 0 := by
  intro i l hh
  have hi : i.val = a := by
    by_contra hi
    by_cases hi₀ : i.val = 0
    · have he : i = 0 := Fin.ext hi₀
      apply hfirst
      exact (mem_support _ _).mpr ⟨l, by simpa [first, he] using hh.symm⟩
    · have he : (⟨(i.val - 1) + 1, by omega⟩ : Fin (a + 1)) = i := by
        apply Fin.ext; dsimp; omega
      apply hint ⟨i.val - 1, by omega⟩
      exact (mem_support _ _).mpr ⟨l, by simpa only [interior, he] using hh.symm⟩
  refine ⟨hi, ?_⟩
  have he : i = Fin.last a := Fin.ext hi
  have hh' : q l = q 0 := by
    calc
      q l = p (Fin.last a) := by simpa only [he] using hh.symm
      _ = q 0 := hjoin
  exact congrArg Fin.val (q.injective hh')

end OrderedPath

/-- The colour reached after `l` edges. -/
def toggleColor (l : ℕ) (b : Bool) : Bool := if l % 2 = 0 then b else !b

@[simp] theorem toggleColor_twice (l : ℕ) (b : Bool) :
    toggleColor l (toggleColor l b) = b := by
  unfold toggleColor
  split_ifs <;> simp

@[simp] theorem toggleColor_zero (b : Bool) : toggleColor 0 b = b := rfl

theorem toggleColor_succ (l : ℕ) (b : Bool) : toggleColor (l + 1) b = !(toggleColor l b) := by
  have hl : l % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : l % 2 = 0
  · have hh : (l + 1) % 2 ≠ 0 := by omega
    simp [toggleColor, h, hh]
  · have hh : (l + 1) % 2 = 0 := by omega
    simp [toggleColor, h, hh]

/-- The host colour of a path's endpoint is fixed by its length. -/
theorem path_color_last {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : Turan.ProperBoolColor G c) (l : ℕ) (p : OrderedPath G l) :
    c p.last = toggleColor l (c p.first) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hcol := hc p.last_edge
    have he : c p.last = !(c p.init.last) := by
      cases h₁ : c p.last <;> cases h₂ : c p.init.last <;> simp_all
    rw [he, ih p.init, OrderedPath.first_prefix, toggleColor_succ]

/-- A bounded forbidden set can be avoided greedily inside an actual core.
All vertices of the new path lie in `C`; only its initial vertex may lie in `F`. -/
theorem exists_fresh_path_in_core {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C F : Finset V) (l : ℕ)
    (hdeg : ∀ v ∈ C, F.card + l < (C.filter (G.Adj v)).card)
    (b : V) (hb : b ∈ C) :
    ∃ p : OrderedPath G l, p.first = b ∧ p.support ⊆ C ∧
      ∀ i : Fin (l + 1), 0 < i.val → p i ∉ F := by
  induction l with
  | zero =>
    refine ⟨⟨fun _ => b, (fun i j _ => by apply Fin.ext; omega), (fun i => Fin.elim0 i)⟩,
      rfl, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, rfl⟩ := (OrderedPath.mem_support _ _).mp hv
      exact hb
    · intro i hi
      omega
  | succ l ih =>
    obtain ⟨p, hpb, hpC, hpF⟩ := ih (by intro v hv; exact lt_of_le_of_lt (by omega) (hdeg v hv))
    have hlast : p.last ∈ C := hpC ((OrderedPath.mem_support _ _).mpr ⟨Fin.last _, rfl⟩)
    have hc : (F ∪ p.support).card < (C.filter (G.Adj p.last)).card := by
      calc
        (F ∪ p.support).card ≤ F.card + p.support.card := card_union_le _ _
        _ = F.card + (l + 1) := by rw [OrderedPath.card_support]
        _ < (C.filter (G.Adj p.last)).card := hdeg p.last hlast
    obtain ⟨v, hv, hvF⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hvC := (mem_filter.mp hv).1
    have hadj := (mem_filter.mp hv).2
    have hvnot : v ∉ p.support := fun hh => hvF (mem_union_right _ hh)
    have hvF' : v ∉ F := fun hh => hvF (mem_union_left _ hh)
    refine ⟨p.extend v hadj hvnot, by simpa using hpb, ?_, ?_⟩
    · rw [OrderedPath.support_extend]
      exact insert_subset_iff.mpr ⟨hvC, hpC⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        change (p.extend v hadj hvnot).last ∉ F
        simpa only [OrderedPath.last_extend] using hvF'
      | cast i => simpa using hpF i hi

end Turan.PathCounting
