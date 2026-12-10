import Mathlib

/-! Stopped-prefix reflection: the finite counting step, independent of graphs.
A pair (i,o) is the clockwise word a i b o, with the two fixed endpoint labels omitted.
Neither monotonicity of branch predicates nor any conditional independence is assumed.
-/
namespace ES548IntervalReflection
variable {α : Type*}

structure First (P : List α → Prop) (w : List α) : Prop where
  ok : P w
  minimal : ∀ {x : List α}, x <+: w → P x → x = w

lemma firstExists (P : List α → Prop) {i : List α} (h : P i) :
    ∃ p s, p ++ s = i ∧ First P p := by
  classical
  have he : ∃ n : ℕ, ∃ w : List α, w <+: i ∧ P w ∧ w.length = n :=
    ⟨_, i, ⟨[], by simp⟩, h, rfl⟩
  obtain ⟨p, hp, hP, hlen⟩ := Nat.find_spec he
  obtain ⟨s, hs⟩ := hp
  refine ⟨p, s, hs, hP, ?_⟩
  intro x hx hxP
  apply hx.eq_of_length
  apply Nat.le_antisymm hx.length_le
  rw [hlen]
  exact Nat.find_min' he ⟨_, hx.trans ⟨_,hs⟩, hxP, rfl⟩

lemma undoPrefix {P : List α → Prop} {p₁ p₂ o₁ o₂ : List α}
    (h₁ : First P p₁) (h₂ : First P p₂)
    (he : o₁ ++ p₁.reverse = o₂ ++ p₂.reverse) : p₁ = p₂ ∧ o₁ = o₂ := by
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_reverse] at hr
  have hpf : p₁ <+: p₂ ++ o₂.reverse := hr ▸ List.prefix_append p₁ o₁.reverse
  have hqf := List.prefix_append p₂ o₂.reverse
  have eq : p₁ = p₂ := (List.prefix_or_prefix_of_prefix hpf hqf).elim
    (fun h => h₂.minimal h h₁.ok) (fun h => (h₁.minimal h h₂.ok).symm)
  subst p₂
  exact ⟨rfl,List.append_cancel_right he⟩

/-- Counts the states in which *no* prefix/suffix split works, pay for two one-sided failures.
`closed` holds for the set of all cyclic orders seen from any fixed dart, since the two
words before/after the endpoint are repartitioned without losing or duplicating any letter. -/
theorem splitCount (Ω : Finset (List α × List α)) (P Q : List α → Prop)
    (closed : ∀ p s o, (p ++ s, o) ∈ Ω → (s, o ++ p.reverse) ∈ Ω) :
    haveI := Classical.propDecidable
    (Ω.filter (fun z => ¬∃ p s, p ++ s = z.1 ∧ P p ∧ Q s)).card ≤
      (Ω.filter (fun z => ¬P z.1)).card + (Ω.filter (fun z => ¬Q z.1)).card := by
  classical
  let B := Ω.filter (fun z => ¬∃ p s, p ++ s = z.1 ∧ P p ∧ Q s)
  let D := B.filter (fun z => P z.1)
  let E := Ω.filter (fun z => ¬Q z.1)
  have dspec (x : D) : x.1 ∈ Ω ∧ (¬∃ p s, p ++ s = x.1.1 ∧ P p ∧ Q s) ∧ P x.1.1 := by
    simpa only [D,B,Finset.mem_filter, and_assoc] using x.2
  -- Stop at the first prefix passing the left test. Move it, in reverse,
  -- to the end of the exterior word. It can be recovered by scanning backward.
  have hx (x : D) := firstExists P (dspec x).2.2
  choose p s hsplit hfirst using hx
  let f (x : D) : E := ⟨(s x,x.1.2 ++ (p x).reverse), by
    apply Finset.mem_filter.mpr
    constructor
    · apply closed; rw [hsplit]; exact (dspec x).1
    · intro hQ
      exact (dspec x).2.1 ⟨_,_,hsplit x,(hfirst x).ok,hQ⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    have hs : s x = s y := congrArg Prod.fst he'
    have her : x.1.2 ++ (p x).reverse = y.1.2 ++ (p y).reverse := congrArg Prod.snd he'
    obtain ⟨hp,ho⟩ := undoPrefix (hfirst x) (hfirst y) her
    apply Subtype.ext
    apply Prod.ext _ ho
    rw [←hsplit x, ←hsplit y,hp,hs]
  have boundD : D.card ≤ E.card := Finset.card_le_card_of_injective hf
  have boundN : (B.filter (fun z => ¬P z.1)).card ≤ (Ω.filter (fun z => ¬P z.1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have heq := Finset.card_filter_add_card_filter_not (s := B) (fun z => P z.1)
  change D.card + _ = B.card at heq
  have main : B.card ≤ (Ω.filter (fun z => ¬P z.1)).card + E.card := by omega
  convert main using 1 <;> congr 4

variable [DecidableEq α]

/-- With two distinct fixed labels removed from a cyclic order, the remaining word is a
permutation of `U` split into the open interior and the open exterior. -/
def wordStates (U : List α) : Finset (List α × List α) :=
  (U.permutations.flatMap fun l => (List.range (l.length+1)).map
    (fun j => (l.take j, l.drop j))).toFinset

lemma mem_wordStates {i o U : List α} : (i,o) ∈ wordStates U ↔ (i++o).Perm U := by
  simp only [wordStates,List.mem_toFinset,List.mem_flatMap,List.mem_permutations,
    List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨l,hperm,j,-,hi,ho⟩
    subst i; subst o; simpa only [List.take_append_drop] using hperm
  · intro he
    exact ⟨_,he, i.length, by simp, List.take_left,List.drop_left⟩

omit [DecidableEq α] in
theorem wordSplit (U : List α) (P Q : List α → Prop) :
    haveI := Classical.propDecidable
    ((wordStates U).filter (fun z => ¬∃ p s, p ++ s = z.1 ∧ P p ∧ Q s)).card ≤
      ((wordStates U).filter (fun z => ¬P z.1)).card +
      ((wordStates U).filter (fun z => ¬Q z.1)).card := by
  classical
  apply splitCount
  intro p s o h
  apply mem_wordStates.mpr
  have h₁ : ((s++o)++p.reverse).Perm ((s++o)++p) := (List.reverse_perm p).append_left _
  have h₂ : ((s++o)++p).Perm (p++(s++o)) := List.perm_append_comm
  have h₃ := mem_wordStates.mp h
  simp only [List.append_assoc] at h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃

end ES548IntervalReflection
