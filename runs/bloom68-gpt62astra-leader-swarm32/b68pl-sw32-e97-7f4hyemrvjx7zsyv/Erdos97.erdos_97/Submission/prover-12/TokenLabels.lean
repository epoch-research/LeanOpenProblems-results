import FormalConjecturesUtil

/-! A finite set of six-stage assignments of nineteen tokens. -/

namespace TokenLabels

abbrev Token := Fin 19
abbrev Color := Fin 6

def fiber (σ : Token → Color) (c : Color) : Finset Token :=
  Finset.univ.filter (fun i => σ i = c)

@[simp] lemma mem_fiber {σ : Token → Color} {c : Color} {i : Token} :
    i ∈ fiber σ c ↔ σ i = c := by simp [fiber]

abbrev Label := {p : Color × (Token → Color) // ∀ c : Color,
  (fiber p.2 c).card = if c = p.1 then 4 else 3}

abbrev assign (x : Label) : Token → Color := x.1.2
abbrev act (x : Label) : Color := x.1.1

def next (c : Color) : Color := c + 1
lemma next_ne (c : Color) : next c ≠ c := by fin_cases c <;> decide

lemma card_fiber (x : Label) (c : Color) :
    (fiber (assign x) c).card = if c = act x then 4 else 3 := x.2 c

@[simp] lemma card_act (x : Label) : (fiber (assign x) (act x)).card = 4 := by
  rw [card_fiber, if_pos rfl]

def initialAssignment (i : Token) : Color := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩

def initial : Label := ⟨(0, initialAssignment), by decide⟩
instance : Nonempty Label := ⟨initial⟩

lemma label_ext {x y : Label} (h : assign x = assign y) : x = y := by
  have hc : act x = act y := by
    by_contra hn
    have hy := card_fiber y (act x)
    rw [← h, card_act, if_neg hn] at hy
    contradiction
  exact Subtype.ext (Prod.ext hc h)

noncomputable def moveTokenEquiv (x : Label) : Fin 4 ≃ ↥(fiber (assign x) (act x)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_act])).symm

noncomputable def moveToken (x : Label) (k : Fin 4) : Token := moveTokenEquiv x k

@[simp] lemma assign_moveToken (x : Label) (k : Fin 4) : assign x (moveToken x k) = act x :=
  mem_fiber.mp (moveTokenEquiv x k).2

lemma moveToken_injective (x : Label) : Function.Injective (moveToken x) := by
  intro k l h
  exact (moveTokenEquiv x).injective (Subtype.ext h)

lemma update_valid (x : Label) (i : Token) (hi : assign x i = act x) (c : Color) :
    (fiber (Function.update (assign x) i (next (act x))) c).card =
      if c = next (act x) then 4 else 3 := by
  classical
  by_cases hn : c = next (act x)
  · subst c
    have hf : fiber (Function.update (assign x) i (next (act x))) (next (act x)) =
        insert i (fiber (assign x) (next (act x))) := by
      ext j
      by_cases h : j = i <;> simp [h]
    rw [hf, Finset.card_insert_of_notMem (by simpa [hi] using (next_ne (act x)).symm)]
    simp [card_fiber, next_ne]
  · by_cases ho : c = act x
    · subst c
      have hf : fiber (Function.update (assign x) i (next (act x))) (act x) =
          (fiber (assign x) (act x)).erase i := by
        ext j
        by_cases h : j = i <;> simp [h, next_ne]
      rw [hf, Finset.card_erase_of_mem (mem_fiber.mpr hi), card_act]
      simp [hn]
    · have hf : fiber (Function.update (assign x) i (next (act x))) c = fiber (assign x) c := by
        ext j
        by_cases h : j = i <;> simp [h, Ne.symm hn, Ne.symm ho, hi]
      simp [hf, card_fiber, hn, ho]

noncomputable def move (x : Label) (k : Fin 4) : Label :=
  ⟨(next (act x), Function.update (assign x) (moveToken x k) (next (act x))),
    update_valid x _ (assign_moveToken _ _)⟩

@[simp] lemma act_move (x : Label) (k : Fin 4) : act (move x k) = next (act x) := rfl
@[simp] lemma assign_move (x : Label) (k : Fin 4) : assign (move x k) =
    Function.update (assign x) (moveToken x k) (next (act x)) := rfl

lemma move_injective (x : Label) : Function.Injective (move x) := by
  intro k l h
  by_contra hn
  have hne := (moveToken_injective x).ne hn
  have hh := congrFun (congrArg assign h) (moveToken x k)
  simp [hne, next_ne] at hh

/-- The token in one of the six stages corresponding to the first half of its excursion. -/
def pos (c : Color) : Bool := c == 1 || c == 2 || c == 3

def half (x : Label) : Finset Token := Finset.univ.filter fun i => pos (assign x i)

lemma card_half (x : Label) : (half x).card = if pos (act x) then 10 else 9 := by
  have hf : half x = fiber (assign x) 1 ∪ fiber (assign x) 2 ∪ fiber (assign x) 3 := by
    ext i
    simp [half, pos, or_assoc]
  have hd (c d : Color) (hcd : c ≠ d) : Disjoint (fiber (assign x) c) (fiber (assign x) d) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hd
    exact hcd ((mem_fiber.mp hi).symm.trans (mem_fiber.mp hd))
  rw [hf, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd _ _ (by decide), hd _ _ (by decide)⟩), Finset.card_union_of_disjoint (hd _ _ (by decide))]
  simp only [card_fiber]
  generalize act x = c
  fin_cases c <;> decide

lemma half_ne_of_pos_ne {x y : Label} (h : pos (act x) ≠ pos (act y)) : half x ≠ half y := by
  intro h'
  have H := congrArg Finset.card h'
  rw [card_half, card_half] at H
  cases hx : pos (act x) <;> cases hy : pos (act y) <;> simp_all

/-- Fine flags, indexed in the order U, V, W, X. -/
def marked (c : Color) (t : Fin 4) : Bool :=
  (t == 0 && (c == 2 || c == 3)) || (t == 1 && c == 3) ||
    (t == 2 && c == 4) || (t == 3 && (c == 4 || c == 5))

def flag (x : Label) : Finset (Token × Fin 4) :=
  Finset.univ.filter (fun q => marked (assign x q.1) q.2)

lemma color_ext (c d : Color) (hp : pos c = pos d) (hf : ∀ t, marked c t = marked d t) : c = d := by
  have H : ∀ c d : Color, pos c = pos d → (∀ t, marked c t = marked d t) → c = d := by decide
  exact H c d hp hf

lemma half_flag_injective {x y : Label} (h : half x = half y) (f : flag x = flag y) : x = y := by
  apply label_ext
  funext j
  apply color_ext
  · have H : j ∈ half x ↔ j ∈ half y := by rw [h]
    simpa [half] using H
  · intro t
    have H : (j,t) ∈ flag x ↔ (j,t) ∈ flag y := by rw [f]
    simpa [flag] using H

open scoped BigOperators in
lemma prod_move {M : Type*} [CommMonoid M] (W : Token → Color → M) (x : Label) (k : Fin 4) (g : M)
    (hm : W (moveToken x k) (next (act x)) = W (moveToken x k) (act x) * g) :
    (∏ j, W j (assign (move x k) j)) = (∏ j, W j (assign x j)) * g := by
  classical
  let j := moveToken x k
  have hj : j ∈ (Finset.univ : Finset Token) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
  have h : ∀ t ∈ (Finset.univ.erase j), W t (assign (move x k) t) = W t (assign x t) := by
    intro t ht
    simp [j, Finset.ne_of_mem_erase ht]
  rw [Finset.prod_congr rfl h]
  simp [j,hm]
  ac_rfl

end TokenLabels
