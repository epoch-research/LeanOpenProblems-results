import Mathlib

/-! A well-ordered calendar compiles all tests on earlier traces. Each entry has
an (arbitrarily branching) tree code: its immediate children name the earlier
samples whose colors it is testing. -/
namespace E595Trace

universe u v w

private inductive Code (I E : Type u) (B : Type v) (C : Type w) (Z : Type v) : Type (max u v w) where
  | idle
  | test (z : Z) (active : Set E) (whereAt : E → I) (child : E → Code I E B C Z)
    (wanted : E → B → Option C)

private theorem rec_exists {J X : Type u} [LinearOrder J] [WellFoundedLT J]
    (x₀ : X) (F : J → (J → X) → X) :
    ∃ r : J → X, ∀ j, r j = F j (fun k => if k < j then r k else x₀) := by
  classical
  let op := fun (j : J) (prev : (k : J) → k < j → X) =>
    F j (fun k => if hk : k < j then prev k hk else x₀)
  exact ⟨wellFounded_lt.fix op, fun j => WellFounded.fix_eq _ _ _⟩

private inductive Stage (E : Type u) : Type u where
  | mk (s : Set E)

private theorem stable {E : Type u} [LinearOrder (Stage E)]
    (before upto : Stage E → Set E)
    (h₁ : ∀ i, before i ⊆ upto i)
    (h₂ : ∀ i j, i < j → upto i ⊆ before j) :
    ∃ i, before i = upto i := by
  classical
  by_contra! h
  have h' : ∀ i, ∃ e ∈ upto i, e ∉ before i := by
    intro i
    exact Set.not_subset.mp (fun hrev => h i (Set.Subset.antisymm (h₁ i) hrev))
  choose e hu hb using h'
  have hinj : Function.Injective e := by
    intro i j he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hb j (he ▸ h₂ i j hij (hu i))).elim
    · rfl
    · exact (hb i (he ▸ h₂ j i hji (hu j))).elim
  exact Function.cantor_injective (fun s => e (.mk s)) (fun _ _ hEq => Stage.mk.inj (hinj hEq))

/-- Abstract status-branch extraction. A coordinate has either the point digit
or one of the test digits. `hsplit` only requires an edge at the appropriate
first difference. The output relation is symmetric even when `c` is not. -/
theorem extract (B : Type u) (C : Type v) (Z : Type u) [Inhabited C] (src : Z → B) (target : Z → Set B) :
    ∃ (J : Type (max u v)) (_ : LinearOrder J), WellFoundedLT J ∧
      ∀ (A V : Type (max u v)) (pt : A) (ctr : Z → A) (row : (J → A) → B → V)
        (c : V → V → Option C),
        (∀ w v v' n, c w v = some n → c w v' = some n → c v v' ≠ some n) →
        (∀ (x y : J → A) (j : J) (z : Z), (∀ k < j, x k = y k) →
          x j = ctr z → y j = pt → ∀ l ∈ target z,
            ∃ n, c (row x (src z)) (row y l) = some n) →
        ∃ R : B → B → Set C, (∀ b d, R b d = R d b) ∧
        ∀ z, ∃ f : B → C, (∀ l ∈ target z, f l ∉ R (src z) l) ∧
          ∀ l ∈ target z, ∀ v ∈ target z, f l = f v → f l ∈ R l v := by
  classical
  let E := B × B × C
  let I := Stage E
  let T := Code I E B C Z
  obtain ⟨oI, wfI⟩ := exists_wellFoundedLT I
  obtain ⟨oT, wfT⟩ := exists_wellFoundedLT T
  let : LinearOrder I := oI
  let : WellFoundedLT I := wfI
  let : LinearOrder T := oT
  let : WellFoundedLT T := wfT
  let J := Lex (I × T)
  refine ⟨J, inferInstance, inferInstance, ?_⟩
  intro A V pt ctr row c hsafe hsplit
  let F0 := A × Option V
  let base : F0 := (pt,none)
  let ref (loc : E → I) (child : E → T) (e : E) : J := toLex (loc e,child e)
  let check (j : J) (prev : J → F0) (z : Z) (active : Set E)
      (loc : E → I) (child : E → T) (wanted : E → B → Option C) (x : J → A) :=
    (∀ h < j, x h = (prev h).1) ∧ x j = ctr z ∧
    ∀ e ∈ active, ∀ w, (prev (ref loc child e)).2 = some w →
      ∀ l, c w (row x l) = wanted e l
  let step (j : J) (prev : J → F0) : F0 :=
    match (ofLex j).2 with
    | .idle => base
    | .test z active loc child want =>
      if h : ∃ x, check j prev z active loc child want x then
        (pt, some (row h.choose (src z))) else (ctr z, none)
  obtain ⟨r, hr⟩ := rec_exists base step
  let b (j : J) := (r j).1
  let present (e : E) (j : J) : Prop :=
    ∃ w, (r j).2 = some w ∧ c w (row b e.1) = some e.2.2 ∧
      c w (row b e.2.1) = some e.2.2
  let before (i : I) : Set E := {e | ∃ j, (ofLex j).1 < i ∧ present e j}
  let upto (i : I) : Set E := {e | ∃ j, (ofLex j).1 ≤ i ∧ present e j}
  obtain ⟨i, heq⟩ : ∃ i, before i = upto i := by
    apply stable
    · rintro i e ⟨j,hj,h⟩; exact ⟨j,hj.le,h⟩
    · rintro i j hij e ⟨k,hk,h⟩; exact ⟨k,hk.trans_lt hij,h⟩
  let R (d l : B) : Set C := {n | (d,l,n) ∈ before i}
  refine ⟨R, ?_, ?_⟩
  · intro d l
    ext n
    change (∃ j, (ofLex j).1 < i ∧ ∃ w, (r j).2 = some w ∧
      c w (row b d) = some n ∧ c w (row b l) = some n) ↔ _
    constructor
    · rintro ⟨j,hj,w,hw,hd,hl⟩; exact ⟨j,hj,w,hw,hl,hd⟩
    · rintro ⟨j,hj,w,hw,hl,hd⟩; exact ⟨j,hj,w,hw,hd,hl⟩
  intro z
  let defaultJ : J := toLex (i,Code.idle)
  let key (e : E) : J := if h : e ∈ before i then h.choose else defaultJ
  have keySpec (e : E) (h : e ∈ before i) :
      (ofLex (key e)).1 < i ∧ present e (key e) := by
    simpa [key, h] using h.choose_spec
  let loc (e : E) := (ofLex (key e)).1
  let child (e : E) := (ofLex (key e)).2
  let want (e : E) (l : B) : Option C := ((r (key e)).2).bind (fun w => c w (row b l))
  let j : J := toLex (i, Code.test z (before i) loc child want)
  have key_lt (e : E) (h : e ∈ before i) : key e < j :=
    Prod.Lex.left _ _ (keySpec e h).1
  let prev (k : J) := if k < j then r k else base
  let good := check j prev z (before i) loc child want
  have eq0 : r j = if h : ∃ x, good x then (pt,some (row h.choose (src z)))
      else (ctr z,none) := hr j
  have hpref : ∀ k < j, b k = (prev k).1 := by
    intro k hk; simp [b,prev,hk]
  have hre : ∃ x, good x := by
    by_contra h
    rw [dif_neg h] at eq0
    refine h ⟨b,hpref,congrArg Prod.fst eq0,?_⟩
    intro e he w hw l
    change (prev (key e)).2 = some w at hw
    simp only [prev, if_pos (key_lt e he)] at hw
    simp [want,hw]
  rw [dif_pos hre] at eq0
  let x := hre.choose
  have spec : good x := hre.choose_spec
  have hbx : b j = pt := congrArg Prod.fst eq0
  let w := row x (src z)
  have hwj : (r j).2 = some w := congrArg Prod.snd eq0
  have heg (l : B) (hl : l ∈ target z) : ∃ n, c w (row b l) = some n :=
    hsplit x b j z (fun k hk => (spec.1 k hk).trans (hpref k hk).symm) spec.2.1 hbx l hl
  let f (l : B) := if h : l ∈ target z then (heg l h).choose else default
  have hf (l : B) (hl : l ∈ target z) : c w (row b l) = some (f l) := by
    simpa only [f,dif_pos hl] using (heg l hl).choose_spec
  refine ⟨f,?_,?_⟩
  · intro l hl hn
    let e : E := (src z, l, f l)
    have he : e ∈ before i := hn
    obtain ⟨v,hv,hv₁,hv₂⟩ := (keySpec e he).2
    have hv' : (prev (ref loc child e)).2 = some v := by
      change (prev (key e)).2 = some v
      simpa [prev, key_lt e he] using hv
    have hcol := spec.2.2 e he v hv' (src z)
    simp only [want,hv,Option.bind_some] at hcol
    exact hsafe v w (row b l) (f l) (hcol.trans hv₁) hv₂ (hf l hl)
  · intro l hl v hv h
    change (l,v,f l) ∈ before i
    rw [heq]
    exact ⟨j,le_rfl,w,hwj,hf l hl,h ▸ hf v hv⟩

end E595Trace
