import FormalConjecturesUtil

/-!
# An end-homogeneous comb with prescribed split labels

On a set of binary branches, every pair coloring has a comb whose first differences
carry all the labels of a prescribed well-order, in order. Its path agrees with
every later exit in the colors seen from each earlier exit.
-/

namespace Erdos595.Base

universe u
open Set Cardinal Order
noncomputable section

/-- Well-founded recursion for local requirements on a chain. -/
private theorem makeChain {I A : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty A]
    (R : A → A → Prop) (Q : (i : I) → ((j : I) → j < i → A) → A → Prop)
    (step : ∀ (i : I) (F : (j : I) → j < i → A),
       (∀ (j k : I) (hj : j < i) (hk : k < i), j < k → R (F j hj) (F k hk)) →
       ∃ x, (∀ j hj, R (F j hj) x) ∧ Q i F x) :
    ∃ f : I → A, (∀ i j, i < j → R (f i) (f j)) ∧
      ∀ i, Q i (fun j _ => f j) (f i) := by
  classical
  let S (i : I) (F : (j : I) → j < i → A) (x : A) := (∀ j hj, R (F j hj) x) ∧ Q i F x
  let g (i : I) (F : (j : I) → j < i → A) :=
    if h : ∃ x, S i F x then h.choose else Classical.choice inferInstance
  let f : I → A := wellFounded_lt.fix g
  have good (i : I) : S i (fun j _ => f j) (f i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hex : ∃ x, S i (fun j _ => f j) x :=
        step i _ (fun j k _ hk hjk => (ih k hk).1 j hjk)
      have eq : f i = g i (fun j _ => f j) := WellFounded.fix_eq _ _ _
      rw [eq]
      simpa only [g, dif_pos hex] using hex.choose_spec
  exact ⟨f, fun i j hij => (good j).1 i hij, fun i => (good i).2⟩

private structure Prefix (L : Type u) where
  len : L
  bit : L → Bool

private def Ext {L : Type u} [LinearOrder L] (p q : Prefix L) :=
  p.len ≤ q.len ∧ ∀ a < p.len, q.bit a = p.bit a

private def Fits {L : Type u} [LinearOrder L] (p : Prefix L) (z : L → Bool) :=
  ∀ a < p.len, z a = p.bit a

private theorem ext_refl {L : Type u} [LinearOrder L] (p : Prefix L) : Ext p p :=
  ⟨le_rfl, fun _ _ => rfl⟩

private theorem ext_trans {L : Type u} [LinearOrder L] {p q r : Prefix L}
    (h : Ext p q) (k : Ext q r) : Ext p r :=
  ⟨h.1.trans k.1, fun a ha => (k.2 a (ha.trans_le h.1)).trans (h.2 a ha)⟩

private theorem fits_of_ext {L : Type u} [LinearOrder L] {p q : Prefix L} {z : L → Bool}
    (h : Ext p q) (k : Fits q z) : Fits p z :=
  fun a ha => (k a (ha.trans_le h.1)).trans (h.2 a ha)

/-- Join a chain of prefixes whenever its lengths have an upper bound. -/
private theorem prefix_bound {A L : Type u} [LinearOrder L] (p : A → Prefix L)
    (cmp : ∀ i j, Ext (p i) (p j) ∨ Ext (p j) (p i)) (b : L)
    (hb : ∀ i, (p i).len ≤ b) : ∃ q : Prefix L, ∀ i, Ext (p i) q := by
  classical
  let v (a : L) := if h : ∃ i, a < (p i).len then (p h.choose).bit a else false
  refine ⟨⟨b,v⟩, fun i => ⟨hb i, fun a ha => ?_⟩⟩
  have h : ∃ j, a < (p j).len := ⟨i, ha⟩
  change v a = (p i).bit a
  rw [show v a = (p h.choose).bit a from dif_pos h]
  rcases cmp i h.choose with h' | h'
  · exact h'.2 a ha
  · exact (h'.2 a h.choose_spec).symm

private theorem ext_cmp {I L : Type u} [LinearOrder I] [LinearOrder L] (f : I → Prefix L)
    (hf : ∀ i j, i < j → Ext (f i) (f j)) (i j : I) : Ext (f i) (f j) ∨ Ext (f j) (f i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl (hf i j h)
  · exact Or.inl (ext_refl _)
  · exact Or.inr (hf j i h)

private def Upper (L : Type u) [LinearOrder L] (κ : Cardinal.{u}) :=
  ∀ (A : Type u), #A ≤ κ → ∀ f : A → L, ∃ b : L, ∀ a, f a < b

private def DenseAt {L : Type u} [LinearOrder L] (p : Prefix L) (A : Set (L → Bool)) :=
  ∀ q : Prefix L, Ext p q → ∃ z ∈ A, Fits q z

private def Decided {L : Type u} [LinearOrder L] (p : Prefix L) (A : Set (L → Bool)) :=
  (∀ z ∈ A, ¬ Fits p z) ∨ DenseAt p A

private theorem decided_ext {L : Type u} [LinearOrder L] {p q : Prefix L} {A : Set (L → Bool)}
    (h : Ext p q) : Decided p A → Decided q A := by
  rintro (no | yes)
  · exact Or.inl (fun z hz hq => no z hz (fits_of_ext h hq))
  · exact Or.inr (fun r hr => yes r (ext_trans h hr))

private theorem decide_one {L : Type u} [LinearOrder L] (p : Prefix L) (A : Set (L → Bool)) :
    ∃ q, Ext p q ∧ Decided q A := by
  classical
  by_cases h : DenseAt p A
  · exact ⟨p, ext_refl _, Or.inr h⟩
  simp only [DenseAt, not_forall, not_exists, not_and] at h
  obtain ⟨q, hpq, hq⟩ := h
  exact ⟨q, hpq, Or.inl hq⟩

private theorem chain_bound {I L : Type u} [LinearOrder I] [LinearOrder L] {κ : Cardinal.{u}}
    (hκ : Upper L κ) (hI : #I ≤ κ) (g : I → Prefix L)
    (hg : ∀ i j, i < j → Ext (g i) (g j)) : ∃ q, ∀ i, Ext (g i) q := by
  obtain ⟨b, hb⟩ := hκ I hI (fun j => (g j).len)
  exact prefix_bound g (ext_cmp g hg) b (fun j => (hb j).le)

private theorem chain_bound_above {I L : Type u} [LinearOrder I] [LinearOrder L] {κ : Cardinal.{u}}
    (hκ : Upper L κ) (hI : #I ≤ κ) (p : Prefix L) (g : I → {q // Ext p q})
    (hg : ∀ i j, i < j → Ext (g i).1 (g j).1) : ∃ q, Ext p q ∧ ∀ i, Ext (g i).1 q := by
  obtain ⟨q, hq⟩ := chain_bound hκ hI (fun i => (g i).1) hg
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨p, ext_refl _, fun i => isEmptyElim i⟩
  | inr h => exact ⟨q, ext_trans (g h.some).2 (hq h.some), hq⟩

/-- Simultaneously decide a small family of cells: each is absent or dense on the final cone. -/
private theorem decide_all {K L : Type u} [LinearOrder L] {κ : Cardinal.{u}} (hκ : Upper L κ)
    (p : Prefix L) (A : K → Set (L → Bool)) (hK : #K ≤ κ) :
    ∃ q, Ext p q ∧ ∀ k, Decided q (A k) := by
  classical
  let : LinearOrder K := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT K := ⟨WellOrderingRel.isWellOrder.wf⟩
  let : Nonempty {q // Ext p q} := ⟨p, ext_refl p⟩
  obtain ⟨f, hchain, hdec⟩ := makeChain (fun (a b : {q // Ext p q}) => Ext a.1 b.1)
    (fun (i : K) _ q => Decided q.1 (A i)) (by
      intro i F hF
      obtain ⟨q, hpq, hq⟩ := chain_bound_above hκ ((mk_subtype_le (· < i)).trans hK) p
        (fun j : {k // k < i} => F j.1 j.2) (fun j k hjk => hF j.1 k.1 j.2 k.2 hjk)
      obtain ⟨q', hqq', hd⟩ := decide_one q (A i)
      exact ⟨⟨q', ext_trans hpq hqq'⟩, fun j hj => ext_trans (hq ⟨j,hj⟩) hqq', hd⟩)
  obtain ⟨q, hpq, hq⟩ := chain_bound_above hκ hK p f hchain
  exact ⟨q, hpq, fun k => decided_ext (hq k) (hdec k)⟩

/-- A code contains a color vector and one code per earlier exit. -/
private abbrev Code (J C : Type u) := List J → J → C

private def child {J C : Type u} (k : Code J C) (j : J) : Code J C := fun p => k (j :: p)

private structure Row (J C L : Type u) where
  slot : L
  right : Prefix L
  pool : Code J C → L → Bool

private def Cell {J C L : Type u} [LT J] (c : (L → Bool) → (L → Bool) → C) (i : J)
    (F : (j : J) → j < i → Row J C L) (k : Code J C) : Set (L → Bool) :=
  {z | ∀ j hj, c ((F j hj).pool (child k j)) z = k [] j}

private structure Stat {J C L : Type u} [LinearOrder J] [LinearOrder L]
    (lab : L → J) (c : (L → Bool) → (L → Bool) → C) (i : J)
    (F : (j : J) → j < i → Row J C L) (v : Row J C L) : Prop where
  slot_lt : v.slot < v.right.len
  label : lab v.slot = i
  later : ∀ j hj, (F j hj).right.len ≤ v.slot
  rightBit : v.right.bit v.slot = true
  leftBit : ∀ k, v.pool k v.slot = false
  earlier : ∀ k a, a < v.slot → v.pool k a = v.right.bit a
  matched : ∀ k z, Fits v.right z → z ∈ Cell c i F k → v.pool k ∈ Cell c i F k

private theorem choose_rows {J C L : Type u} [LinearOrder J] [WellFoundedLT J]
    [LinearOrder L] [Nonempty L] {κ : Cardinal.{u}} (hκ : Upper L κ)
    (hJ : #J ≤ κ) (hK : #(Code J C) ≤ κ) (lab : L → J)
    (repeatLab : ∀ (a : L) (j : J), ∃ t, a < t ∧ lab t = j)
    (c : (L → Bool) → (L → Bool) → C) :
    ∃ f : J → Row J C L, (∀ i j, i < j → Ext (f i).right (f j).right) ∧
      ∀ i, Stat lab c i (fun j _ => f j) (f i) := by
  classical
  let l0 := Classical.choice (inferInstance : Nonempty L)
  let : Nonempty (Row J C L) := ⟨l0, ⟨l0,fun _ => false⟩, fun _ _ => false⟩
  apply makeChain (fun (x y : Row J C L) => Ext x.right y.right) (Stat lab c)
  intro i F hF
  obtain ⟨p, hp⟩ := chain_bound hκ ((mk_subtype_le (· < i)).trans hJ)
    (fun j : {k // k < i} => (F j.1 j.2).right) (fun j k hjk => hF j.1 k.1 j.2 k.2 hjk)
  obtain ⟨r, hpr, hdec⟩ := decide_all hκ p (Cell c i F) hK
  obtain ⟨s, hrs, hsi⟩ := repeatLab r.len i
  obtain ⟨t, hst, _⟩ := repeatLab s i
  let cone (v : Bool) : Prefix L := ⟨t, fun a => if a = s then v else r.bit a⟩
  have hcone (v : Bool) : Ext r (cone v) :=
    ⟨(hrs.trans hst).le, fun a ha => if_neg (ha.trans hrs).ne⟩
  let P (k : Code J C) := if h : ∃ z ∈ Cell c i F k, Fits (cone false) z then h.choose
                          else (cone false).bit
  have hP k : Fits (cone false) (P k) := by
    unfold P
    split_ifs with hx
    · exact hx.choose_spec.2
    · exact fun _ _ => rfl
  refine ⟨⟨s, cone true, P⟩, (fun j hj => ext_trans (hp ⟨j,hj⟩) (ext_trans hpr (hcone true))),
    hst, hsi, (fun j hj => (hp ⟨j,hj⟩).1.trans (hpr.1.trans hrs.le)), ?_, ?_, ?_, ?_⟩
  · simp [cone]
  · intro k
    simpa [cone] using hP k s hst
  · intro k a ha
    simpa only [cone, if_neg ha.ne] using hP k a (ha.trans hst)
  · intro k z hz hc
    have he : ∃ y ∈ Cell c i F k, Fits (cone false) y := by
      rcases hdec k with hno | hdense
      · exact (hno z hc (fits_of_ext (hcone true) hz)).elim
      · exact hdense _ (hcone false)
    simpa only [P, dif_pos he] using he.choose_spec.1

/-- Select the candidates after the right path is known, then earlier selected exits
are included among the coordinates of every later one. -/
private theorem select_rows {J C L : Type u} [LinearOrder J] [WellFoundedLT J]
    [LinearOrder L] [Nonempty C]
    (lab : L → J) (c : (L → Bool) → (L → Bool) → C) (f : J → Row J C L)
    (hf : ∀ i, Stat lab c i (fun j _ => f j) (f i)) (z : L → Bool)
    (hz : ∀ j, Fits (f j).right z) :
    ∃ (x : J → L → Bool) (l : J → L), StrictMono l ∧
      (∀ j, lab (l j) = j ∧ (∀ a < l j, x j a = z a) ∧ x j (l j) = false ∧ z (l j) = true) ∧
      (∀ i j, i < j → c (x i) (x j) = c (x i) z) := by
  classical
  let d := Classical.choice (inferInstance : Nonempty C)
  let recipe (i : J) (F : (j : J) → j < i → Code J C) : Code J C
    | [] => fun j => if h : j < i then c ((f j).pool (F j h)) z else d
    | j :: p => if h : j < i then F j h p else fun _ => d
  let u : J → Code J C := wellFounded_lt.fix recipe
  have hu (i : J) : u i = recipe i (fun j _ => u j) := WellFounded.fix_eq _ _ _
  have hchild (i j : J) (hj : j < i) : child (u i) j = u j := by
    rw [hu i]
    funext p
    simp only [child, recipe, dif_pos hj]
  have hval (i j : J) (hj : j < i) : u i [] j = c ((f j).pool (u j)) z := by
    rw [hu i]
    exact dif_pos hj
  have hcell (i : J) : z ∈ Cell c i (fun j _ => f j) (u i) := by
    intro j hj
    rw [hchild i j hj, hval i j hj]
  refine ⟨fun i => (f i).pool (u i), fun i => (f i).slot,
    (fun i j hij => (hf i).slot_lt.trans_le ((hf j).later i hij)), ?_, ?_⟩
  · intro i
    exact ⟨(hf i).label, fun a ha => ((hf i).earlier (u i) a ha).trans
      (hz i a (ha.trans (hf i).slot_lt)).symm, (hf i).leftBit (u i),
      (hz i _ (hf i).slot_lt).trans (hf i).rightBit⟩
  · intro i j hij
    have h := (hf j).matched (u j) z (hz j) (hcell j) i hij
    rwa [hchild j i hij, hval j i hij] at h

/-- Clocks of large enough cofinality. -/
private theorem clock_upper (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) : Upper (succ κ).ord.ToType κ := by
  classical
  intro A hA f
  have hnot : ¬ IsCofinal (range f) := by
    intro h
    have hle := (Order.cof_le h).trans (mk_range_le.trans hA)
    rw [Ordinal.cof_toType, (isRegular_succ hκ).cof_ord] at hle
    exact (lt_succ κ).not_ge hle
  obtain ⟨t, ht⟩ := not_isCofinal_iff.mp hnot
  exact ⟨t, fun a => ht _ (mem_range_self a)⟩

/-- Every pair coloring of the branches admits an end-homogeneous sequence of exits
at increasing levels carrying the prescribed successive labels. -/
theorem exists_base (J C : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [Nonempty C] :
    ∃ (L : Type u) (_ : LinearOrder L) (lab : L → J),
      ∀ c : (L → Bool) → (L → Bool) → C,
        ∃ (z : L → Bool) (x : J → L → Bool) (l : J → L), StrictMono l ∧
          (∀ j, lab (l j) = j ∧ (∀ a < l j, x j a = z a) ∧ x j (l j) = false ∧ z (l j) = true) ∧
          (∀ i j, i < j → c (x i) (x j) = c (x i) z) := by
  classical
  let κ := max (ℵ₀ : Cardinal.{u}) (max #J #(Code J C))
  have hJ : #J ≤ κ := (le_max_left ..).trans (le_max_right ..)
  have hK : #(Code J C) ≤ κ := (le_max_right ..).trans (le_max_right ..)
  let T := (succ κ).ord.ToType
  have hT : Upper T κ := clock_upper _ (le_max_left ..)
  let L := T ×ₗ J
  let lab (l : L) := (ofLex l).2
  let j0 : J := Classical.choice inferInstance
  have hL : Upper L κ := by
    intro A hA f
    obtain ⟨t, ht⟩ := hT A hA (fun a => (ofLex (f a)).1)
    exact ⟨toLex (t,j0), fun a => Prod.Lex.lt_iff.mpr (Or.inl (ht a))⟩
  have labRep (a : L) (j : J) : ∃ t, a < t ∧ lab t = j := by
    obtain ⟨k, hk⟩ := hT J hJ (fun _ => (ofLex a).1)
    exact ⟨toLex (k,j), Prod.Lex.lt_iff.mpr (Or.inl (hk j)), rfl⟩
  let : Nonempty L := by
    obtain ⟨s, _⟩ := hL (ULift.{u} Empty) (by simp) (fun e => e.down.elim)
    exact ⟨s⟩
  refine ⟨L, inferInstance, lab, fun c => ?_⟩
  obtain ⟨f, hchain, hstat⟩ := choose_rows hL hJ hK lab labRep c
  obtain ⟨p, hp⟩ := chain_bound hL hJ (fun i => (f i).right) hchain
  exact ⟨p.bit, select_rows lab c f hstat p.bit (fun j => (hp j).2)⟩

end
end Erdos595.Base
