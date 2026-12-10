import Submission.Frame

namespace E571
open Finset SimpleGraph
open scoped Classical

private abbrev Usable {V : Type} {j : ℕ} (G : SimpleGraph V) (e : V × V)
    (S : Finset V) (p : Word V j) : Prop :=
  WalkWord G p ∧ Function.Injective p ∧ p 0 = e.1 ∧ p (Fin.last j) = e.2 ∧
    ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S

private abbrev Rich {V : Type} (G : SimpleGraph V) (j M : ℕ) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ S : Finset V, S.card ≤ M → ∃ p : Word V j, Usable G (x,y) S p

/-- Trade one unit of avoidance budget for one extra edge and swap endpoint layers.
The penultimate vertex is fresh for `S`; forbidding the last vertex on the shorter
path makes the longer path injective, even when the layers overlap. -/
private theorem extendRich {V : Type} {G : SimpleGraph V} {j M : ℕ} {X Y Z : Finset V}
    (hxz : Disjoint X Z) (deg : ∀ z ∈ Z, M+1 ≤ (Y.filter (G.Adj z)).card)
    (rich : Rich G j (M+1) X Y) : Rich G (j+1) M X Z := by
  classical
  intro x hx z hz S hS
  obtain ⟨y, hy, hyS⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (Y.filter (G.Adj z)).card by have := deg z hz; omega)
  obtain ⟨hyY, hzy⟩ := mem_filter.mp hy
  obtain ⟨p, hw, hinj, hstart, hstop, hav⟩ := rich x hx y hyY (insert z S)
    ((card_insert_le z S).trans (Nat.add_le_add_right hS 1))
  change p 0 = x at hstart
  change p (Fin.last j) = y at hstop
  have hxne : x ≠ z := by
    rintro rfl
    exact disjoint_left.mp hxz hx hz
  have hfresh : z ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0
      subst i
      exact hxne (hstart.symm.trans hi)
    by_cases hlt : i.val < j
    · exact hav i (Nat.pos_of_ne_zero h0) hlt (by simp [hi])
    · rw [Fin.eq_last_of_not_lt hlt, hstop] at hi
      exact hzy.ne hi.symm
  refine ⟨(Fin.snoc p z : Word V (j+1)), ?_, Fin.snoc_injective_of_injective hinj hfresh,
    ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [hstop] using hzy.symm
    | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hw i
  · simpa only [Fin.snoc_apply_zero] using hstart
  · exact Fin.snoc_last ..
  · intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      intro hi _
      rw [Fin.snoc_castSucc]
      by_cases hlt : i.val < j
      · exact fun h => hav i hi hlt (mem_insert_of_mem h)
      · simpa only [Fin.eq_last_of_not_lt hlt, hstop] using hyS

private abbrev Separate {V : Type} {k : ℕ} (p q : Word V k) : Prop :=
  ∀ i l : Fin (k+1), 0 < i.val → i.val < k → 0 < l.val → l.val < k → p i ≠ q l

private theorem separate_symm {V : Type} {k : ℕ} {p q : Word V k} (h : Separate p q) :
    Separate q p := fun i l hi hik hl hlk => (h l i hl hlk hi hik).symm

/-- Assign a path to every edge. Reserve all vertices of a chosen path before
recursing; only interiors of later paths have to avoid the reserve. -/
private theorem packRoutes {V : Type} (G : SimpleGraph V) {k M : ℕ}
    (E : Finset (V × V)) (B : Finset V) (budget : B.card + E.card*(k+1) ≤ M)
    (paths : ∀ e ∈ E, ∀ S : Finset V, S.card ≤ M → ∃ p : Word V k, Usable G e S p) :
    ∃ r : V × V → Word V k, (∀ e ∈ E, Usable G e B (r e)) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Separate (r e) (r f) := by
  classical
  induction E using Finset.induction_on generalizing B with
  | empty => exact ⟨fun e _ => e.1, by simp, by simp⟩
  | @insert e E he ih =>
    obtain ⟨p, hp⟩ := paths e (mem_insert_self ..) B (by omega)
    let T := B ∪ univ.image p
    have hc : T.card + E.card*(k+1) ≤ M := by
      have h : (univ.image p).card ≤ k+1 := by
        simpa using (card_image_le (s := univ) (f := p))
      have hu := card_union_le B (univ.image p)
      dsimp only [T]
      rw [card_insert_of_notMem he, Nat.add_mul, Nat.one_mul] at budget
      omega
    obtain ⟨r, hr, hs⟩ := ih T hc (fun g hg => paths g (mem_insert_of_mem hg))
    have hne {g : V × V} (hg : g ∈ E) : g ≠ e := fun h => he (h ▸ hg)
    have hsep (g : V × V) (hg : g ∈ E) : Separate p (r g) := by
      intro i l _ _ hl hlk heq
      apply (hr g hg).2.2.2.2 l hl hlk
      apply mem_union_right
      rw [← heq]
      exact mem_image_of_mem p (mem_univ i)
    refine ⟨Function.update r e p, ?_, ?_⟩
    · intro g hg
      rcases mem_insert.mp hg with h | hg
      · subst g
        simpa only [Function.update_self] using hp
      · rw [Function.update_of_ne (hne hg)]
        obtain ⟨hw, hi, h0, hl, ha⟩ := hr g hg
        exact ⟨hw, hi, h0, hl, fun i h₁ h₂ hm => ha i h₁ h₂ (mem_union_left _ hm)⟩
    · intro f hf g hg hfg
      rcases mem_insert.mp hf with h | hf
      · subst f
        have hg' := (mem_insert.mp hg).resolve_left hfg.symm
        simpa only [Function.update_self, Function.update_of_ne (hne hg')] using hsep g hg'
      · rcases mem_insert.mp hg with h | hg
        · subst g
          simpa only [Function.update_self, Function.update_of_ne (hne hf)] using
            separate_symm (hsep f hf)
        · simpa only [Function.update_of_ne (hne hf), Function.update_of_ne (hne hg)] using
            hs f hf g hg hfg

private abbrev CanWeave (j k t : ℕ) : Prop :=
  ∃ M : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (X Y Z : Finset V) (w : V),
    X.card = t → Y.Nonempty → Z.Nonempty → (∀ x ∈ X, G.Adj w x) →
    Disjoint (insert w X) (Y ∪ Z) → (∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card) →
    (∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card) → Rich G j M X Y → Full G k t

/-- At the target length, take a right anchor with `t` neighbors and pack the
complete product of the two branch sets. -/
private theorem atLength (k t : ℕ) : CanWeave k k t := by
  classical
  let M := 2*t + 2 + t*t*(k+1)
  refine ⟨M, ?_⟩
  intro V _ G X Y Z w hX _ hZ hstar hd _ hdeg rich
  obtain ⟨b, hb⟩ := hZ
  have htM : t ≤ M := by dsimp [M]; omega
  obtain ⟨R, hsub, hRcard⟩ := exists_subset_card_eq (htM.trans (hdeg b hb))
  have hR {v : V} (hv : v ∈ R) : v ∈ Y ∧ G.Adj b v := mem_filter.mp (hsub hv)
  have hbout : b ∉ insert w X := fun h => disjoint_left.mp hd h (mem_union_right _ hb)
  have hab : w ≠ b := by rintro rfl; exact hbout (mem_insert_self ..)
  have hdis : Disjoint X R := disjoint_left.mpr fun _ hx hr =>
    disjoint_left.mp hd (mem_insert_of_mem hx) (mem_union_left _ (hR hr).1)
  have hwout : w ∉ X ∪ R := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (hstar w h).ne rfl
    · exact disjoint_left.mp hd (mem_insert_self ..) (mem_union_left _ (hR h).1)
  have hbout' : b ∉ X ∪ R := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hbout (mem_insert_of_mem h)
    · exact (hR h).2.ne rfl
  let B := insert w (insert b (X ∪ R))
  have budget : B.card + (X ×ˢ R).card*(k+1) ≤ M := by
    have hu := card_union_le X R
    have h₁ := card_insert_le b (X ∪ R)
    have h₂ := card_insert_le w (insert b (X ∪ R))
    dsimp only [B, M]
    rw [card_product, hX, hRcard]
    omega
  obtain ⟨r, hr, hsep⟩ := packRoutes G (X ×ˢ R) B budget (by
    intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp he
    exact rich e.1 hx e.2 (hR hy).1)
  let F : Frame G k := {
    left := X
    right := R
    a := w
    b := b
    ab := hab
    disj := hdis
    aout := hwout
    bout := hbout'
    starL := hstar
    starR := fun _ hy => (hR hy).2
    edges := X ×ˢ R
    ends := fun _ he => mem_product.mp he
    route := fun e => r e.val
    walk := fun e => (hr e.val e.property).1
    start := fun e => (hr e.val e.property).2.2.1
    stop := fun e => (hr e.val e.property).2.2.2.1
    outside := fun e => (hr e.val e.property).2.2.2.2
    distinct := by
      intro e f i l hi hik hl hlk hij
      by_cases h : e = f
      · subst f
        exact ⟨rfl, (hr e.val e.property).2.1 hij⟩
      · have h' : e.val ≠ f.val := fun heq => h (Subtype.ext heq)
        exact False.elim (hsep e.val e.property f.val f.property h' i l hi hik hl hlk hij) }
  exact ⟨F, hX.ge, hRcard.ge, rfl⟩

private theorem weaveLengths (j n t : ℕ) : CanWeave j (j+n) t := by
  induction n generalizing j with
  | zero => exact atLength j t
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih (j+1)
    refine ⟨M+1, ?_⟩
    intro V _ G X Y Z w hX hY hZ hstar hd hdY hdZ rich
    have hxz : Disjoint X Z := disjoint_left.mpr fun _ hx hz =>
      disjoint_left.mp hd (mem_insert_of_mem hx) (mem_union_right _ hz)
    have hswap : Disjoint (insert w X) (Z ∪ Y) := by rwa [union_comm]
    rw [show j + n.succ = j+1+n by omega]
    exact hM G X Z Y w hX hZ hY hstar hswap
      (fun z hz => (Nat.le_succ M).trans (hdZ z hz))
      (fun y hy => (Nat.le_succ M).trans (hdY y hy)) (extendRich hxz hdZ rich)

-- The public interface restricts j and t, though the packing argument only needs j ≤ k.
set_option linter.unusedVariables false in
theorem weave {k j t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (ht : 0 < t) :
    ∃ M : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (X Y Z : Finset V) (w : V),
      X.card = t → Y.Nonempty → Z.Nonempty → (∀ x ∈ X, G.Adj w x) →
      Disjoint (insert w X) (Y ∪ Z) → (∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card) →
      (∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card) →
      (∀ x ∈ X, ∀ y ∈ Y, ∀ S : Finset V, S.card ≤ M → ∃ p : Word V j,
        WalkWord G p ∧ Function.Injective p ∧ p 0 = x ∧ p (Fin.last j) = y ∧
        ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S) → Full G k t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact weaveLengths j n t

end E571
