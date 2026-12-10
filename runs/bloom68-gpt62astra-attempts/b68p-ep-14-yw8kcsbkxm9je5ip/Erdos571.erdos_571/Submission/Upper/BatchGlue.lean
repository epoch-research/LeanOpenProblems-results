import Submission.Lower.Power

/-! # Clean simultaneous gluing from individual old packings

First reserve the entire skeleton (all sheets and all fixed root names), then
choose one private candidate per attachment per sheet. Separate old amplitudes
suffice: no compatibility at all is assumed between different packings.
-/

namespace Erdos571.Batch

open Finset SimpleGraph

variable {V B K : Type*}

/-- One forbidden vertex spoils at most one of the candidates. -/
theorem avoid_packed {U : Type*} {M : ℕ} (cand : Fin M → U → V)
    (sep : ∀ i j, i ≠ j → ∀ u v, cand i u ≠ cand j v)
    (F : Finset V) (room : F.card < M) : ∃ j, ∀ u, cand j u ∉ F := by
  classical
  by_contra! h
  choose u hu using h
  let hit : Fin M ↪ F := ⟨fun i ↦ ⟨cand i (u i), hu i⟩, fun i j he ↦ by
    by_contra hne
    exact sep i j hne _ _ (congrArg Subtype.val he)⟩
  have := Fintype.card_le_of_embedding hit
  simp only [Fintype.card_fin, Fintype.card_coe] at this
  omega

/-- Embed the disjoint union of blocks over a prescribed skeleton, choosing
one *whole* candidate from each list. `B` includes any further protected
labels, even isolated ones. The budget is independent of the ambient host. -/
theorem reserve_blocks [Fintype B] [Fintype K] (U : K → Type*) [∀ i, Fintype (U i)]
    (base : B ↪ V) {M : ℕ} (cand : ∀ i : K, Fin M → U i ↪ V)
    (sep : ∀ i j l, j ≠ l → ∀ a b, cand i j a ≠ cand i l b)
    (room : Fintype.card B + ∑ i, Fintype.card (U i) < M) :
    ∃ pick : K → Fin M, ∃ f : (B ⊕ (Σ i, U i)) ↪ V,
      (∀ b, f (.inl b) = base b) ∧ ∀ i u, f (.inr ⟨i,u⟩) = cand i (pick i) u := by
  classical
  let PB := univ.image base
  have hB : PB.card ≤ Fintype.card B := card_image_le.trans_eq card_univ
  have build (s : Finset K) : ∃ p : K → Fin M,
      (∀ i ∈ s, ∀ u b, cand i (p i) u ≠ base b) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u v, cand i (p i) u ≠ cand j (p j) v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ⟨0, by omega⟩, by simp, by simp⟩
    | insert i s his ih =>
      obtain ⟨p,hbase,hblocks⟩ := ih
      let old j := univ.image (cand j (p j))
      let F := PB ∪ s.biUnion old
      have hF : F.card < M := calc
        _ ≤ PB.card + (s.biUnion old).card := card_union_le ..
        _ ≤ Fintype.card B + ∑ j ∈ s, (old j).card := Nat.add_le_add hB card_biUnion_le
        _ ≤ Fintype.card B + ∑ j, Fintype.card (U j) := by
          gcongr
          calc ∑ j ∈ s, (old j).card ≤ ∑ j ∈ s, Fintype.card (U j) := by
                 exact sum_le_sum fun j _ ↦ card_image_le.trans_eq card_univ
               _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ < M := room
      obtain ⟨c,hc⟩ := avoid_packed (fun j u ↦ cand i j u) (sep i) F hF
      have hb u b : cand i c u ≠ base b := fun he ↦ hc u (he ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ b)))
      have ho j (hj : j ∈ s) u v : cand i c u ≠ cand j (p j) v := fun he ↦
        hc u (he ▸ mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ (mem_univ v)⟩))
      refine ⟨Function.update p i c, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using hb
        · have hji : j ≠ i := fun he ↦ his (he ▸ hj)
          simpa [hji] using hbase j hj
      · intro j hj l hl hjl u v
        by_cases hji : j = i
        · subst j
          have hl' := (mem_insert.mp hl).resolve_left hjl.symm
          simpa [Ne.symm hjl] using ho l hl' u v
        have hj' := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l; simpa [hji] using (ho j hj' v u).symm
        have hl' := (mem_insert.mp hl).resolve_left hli
        simpa [hji,hli] using hblocks j hj' l hl' hjl u v
  obtain ⟨p,hb,hd⟩ := build univ
  let f : B ⊕ (Σ i, U i) → V := Sum.elim base fun z ↦ cand z.1 (p z.1) z.2
  refine ⟨p, ⟨f,?_⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  rintro (a | ⟨i,u⟩) (b | ⟨j,v⟩) he
  · exact congrArg Sum.inl (base.injective he)
  · exact (hb _ (mem_univ j) _ _ he.symm).elim
  · exact (hb _ (mem_univ i) _ _ he).elim
  · by_cases h : i = j
    · subst j
      obtain rfl := (cand i (p i)).injective he
      rfl
    · exact (hd _ (mem_univ i) _ (mem_univ j) h u v he).elim

open Erdos571.Alg

/-- Ampleness means an actual clean power, at the specified root names. -/
def Ample {A U : Type} (T : SimpleGraph (A ⊕ U)) (G : SimpleGraph V)
    (t : ℕ) (roots : A → V) : Prop :=
  ∃ c : Copy (cleanPower T t) G, ∀ a, c (.inl a) = roots a

/-- Forget unneeded candidates without changing a single root. -/
theorem Ample.mono {A U : Type} {T : SimpleGraph (A ⊕ U)} {G : SimpleGraph V}
    {t s : ℕ} {roots : A → V} (h : Ample T G t roots) (hst : s ≤ t) : Ample T G s roots := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c.comp (power_select T (Fin.castLEEmb hst)), hc⟩

/-- The position of one vertex in a given sheet of a clean power. -/
def sheet {A U : Type} {t : ℕ} (j : Fin t) : A ⊕ U → A ⊕ (Fin t × U) :=
  Sum.map id (Prod.mk j)

/-- An injective total assignment respecting each individual sheet is a
(non-induced) graph copy of the exact clean power, including at `t = 0`. -/
def powerCopyOfSheets {A U : Type} {T : SimpleGraph (A ⊕ U)} {G : SimpleGraph V}
    {t : ℕ} (f : (A ⊕ (Fin t × U)) ↪ V)
    (edges : ∀ j : Fin t, ∀ ⦃x y⦄, T.Adj x y → G.Adj (f (sheet j x)) (f (sheet j y))) :
    Copy (cleanPower T t) G := by
  refine ⟨⟨f,?_⟩,f.injective⟩
  rintro (r | ⟨i,u⟩) (s | ⟨j,v⟩) h
  · exact edges ⟨0,h.1⟩ h.2
  · exact edges j h
  · exact edges i h
  · obtain rfl : i = j := h.1
    exact edges i h.2

/-- Data of the old attached components. The retained skeleton has shared
roles `A` and new private roles `U`. The attachment root map takes values in
*either*: in particular the entrance hub varies with its sheet and can be
used by several distinct old components in that sheet. -/
structure Graft (A U K : Type) where
  Roots : K → Type
  Inside : K → Type
  old : ∀ i, SimpleGraph (Roots i ⊕ Inside i)
  atRoot : ∀ i, Roots i → A ⊕ U

namespace Graft

variable {A U K : Type} (X : Graft A U K)

abbrev Interior := U ⊕ (Σ i, X.Inside i)
abbrev Whole := A ⊕ X.Interior

def basePos : A ⊕ U → X.Whole := Sum.map id Sum.inl

def oldPos (i : K) : X.Roots i ⊕ X.Inside i → X.Whole :=
  Sum.elim (X.basePos ∘ X.atRoot i) (fun u ↦ .inr (.inr ⟨i,u⟩))

/-- Every edge of the target is supplied either by the represented piece or
by one attachment. The actual omitted cut link belongs to the latter, even
when the *original* far hub was borrowed as a new terminal label. -/
def Covers (piece : SimpleGraph (A ⊕ U)) (T : SimpleGraph X.Whole) : Prop :=
  ∀ ⦃x y⦄, T.Adj x y →
    (∃ a b, piece.Adj a b ∧ X.basePos a = x ∧ X.basePos b = y) ∨
    ∃ i a b, (X.old i).Adj a b ∧ X.oldPos i a = x ∧ X.oldPos i b = y

private def regroup {t : ℕ} : (A ⊕ (Fin t × X.Interior)) ↪
    (A ⊕ (Fin t × U)) ⊕ (Σ z : Fin t × K, X.Inside z.2) := by
  let f : (A ⊕ (Fin t × X.Interior)) → _ := fun v ↦ match v with
    | .inl r => Sum.inl (Sum.inl r)
    | .inr (j,.inl u) => Sum.inl (Sum.inr (j,u))
    | .inr (j,.inr ⟨i,u⟩) => Sum.inr (⟨(j,i),u⟩ : Σ z : Fin t × K, X.Inside z.2)
  let g : (A ⊕ (Fin t × U)) ⊕ (Σ z : Fin t × K, X.Inside z.2) → A ⊕ (Fin t × X.Interior)
    | .inl (.inl r) => .inl r
    | .inl (.inr (j,u)) => .inr (j,.inl u)
    | .inr ⟨(j,i),u⟩ => .inr (j,.inr ⟨i,u⟩)
  exact ⟨f, Function.LeftInverse.injective (f := f) (g := g) (by rintro (r | ⟨j,u | ⟨i,u⟩⟩) <;> rfl)⟩

/-- The exact number of skeleton and private positions in all new sheets. -/
def budget [Fintype A] [Fintype U] [Fintype K] [∀ i, Fintype (X.Inside i)] (t : ℕ) :=
  Fintype.card (A ⊕ (Fin t × U)) + ∑ z : Fin t × K, Fintype.card (X.Inside z.2)

theorem budget_eq [Fintype A] [Fintype U] [Fintype K] [∀ i, Fintype (X.Inside i)] (t : ℕ) :
    X.budget t = Fintype.card A + t * Fintype.card X.Interior := by
  classical
  simp [budget, Interior, Fintype.card_sigma, Fintype.sum_prod_type, Nat.mul_add, Nat.add_assoc]
  change (∑ _ : Fin t, ∑ i : K, Fintype.card (X.Inside i)) = _
  simp

/-- Cleanly glue at arbitrarily overlapping interfaces. `base` already
reserves *all* pieces and cap-root names. Only individual old `Ample` is
assumed at each sheet's tuple. The output is `Ample` for the joined graph,
not just a family of homomorphisms or a nonempty fibre. -/
theorem assemble [Fintype A] [Fintype U] [Fintype K] [∀ i, Fintype (X.Inside i)]
    {piece : SimpleGraph (A ⊕ U)} {T : SimpleGraph X.Whole} {G : SimpleGraph V}
    (cover : X.Covers piece T) {t M : ℕ} (base : (A ⊕ (Fin t × U)) ↪ V)
    (draw : ∀ j : Fin t, ∀ ⦃a b⦄, piece.Adj a b → G.Adj (base (sheet j a)) (base (sheet j b)))
    (old : ∀ j : Fin t, ∀ i, Ample (X.old i) G M (fun r ↦ base (sheet j (X.atRoot i r))))
    (room : X.budget t < M) : Ample T G t (fun r ↦ base (.inl r)) := by
  classical
  choose o ho using old
  let cand (z : Fin t × K) (l : Fin M) : X.Inside z.2 ↪ V :=
    ⟨fun a ↦ o z.1 z.2 (.inr (l,a)), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj ((o _ _).injective h))).2⟩
  have sep z (l m : Fin M) (hne : l ≠ m) (a b : X.Inside z.2) : cand z l a ≠ cand z m b := fun he ↦
    hne (Prod.mk.inj (Sum.inr.inj ((o _ _).injective he))).1
  obtain ⟨pick,e,heB,heO⟩ := reserve_blocks (fun z : Fin t × K ↦ X.Inside z.2) base cand sep room
  let f := X.regroup.trans e
  have fb j (a : A ⊕ U) : f (sheet j (X.basePos a)) = base (sheet j a) := by
    cases a <;> exact heB _
  have fo j i (a : X.Roots i ⊕ X.Inside i) :
      f (sheet j (X.oldPos i a)) = o j i (sheet (pick (j,i)) a) := by
    cases a with
    | inl r => exact (fb j (X.atRoot i r)).trans (ho j i r).symm
    | inr u => exact heO (j,i) u
  refine ⟨powerCopyOfSheets f (fun j _ _ had ↦ ?_), fun _ ↦ heB _⟩
  rcases cover had with ⟨a,b,hab,rfl,rfl⟩ | ⟨i,a,b,hab,rfl,rfl⟩
  · rw [fb,fb]; exact draw j hab
  · rw [fo,fo]; exact (o j i).toHom.map_adj ((powerCopy (X.old i) (pick (j,i))).toHom.map_adj hab)

end Graft

end Erdos571.Batch
