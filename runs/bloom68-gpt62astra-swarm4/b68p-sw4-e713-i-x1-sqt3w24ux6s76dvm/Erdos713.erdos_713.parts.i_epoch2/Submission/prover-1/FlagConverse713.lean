import Submission.FlagGraphDefs713

/-! # Copies in high-degree blowups of bases containing `J` or a square -/

namespace FlagGraph713
open Finset SimpleGraph Function

/-- Extend an injective set of old base names by distinct new names, each adjacent to its
prescribed anchor. Only the degrees at the anchors are needed. -/
private theorem add_neighbors {A I V : Type*} [Fintype A] [Fintype I] [Fintype V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (old : A ↪ V) (anchor : I → V)
    (deg : ∀ i, Fintype.card A + Fintype.card I ≤ D.degree (anchor i)) :
    ∃ e : A ⊕ I ↪ V, (∀ a, e (.inl a) = old a) ∧ ∀ i, D.Adj (anchor i) (e (.inr i)) := by
  classical
  let S := univ.map old
  let pool (i : I) := D.neighborFinset (anchor i) \ S
  have sz (i : I) : Fintype.card I ≤ (pool i).card := by
    have h := deg i
    have c : S.card = Fintype.card A := by simp [S]
    have b := le_card_sdiff S (D.neighborFinset (anchor i))
    rw [D.card_neighborFinset_eq_degree, c] at b
    exact (show Fintype.card I ≤ D.degree (anchor i) - Fintype.card A by omega).trans b
  have hall (t : Finset I) : t.card ≤ (t.biUnion pool).card := by
    obtain rfl | ⟨i, hi⟩ := t.eq_empty_or_nonempty
    · simp
    · exact t.card_le_univ.trans ((sz i).trans (card_le_card (subset_biUnion_of_mem pool hi)))
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  have sep (a : A) (i : I) : old a ≠ f i := by
    intro h
    exact (mem_sdiff.mp (hm i)).2 (h ▸ mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  exact ⟨⟨Sum.elim old f, old.injective.sumElim hf sep⟩, fun _ => rfl,
    fun i => (D.mem_neighborFinset _ _).mp (mem_sdiff.mp (hm i)).1⟩

/-- The base names consist of the old point names, guarded lines, private spines,
and a private fresh name on each page. -/
private abbrev Names (A L : Type*) (s : ℕ) := ((A ⊕ L) ⊕ L) ⊕ L × Fin s

private def code {P A L : Type*} {s n : ℕ} (c : P ↪ A × Fin (n+1))
    (half : Fin s ≃ Fin n ⊕ Fin n) :
    GP P L s ⊕ GLine L s → Names A L s × Fin (n+1)
  | .inl (.inl p) => (.inl (.inl (.inl (c p).1)), (c p).2)
  | .inl (.inr (g, none)) => (.inl (.inr g), 0)
  | .inl (.inr (g, some i)) => match half i with
    | .inl _ => (.inr (g, i), 0)
    | .inr j => (.inl (.inr g), j.succ)
  | .inr (.inl g) => (.inl (.inl (.inr g)), 0)
  | .inr (.inr (g, i)) => match half i with
    | .inl j => (.inl (.inl (.inr g)), j.succ)
    | .inr _ => (.inr (g, i), 0)

private theorem code_inj {P A L : Type*} {s n : ℕ} (c : P ↪ A × Fin (n+1))
    (half : Fin s ≃ Fin n ⊕ Fin n) : Injective (code (L := L) c half) := by
  rintro ((p|⟨g,_|i⟩)|g|⟨g,i⟩) ((q|⟨l,_|j⟩)|l|⟨l,j⟩) h
  all_goals try cases hi : half i
  all_goals try cases hj : half j
  all_goals simp_all [code, Prod.ext_iff]
  all_goals first | exact c.injective (Prod.ext h.1 h.2) | grind [half.injective.eq_iff]

/-- Lift any collision-free system of core line names and bounded-multiplicity point names to
an embedding with all guards. The two halves of each book use the nonzero clone indices of
opposite ends of its spine. -/
private theorem complete_books {P A L V : Type*} [Fintype A] [Fintype L] [Fintype V]
    (D : SimpleGraph V) [DecidableRel D.Adj] {N r s : ℕ}
    (deg : ∀ v, ¬ D.IsIsolated v → N ≤ D.degree v)
    (budget : Fintype.card A + 2 * Fintype.card L + Fintype.card (L × Fin s) ≤ N)
    (hr : 0 < r) (hs : s = 2*r-2) (R : P → L → Prop) (total : ∀ l, ∃ p, R p l)
    (old : A ⊕ L ↪ V) (c : P ↪ A × Fin r)
    (inc : ∀ p l, R p l → D.Adj (old (.inl (c p).1)) (old (.inr l))) :
    guarded R s ⊑ blow D r := by
  classical
  cases r with
  | zero => omega
  | succ n =>
    let half : Fin s ≃ Fin n ⊕ Fin n := (finCongr (by omega : s = n+n)).trans finSumFinEquiv.symm
    have d1 (l : L) : Fintype.card (A ⊕ L) + Fintype.card L ≤ D.degree (old (.inr l)) := by
      obtain ⟨p, h⟩ := total l
      exact le_trans (by rw [Fintype.card_sum]; omega : _ ≤ N)
        (deg _ (inc p l h).not_isIsolated_right)
    obtain ⟨sp, keep, edge⟩ := add_neighbors D old (fun l => old (.inr l)) d1
    let anchor (t : L × Fin s) : V := match half t.2 with
      | .inl _ => old (.inr t.1)
      | .inr _ => sp (.inr t.1)
    have d2 (t : L × Fin s) : Fintype.card ((A ⊕ L) ⊕ L) + Fintype.card (L × Fin s) ≤
        D.degree (anchor t) := by
      refine le_trans (by simp only [Fintype.card_sum]; omega : _ ≤ N) (deg _ ?_)
      dsimp only [anchor]; split
      · exact (edge t.1).not_isIsolated_left
      · exact (edge t.1).not_isIsolated_right
    obtain ⟨e, keep', leaf⟩ := add_neighbors D sp anchor d2
    have left {i j} (hi : half i = .inl j) (l : L) :
        D.Adj (old (.inr l)) (e (.inr (l,i))) := by simpa [anchor, hi] using leaf (l,i)
    have right {i j} (hi : half i = .inr j) (l : L) :
        D.Adj (sp (.inr l)) (e (.inr (l,i))) := by simpa [anchor, hi] using leaf (l,i)
    have cross (a : GP P L s) (b : GLine L s) (h : gRel R s a b) :
        D.Adj (e (code c half (.inl a)).1) (e (code c half (.inr b)).1) := by
      rcases a with p|⟨g,_|i⟩ <;> rcases b with l|⟨l,j⟩
      · simpa [code, keep', keep] using inc p l h
      · exact h.elim
      · change g=l at h; subst l
        simpa [code, keep', keep] using (edge g).symm
      · change g=l at h; subst l
        cases hj : half j with
        | inl z => simpa [code, hj, keep', keep] using (edge g).symm
        | inr z => simpa [code, hj, keep'] using right hj g
      · change g=l at h; subst l
        cases hi : half i with
        | inl z => simpa [code, hi, keep', keep] using (left hi g).symm
        | inr z => simpa [code, hi, keep', keep] using (edge g).symm
      · change g=l ∧ i=j at h; rcases h with ⟨rfl,rfl⟩
        cases hi : half i with
        | inl z => simpa [code, hi, keep', keep] using (left hi g).symm
        | inr z => simpa [code, hi, keep'] using right hi g
    refine ⟨⟨⟨fun z => (e (code c half z).1, (code c half z).2), ?_⟩, ?_⟩⟩
    · rintro (a|b) (a'|b') h
      · exact h.elim
      · exact cross a b' h
      · exact (cross a' b h).symm
      · exact h.elim
    · intro i j h
      exact code_inj c half (Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun z : V × Fin (n+1) => z.2) h))

/-- A uniform threshold paying for both rounds of book names and the initial copy. -/
def converseDegree (k : ℕ) : ℕ :=
  15 + 2 * Fintype.card (CL k) + Fintype.card (CL k × Fin (pages k))

private theorem core_total (k : ℕ) (g : CL k) : ∃ p, core k p g := by
  rcases g with s|l|d
  · exact ⟨some s, Or.inl rfl⟩
  · obtain ⟨i, hi⟩ := (by decide : ∀ l : Fin 8, ∃ i : Fin 7, side i l) l
    exact ⟨some (.inr (⟨(i,l), hi⟩, Fin.last k)), rfl, rfl⟩
  · exact ⟨none, trivial⟩

/-- A core line rule is either `inl b` (use the given station `b`) or `inr a` (choose a
fresh neighbor of point name `a`). -/
private def fits {A B : Type*} (S : A → B → Prop) (a : A) : B ⊕ A → Prop
  | .inl b => S a b
  | .inr a' => a = a'

private def route {A B L : Type*} (key : L → B ⊕ A) : A ⊕ L → (A ⊕ B) ⊕ L
  | .inl a => .inl (.inl a)
  | .inr l => match key l with
    | .inl b => .inl (.inr b)
    | .inr _ => .inr l

private theorem route_inj {A B L : Type*} (key : L → B ⊕ A)
    (pin : ∀ g l b, key g = .inl b → key l = .inl b → g = l) : Injective (route key) := by
  rintro (a|g) (a'|l) h
  all_goals try cases hg : key g
  all_goals try cases hl : key l
  all_goals simp_all [route]
  exact pin _ _ _ hg hl

/-- Execute a core placement plan, then complete the private guards. -/
private theorem from_plan (k : ℕ) {A B V : Type*} [Fintype A] [Fintype B] [Fintype V]
    (D : SimpleGraph V) [DecidableRel D.Adj]
    (deg : ∀ v, ¬ D.IsIsolated v → converseDegree k ≤ D.degree v)
    (S : A → B → Prop) (f : A ⊕ B ↪ V)
    (embed : ∀ {a b}, S a b → D.Adj (f (.inl a)) (f (.inr b)))
    (a₀ : A) (support : ∀ a, ∃ b, S a b) (size : Fintype.card A + Fintype.card B ≤ 15)
    (c : CP k ↪ A × Fin (cap k)) (key : CL k → B ⊕ A)
    (pin : ∀ g l b, key g = .inl b → key l = .inl b → g = l)
    (fit : ∀ p g, core k p g → fits S (c p).1 (key g)) : H k ⊑ blow D (cap k) := by
  classical
  let atPoint (g : CL k) := (key g).elim (fun _ => a₀) id
  have d (g : CL k) : Fintype.card (A ⊕ B) + Fintype.card (CL k) ≤
      D.degree (f (.inl (atPoint g))) := by
    obtain ⟨b, h⟩ := support (atPoint g)
    refine le_trans ?_ (deg _ (embed h).not_isIsolated_left)
    rw [Fintype.card_sum, converseDegree]; omega
  obtain ⟨fresh, kept, adj⟩ := add_neighbors D f (fun g => f (.inl (atPoint g))) d
  let old : A ⊕ CL k ↪ V := (⟨route key, route_inj key pin⟩ : _ ↪ _).trans fresh
  refine complete_books (r := cap k) (s := pages k) D deg ?_
    (Fintype.card_pos_iff.mpr ⟨Sum.inl (0 : Fin 7)⟩) rfl
    (core k) (core_total k) old c ?_
  · unfold converseDegree; omega
  · intro p g h
    have hc := fit p g h
    cases hg : key g with
    | inl b =>
      have hb : S (c p).1 b := by simpa [hg, fits] using hc
      simpa [old, route, hg, kept] using embed hb
    | inr a =>
      have ha : (c p).1 = a := by simpa [hg, fits] using hc
      simpa [old, route, hg, kept, ha, atPoint] using adj g

private noncomputable def jColor (k : ℕ) : CP k ↪ Fin 7 × Fin (cap k) where
  toFun
    | none => (0, Fintype.equivFin (Slot k) (.inl 1))
    | some s => (owner s, Fintype.equivFin (Slot k) s)
  inj' := by
    rintro (_|s) (_|t) h
    · rfl
    · obtain rfl := (Fintype.equivFin (Slot k)).injective (congrArg Prod.snd h)
      exact absurd (congrArg Prod.fst h) (by decide : (0 : Fin 7) ≠ 1)
    · obtain rfl := (Fintype.equivFin (Slot k)).injective (congrArg Prod.snd h)
      exact absurd (congrArg Prod.fst h) (by decide : (1 : Fin 7) ≠ 0)
    · exact congrArg some ((Fintype.equivFin (Slot k)).injective (congrArg Prod.snd h))

private def jRule {k : ℕ} : CL k → Fin 8 ⊕ Fin 7
  | .inl s => .inr (owner s)
  | .inr (.inl l) => .inl l
  | .inr (.inr _) => .inr 0

private theorem owner_forward {k : ℕ} {s t : Slot k} (h : forward s t) : owner s = owner t := by
  rcases s with i|⟨e,j⟩ <;> rcases t with l|⟨f,b⟩
  · exact h.elim
  · exact h.1
  · exact h.elim
  · exact congrArg (fun u : Inc => u.val.1) h.1

private theorem j_fit {k : ℕ} (p : CP k) (g : CL k) (h : core k p g) :
    fits side (jColor k p).1 (jRule g) := by
  rcases p with _|s <;> rcases g with t|l|d
  · exact h.elim
  · exact h.elim
  · rfl
  · rcases h with rfl|h|h
    · rfl
    · exact owner_forward h
    · exact (owner_forward h).symm
  · rcases s with i|⟨e,j⟩
    · exact h.elim
    · change side e.val.1 l
      exact h.1 ▸ e.property
  · rcases s with i|⟨e,j⟩
    · exact h
    · exact h.elim

private theorem from_J {V : Type*} [Fintype V] (k : ℕ) (D : SimpleGraph V) [DecidableRel D.Adj]
    (deg : ∀ v, ¬ D.IsIsolated v → converseDegree k ≤ D.degree v) (f : J.Copy D) :
    H k ⊑ blow D (cap k) := by
  refine from_plan k D deg side f.toEmbedding (fun {a b} h => f.toHom.map_adj
    (show J.Adj (.inl a) (.inr b) from h)) 0 (by decide) (by decide) (jColor k) jRule ?_ j_fit
  rintro (s|l|d) (t|m|e) b h h' <;> simp_all [jRule]

/-- Take the two even cycle vertices as point names, and the two odd ones as hinge lines. -/
private def squareMap : Fin 2 ⊕ Fin 2 ↪ Fin 4 where
  toFun := Sum.elim (fun i => if i=0 then 0 else 2) (fun i => if i=0 then 1 else 3)
  inj' := by decide

private noncomputable def squareColor (k : ℕ) : CP k ↪ Fin 2 × Fin (cap k) where
  toFun
    | none => (1, Fintype.equivFin (Slot k) (.inl 0))
    | some s => (0, Fintype.equivFin (Slot k) s)
  inj' := by
    rintro (_|s) (_|t) h
    · rfl
    · exact absurd (congrArg Prod.fst h) (by decide : (1 : Fin 2) ≠ 0)
    · exact absurd (congrArg Prod.fst h) (by decide : (0 : Fin 2) ≠ 1)
    · exact congrArg some ((Fintype.equivFin (Slot k)).injective (congrArg Prod.snd h))

private def squareRule {k : ℕ} : CL k → Fin 2 ⊕ Fin 2
  | .inl _ | .inr (.inl _) => .inr 0
  | .inr (.inr d) => .inl d

private theorem from_square {V : Type*} [Fintype V] (k : ℕ) (D : SimpleGraph V)
    [DecidableRel D.Adj] (deg : ∀ v, ¬ D.IsIsolated v → converseDegree k ≤ D.degree v)
    (f : (cycleGraph 4).Copy D) : H k ⊑ blow D (cap k) := by
  refine from_plan k D deg (fun _ _ => True) (squareMap.trans f.toEmbedding) ?_ 0
    (fun _ => ⟨0, trivial⟩) (by decide) (squareColor k) squareRule ?_ ?_
  · have edges : ∀ a b, (cycleGraph 4).Adj (squareMap (.inl a)) (squareMap (.inr b)) := by decide
    intro a b _; exact f.toHom.map_adj (edges a b)
  · rintro (s|l|d) (t|m|e) b h h' <;> simp_all [squareRule]
  · rintro (_|s) (t|l|d) h
    · exact h.elim
    · exact h.elim
    · trivial
    · rfl
    · rfl
    · trivial

/-- The exact-capacity converse, with an explicit degree threshold. Isolated base vertices
are harmless, since all neighbors are chosen at vertices already incident with an edge. -/
theorem contained_blow_of_nonisolated_degree {V : Type*} [Fintype V] (k : ℕ) (D : SimpleGraph V)
    [DecidableRel D.Adj] (deg : ∀ v, ¬ D.IsIsolated v → converseDegree k ≤ D.degree v)
    (h : J ⊑ D ∨ cycleGraph 4 ⊑ D) : H k ⊑ blow D (cap k) := by
  rcases h with hJ|h4
  · exact from_J k D deg hJ.some
  · exact from_square k D deg h4.some

universe u

/-- A single degree threshold works for every finite base, even with arbitrary isolates. -/
theorem exists_degree_converse_nonisolated (k : ℕ) : ∃ N_H : ℕ,
    ∀ {V : Type u} [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.IsIsolated v → N_H ≤ D.degree v) →
      (J ⊑ D ∨ cycleGraph 4 ⊑ D) → H k ⊑ blow D (cap k) :=
  ⟨converseDegree k, fun D => contained_blow_of_nonisolated_degree k D⟩

/-- High minimum degree turns either ordinary pattern into a copy of `H k` in the blowup. -/
theorem exists_degree_converse (k : ℕ) : ∃ N_H : ℕ,
    ∀ {V : Type u} [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj],
      (∀ v, N_H ≤ D.degree v) →
      (J ⊑ D ∨ cycleGraph 4 ⊑ D) → H k ⊑ blow D (cap k) := by
  refine ⟨converseDegree k, ?_⟩
  intro V _ D _ deg
  exact contained_blow_of_nonisolated_degree k D (fun v _ => deg v)

end FlagGraph713
