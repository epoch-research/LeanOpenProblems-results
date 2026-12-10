import FormalConjecturesUtil

/-!
# Anchored subdivisions of arbitrary lengths and greedy path-family lifting

All declarations below have been kernel-checked against the supplied project.
Only propext, Classical.choice and Quot.sound occur in their axiom dependencies.
The file does not assume any extremal-number bound or any conjecture.
-/

open Function Finset SimpleGraph
open scoped Fin.NatCast

namespace Erdos571.AnchoredPaths

variable {A B V : Type*}

abbrev Edge (F : SimpleGraph (A ⊕ B)) :=
  {e : A × B // F.Adj (.inl e.1) (.inr e.2)}

/-- There are k internal vertices per replaced edge: the path length is k+1. -/
abbrev Vertex (F : SimpleGraph (A ⊕ B)) (k : ℕ) :=
  (A ⊕ B) ⊕ (Bool ⊕ (Edge F × Fin k))

def step (F : SimpleGraph (A ⊕ B)) (k : ℕ) : Vertex F k → Vertex F k → Prop
  | .inl (.inl _), .inr (.inl false) => True
  | .inl (.inr _), .inr (.inl true) => True
  | .inl (.inl a), .inl (.inr b) => k = 0 ∧ F.Adj (.inl a) (.inr b)
  | .inl (.inl a), .inr (.inr (e, i)) => a = e.val.1 ∧ i.val = 0
  | .inr (.inr (e, i)), .inl (.inr b) => b = e.val.2 ∧ i.val + 1 = k
  | .inr (.inr (e, i)), .inr (.inr (d, j)) => e = d ∧ i.val + 1 = j.val
  | _, _ => False

def graph (F : SimpleGraph (A ⊕ B)) (k : ℕ) : SimpleGraph (Vertex F k) :=
  SimpleGraph.fromRel (step F k)

def color (F : SimpleGraph (A ⊕ B)) (k : ℕ) : Vertex F k → Fin 2
  | .inl (.inl _) => 0
  | .inl (.inr _) => (k + 1 : ℕ)
  | .inr (.inl false) => 1
  | .inr (.inl true) => (k + 2 : ℕ)
  | .inr (.inr (_, i)) => (i.val + 1 : ℕ)

private theorem consecutive_colors_ne (n : ℕ) :
    (n : Fin 2) ≠ ((n + 1 : ℕ) : Fin 2) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natCast] at hv
  omega

theorem color_ne_of_step (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    {u v : Vertex F k} (h : step F k u v) : color F k u ≠ color F k v := by
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals try { exact False.elim h }
  · obtain ⟨rfl, _⟩ := h
    simp [color]
  · cases s <;> simp_all [step, color]
  · obtain ⟨_, hj⟩ := h
    simp [color, hj]
  · cases s
    · exact False.elim h
    · exact consecutive_colors_ne (k + 1)
  · obtain ⟨_, hi⟩ := h
    simp [color, hi]
  · obtain ⟨rfl, hij⟩ := h
    simp [color, hij]

theorem isBipartite (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    (graph F k).IsBipartite := by
  refine ⟨⟨color F k, ?_⟩⟩
  intro u v h
  rcases h.2 with h | h
  · exact color_ne_of_step F k h
  · exact (color_ne_of_step F k h).symm

def liftMap (F : SimpleGraph (A ⊕ B)) (k : ℕ) (f : (A ⊕ B) ↪ V)
    (m : (Edge F × Fin k) ↪ V) (x y : V) : Vertex F k → V :=
  Sum.elim f (Sum.elim (fun r : Bool => cond r y x) m)

theorem liftMap_injective (F : SimpleGraph (A ⊕ B)) (k : ℕ) (f : (A ⊕ B) ↪ V)
    (m : (Edge F × Fin k) ↪ V) (x y : V) (hxy : x ≠ y)
    (h_old_mid : ∀ v e, f v ≠ m e)
    (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_mid_anchor : ∀ e, m e ≠ x ∧ m e ≠ y) :
    Injective (liftMap F k f m x y) := by
  change Injective (Sum.elim f (Sum.elim (fun r : Bool => cond r y x) m))
  refine Sum.elim_injective.mpr ⟨f.injective, ?_, ?_⟩
  · refine Sum.elim_injective.mpr ⟨?_, m.injective, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all
    · intro a e
      cases a
      · exact (h_mid_anchor e).1.symm
      · exact (h_mid_anchor e).2.symm
  · intro a b
    cases b with
    | inl b =>
      cases b
      · exact (h_old_anchor a).1
      · exact (h_old_anchor a).2
    | inr e => exact h_old_mid a e

theorem liftMap_step (F : SimpleGraph (A ⊕ B)) (k : ℕ) (G : SimpleGraph V)
    (f : (A ⊕ B) ↪ V) (m : (Edge F × Fin k) ↪ V) (x y : V)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (h_direct : k = 0 → ∀ a b, F.Adj (.inl a) (.inr b) →
      G.Adj (f (.inl a)) (f (.inr b)))
    (h_start : ∀ (e : Edge F) (i : Fin k), i.val = 0 →
      G.Adj (f (.inl e.val.1)) (m (e, i)))
    (h_end : ∀ (e : Edge F) (i : Fin k), i.val + 1 = k →
      G.Adj (m (e, i)) (f (.inr e.val.2)))
    (h_inner : ∀ (e : Edge F) (i j : Fin k), i.val + 1 = j.val →
      G.Adj (m (e, i)) (m (e, j)))
    {u v : Vertex F k} (h : step F k u v) :
    G.Adj (liftMap F k f m x y u) (liftMap F k f m x y v) := by
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨g, j⟩)
  all_goals try { exact False.elim h }
  · exact h_direct h.1 a d h.2
  · cases s
    · exact h_left a
    · exact False.elim h
  · obtain ⟨rfl, hj⟩ := h
    exact h_start g j hj
  · cases s
    · exact False.elim h
    · exact h_right b
  · obtain ⟨rfl, hi⟩ := h
    exact h_end e i hi
  · obtain ⟨rfl, hij⟩ := h
    exact h_inner e i j hij

def copy (F : SimpleGraph (A ⊕ B)) (k : ℕ) (G : SimpleGraph V)
    (f : (A ⊕ B) ↪ V) (m : (Edge F × Fin k) ↪ V) (x y : V)
    (hxy : x ≠ y)
    (h_old_mid : ∀ v e, f v ≠ m e)
    (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_mid_anchor : ∀ e, m e ≠ x ∧ m e ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (h_direct : k = 0 → ∀ a b, F.Adj (.inl a) (.inr b) →
      G.Adj (f (.inl a)) (f (.inr b)))
    (h_start : ∀ (e : Edge F) (i : Fin k), i.val = 0 →
      G.Adj (f (.inl e.val.1)) (m (e, i)))
    (h_end : ∀ (e : Edge F) (i : Fin k), i.val + 1 = k →
      G.Adj (m (e, i)) (f (.inr e.val.2)))
    (h_inner : ∀ (e : Edge F) (i j : Fin k), i.val + 1 = j.val →
      G.Adj (m (e, i)) (m (e, j))) :
    SimpleGraph.Copy (graph F k) G where
  toHom :=
    { toFun := liftMap F k f m x y
      map_rel' := by
        intro u v h
        rcases h.2 with h | h
        · exact liftMap_step F k G f m x y h_left h_right h_direct h_start h_end h_inner h
        · exact (liftMap_step F k G f m x y h_left h_right h_direct h_start h_end h_inner h).symm }
  injective' := liftMap_injective F k f m x y hxy h_old_mid h_old_anchor h_mid_anchor

def internalPosition {k : ℕ} (i : Fin k) : Fin (k + 2) := i.succ.castSucc

@[simp] theorem internalPosition_val {k : ℕ} (i : Fin k) :
    (internalPosition i).val = i.val + 1 := rfl

/-- A globally internally-disjoint path family lifts to an anchored subdivision. -/
def copyOfPaths (F : SimpleGraph (A ⊕ B)) (k : ℕ) (G : SimpleGraph V)
    (f : (A ⊕ B) ↪ V) (p : Edge F → Fin (k + 2) → V) (x y : V)
    (hxy : x ≠ y)
    (h_inj : Injective (fun z : Edge F × Fin k => p z.1 (internalPosition z.2)))
    (h_old_mid : ∀ v e i, f v ≠ p e (internalPosition i))
    (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_mid_anchor : ∀ e i, p e (internalPosition i) ≠ x ∧ p e (internalPosition i) ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (h_start : ∀ e, p e 0 = f (.inl e.val.1))
    (h_end : ∀ e, p e (Fin.last (k + 1)) = f (.inr e.val.2))
    (h_step : ∀ (e : Edge F) (i : Fin (k + 1)), G.Adj (p e i.castSucc) (p e i.succ)) :
    SimpleGraph.Copy (graph F k) G := by
  let m : (Edge F × Fin k) ↪ V := ⟨fun z => p z.1 (internalPosition z.2), h_inj⟩
  refine copy F k G f m x y hxy
    (fun v z => h_old_mid v z.1 z.2) h_old_anchor
    (fun z => h_mid_anchor z.1 z.2) h_left h_right ?_ ?_ ?_ ?_
  · intro hk a b hab
    subst k
    let e : Edge F := ⟨(a, b), hab⟩
    have h := h_step e 0
    simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
      show (1 : Fin 2) = Fin.last 1 from rfl, h_start, h_end] using h
  · intro e i hi
    have h := h_step e 0
    have hpos : (0 : Fin (k + 1)).succ = internalPosition i := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_zero, internalPosition_val]
      omega
    change G.Adj _ (p e (internalPosition i))
    simpa only [Fin.castSucc_zero, h_start, hpos] using h
  · intro e i hi
    have h := h_step e (Fin.last k)
    have hpos : (Fin.last k).castSucc = internalPosition i := by
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_last, internalPosition_val]
      omega
    change G.Adj (p e (internalPosition i)) _
    simpa only [hpos, Fin.succ_last, h_end] using h
  · intro e i j hij
    have h := h_step e i.succ
    have hpos : i.succ.succ = internalPosition j := by
      apply Fin.ext
      simp only [Fin.val_succ, internalPosition_val]
      omega
    change G.Adj (p e (internalPosition i)) (p e (internalPosition j))
    simpa only [hpos, internalPosition] using h

end Erdos571.AnchoredPaths

namespace Erdos571.DisjointChoices

variable {ι τ V : Type*}

/-- Greedy selection when every family can avoid any sufficiently small set. -/
theorem exists_pairwise_disjoint_of_avoids
    [Fintype ι] [DecidableEq ι] [DecidableEq V] [Inhabited τ]
    (support : τ → Finset V) (good : ι → τ → Prop) (k : ℕ) (forbidden : Finset V)
    (hsize : ∀ i a, good i a → (support a).card ≤ k)
    (havoid : ∀ i (s : Finset V),
      s.card ≤ forbidden.card + Fintype.card ι * k →
      ∃ a, good i a ∧ Disjoint (support a) s) :
    ∃ f : ι → τ, (∀ i, good i (f i)) ∧
      (∀ i, Disjoint (support (f i)) forbidden) ∧
      Pairwise (fun i j => Disjoint (support (f i)) (support (f j))) := by
  classical
  have aux (s : Finset ι) :
      ∃ f : ι → τ, (∀ i ∈ s, good i (f i)) ∧
        (∀ i ∈ s, Disjoint (support (f i)) forbidden) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (support (f i)) (support (f j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => default, by simp⟩
    | @insert i s his ih =>
      obtain ⟨f, hf, hfav, hfpair⟩ := ih
      let bad : Finset V := forbidden ∪ s.biUnion (fun j => support (f j))
      have hbad : bad.card ≤ forbidden.card + Fintype.card ι * k := by
        calc
          bad.card ≤ forbidden.card + (s.biUnion (fun j => support (f j))).card :=
            Finset.card_union_le _ _
          _ ≤ forbidden.card + s.card * k :=
            Nat.add_le_add_left (Finset.card_biUnion_le_card_mul s _ k
              (fun j hj => hsize j (f j) (hf j hj))) _
          _ ≤ forbidden.card + Fintype.card ι * k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right k (Finset.card_le_univ s)) _
      obtain ⟨a, ha, hav⟩ := havoid i bad hbad
      have hav_forbidden : Disjoint (support a) forbidden :=
        (Finset.disjoint_union_right.mp hav).1
      have hav_each : ∀ j ∈ s, Disjoint (support a) (support (f j)) :=
        (Finset.disjoint_biUnion_right _ _ _).mp (Finset.disjoint_union_right.mp hav).2
      refine ⟨Function.update f i a, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          simpa only [Function.update_self] using ha
        · have hji : j ≠ i := by intro h; subst j; exact his hj
          simpa only [Function.update_of_ne hji] using hf j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          simpa only [Function.update_self] using hav_forbidden
        · have hji : j ≠ i := by intro h; subst j; exact his hj
          simpa only [Function.update_of_ne hji] using hfav j hj
      · intro j hj l hl hjl
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          rcases Finset.mem_insert.mp hl with hli | hl
          · exact False.elim (hjl hli.symm)
          · have hli : l ≠ i := hjl.symm
            simpa only [Function.update_self, Function.update_of_ne hli] using hav_each l hl
        · have hji : j ≠ i := by intro h; subst j; exact his hj
          rcases Finset.mem_insert.mp hl with hli | hl
          · subst l
            simpa only [Function.update_self, Function.update_of_ne hji] using (hav_each j hj).symm
          · have hli : l ≠ i := by intro h; subst l; exact his hl
            simpa only [Function.update_of_ne hji, Function.update_of_ne hli] using hfpair j hj l hl hjl
  obtain ⟨f, hf, hfav, hfpair⟩ := aux Finset.univ
  exact ⟨f, fun i => hf i (Finset.mem_univ i),
    fun i => hfav i (Finset.mem_univ i),
    fun i j hij => hfpair i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩

/-- Bounded vertex multiplicity bounds the number of objects hit by a finite set. -/
theorem exists_avoiding_of_card_lt
    [DecidableEq τ] [DecidableEq V]
    (objects : Finset τ) (support : τ → Finset V) (forbidden : Finset V) (M : ℕ)
    (hdeg : ∀ v ∈ forbidden, (objects.filter fun a => v ∈ support a).card ≤ M)
    (hcard : forbidden.card * M < objects.card) :
    ∃ a ∈ objects, Disjoint (support a) forbidden := by
  classical
  by_contra h
  push Not at h
  have hsub : objects ⊆ forbidden.biUnion (fun v => objects.filter fun a => v ∈ support a) := by
    intro a ha
    have hmeet := h a ha
    rw [Finset.disjoint_left] at hmeet
    push Not at hmeet
    obtain ⟨v, hva, hvf⟩ := hmeet
    exact Finset.mem_biUnion.mpr ⟨v, hvf, Finset.mem_filter.mpr ⟨ha, hva⟩⟩
  have hc : objects.card ≤ forbidden.card * M :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul forbidden _ M hdeg)
  omega

/-- A uniform multiplicity bound and many candidates give simultaneous disjoint choices. -/
theorem exists_pairwise_disjoint_of_card
    [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq V] [Inhabited τ]
    (objects : ι → Finset τ) (support : τ → Finset V) (forbidden : Finset V) (k M : ℕ)
    (hsize : ∀ i a, a ∈ objects i → (support a).card ≤ k)
    (hdeg : ∀ i v, ((objects i).filter fun a => v ∈ support a).card ≤ M)
    (hcard : ∀ i, (forbidden.card + Fintype.card ι * k) * M < (objects i).card) :
    ∃ f : ι → τ, (∀ i, f i ∈ objects i) ∧
      (∀ i, Disjoint (support (f i)) forbidden) ∧
      Pairwise (fun i j => Disjoint (support (f i)) (support (f j))) := by
  apply exists_pairwise_disjoint_of_avoids support (fun i a => a ∈ objects i) k forbidden hsize
  intro i s hs
  exact exists_avoiding_of_card_lt (objects i) support s M (fun v _ => hdeg i v)
    ((Nat.mul_le_mul_right M hs).trans_lt (hcard i))

end Erdos571.DisjointChoices

namespace Erdos571.AnchoredPaths

variable {A B V : Type*}

open scoped Classical in
/-- Heavy path families with bounded internal-vertex multiplicity lift simultaneously. -/
theorem isContained_of_many_paths
    [Fintype A] [Fintype B] [DecidableEq V]
    (F : SimpleGraph (A ⊕ B)) (k : ℕ) (G : SimpleGraph V)
    (f : (A ⊕ B) ↪ V) (paths : Edge F → Finset (Fin (k + 2) → V))
    (x y : V) (hxy : x ≠ y)
    (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (h_start : ∀ e p, p ∈ paths e → p 0 = f (.inl e.val.1))
    (h_end : ∀ e p, p ∈ paths e → p (Fin.last (k + 1)) = f (.inr e.val.2))
    (h_step : ∀ e p, p ∈ paths e → ∀ i : Fin (k + 1), G.Adj (p i.castSucc) (p i.succ))
    (h_simple : ∀ e p, p ∈ paths e → Injective p)
    (M : ℕ)
    (hdeg : ∀ e v,
      ((paths e).filter fun p => ∃ i : Fin k, p (internalPosition i) = v).card ≤ M)
    (hcard : ∀ e,
      (Fintype.card (A ⊕ B) + 2 + Fintype.card (Edge F) * k) * M < (paths e).card) :
    (graph F k).IsContained G := by
  classical
  let : Inhabited V := ⟨x⟩
  let support : (Fin (k + 2) → V) → Finset V :=
    fun p => Finset.univ.image (fun i : Fin k => p (internalPosition i))
  let forbidden : Finset V := (Finset.univ.image f) ∪ {x, y}
  have hforbidden : forbidden.card ≤ Fintype.card (A ⊕ B) + 2 := by
    calc
      forbidden.card ≤ (Finset.univ.image f).card + ({x, y} : Finset V).card :=
        Finset.card_union_le _ _
      _ ≤ Fintype.card (A ⊕ B) + 2 := by
        simp only [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
        exact Nat.add_le_add_left Finset.card_le_two _
  obtain ⟨p, hp, hav, hpair⟩ :=
    DisjointChoices.exists_pairwise_disjoint_of_card paths support forbidden k M
      (by
        intro e p hp
        exact Finset.card_image_le.trans (by simp))
      (by
        intro e v
        simpa only [support, Finset.mem_image, Finset.mem_univ, true_and] using hdeg e v)
      (by
        intro e
        exact (Nat.mul_le_mul_right M (Nat.add_le_add_right hforbidden _)).trans_lt (hcard e))
  have hmem (e : Edge F) (i : Fin k) : p e (internalPosition i) ∈ support (p e) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨copyOfPaths F k G f p x y hxy ?_ ?_ h_old_anchor ?_
    h_left h_right (fun e => h_start e (p e) (hp e))
    (fun e => h_end e (p e) (hp e)) (fun e => h_step e (p e) (hp e))⟩
  · rintro ⟨e, i⟩ ⟨d, j⟩ heq
    by_cases hed : e = d
    · subst d
      have hij := h_simple e (p e) (hp e) heq
      have hv := congrArg Fin.val hij
      simp only [internalPosition_val] at hv
      have hij' : i = j := Fin.ext (by omega)
      exact Prod.ext rfl hij'
    · exact False.elim ((Finset.disjoint_left.mp (hpair hed)) (hmem e i)
        (by simpa only [heq] using hmem d j))
  · intro v e i heq
    apply (Finset.disjoint_left.mp (hav e)) (hmem e i)
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, heq⟩
  · intro e i
    constructor <;> intro heq
    · apply (Finset.disjoint_left.mp (hav e)) (hmem e i)
      simp [forbidden, heq]
    · apply (Finset.disjoint_left.mp (hav e)) (hmem e i)
      simp [forbidden, heq]

end Erdos571.AnchoredPaths

namespace Erdos571.AnchoredPaths

variable {A B : Type*}

/-- Forget the canonical orientation of a cross-edge. -/
def edgeEmbedding (F : SimpleGraph (A ⊕ B)) : Edge F ↪ F.edgeSet where
  toFun e := ⟨s(Sum.inl e.val.1, Sum.inr e.val.2), F.mem_edgeSet.mpr e.prop⟩
  inj' := by
    intro e d h
    have hv := congrArg Subtype.val h
    have hp : e.val.1 = d.val.1 ∧ e.val.2 = d.val.2 := by
      simpa only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, false_and, or_false] using hv
    exact Subtype.ext (Prod.ext hp.1 hp.2)

/-- Every edge of a specified bipartite graph has a unique left-to-right orientation. -/
theorem edgeEmbedding_surjective (F : SimpleGraph (A ⊕ B))
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) :
    Surjective (edgeEmbedding F) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv := F.mem_edgeSet.mp he
    rcases u with a | b <;> rcases v with a' | b'
    · exact False.elim (hA a a' huv)
    · exact ⟨⟨(a, b'), huv⟩, rfl⟩
    · refine ⟨⟨(a', b), huv.symm⟩, ?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · exact False.elim (hB b b' huv)

noncomputable def edgeEquiv (F : SimpleGraph (A ⊕ B))
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) : Edge F ≃ F.edgeSet :=
  Equiv.ofBijective (edgeEmbedding F) ⟨(edgeEmbedding F).injective,
    edgeEmbedding_surjective F hA hB⟩

open scoped Classical in
/-- Two anchors and k new vertices per original edge. -/
theorem card_vertex [Fintype A] [Fintype B] (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) :
    Fintype.card (Vertex F k) = Fintype.card (A ⊕ B) + 2 + Fintype.card F.edgeSet * k := by
  classical
  have he := Fintype.card_congr (edgeEquiv F hA hB)
  simp [Vertex, Fintype.card_sum, Fintype.card_prod, he, Nat.add_assoc]

end Erdos571.AnchoredPaths

namespace Erdos571.AnchoredPaths

variable {A B : Type*}

abbrev EdgeIndex (F : SimpleGraph (A ⊕ B)) (k : ℕ) :=
  (A ⊕ B) ⊕ (Edge F × Fin (k + 1))

def segmentStart (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) (i : Fin (k + 1)) :
    Vertex F k :=
  if h : i.val = 0 then .inl (.inl e.val.1)
  else .inr (.inr (e, ⟨i.val - 1, by omega⟩))

def segmentEnd (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) (i : Fin (k + 1)) :
    Vertex F k :=
  if h : i.val = k then .inl (.inr e.val.2)
  else .inr (.inr (e, ⟨i.val, by omega⟩))

def edgeEndpoints (F : SimpleGraph (A ⊕ B)) (k : ℕ) : EdgeIndex F k → Vertex F k × Vertex F k
  | .inl (.inl a) => (.inl (.inl a), .inr (.inl false))
  | .inl (.inr b) => (.inl (.inr b), .inr (.inl true))
  | .inr (e, i) => (segmentStart F k e i, segmentEnd F k e i)

theorem step_asymm (F : SimpleGraph (A ⊕ B)) (k : ℕ) {u v : Vertex F k}
    (h : step F k u v) : ¬ step F k v u := by
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals try { exact False.elim h }
  all_goals try { exact not_false }
  intro h'
  change e = f ∧ i.val + 1 = j.val at h
  change f = e ∧ j.val + 1 = i.val at h'
  omega

theorem segment_step (F : SimpleGraph (A ⊕ B)) (k : ℕ) (e : Edge F) (i : Fin (k + 1)) :
    step F k (segmentStart F k e i) (segmentEnd F k e i) := by
  unfold segmentStart segmentEnd
  split_ifs with hi hk hk
  · exact ⟨by omega, e.prop⟩
  · exact ⟨rfl, hi⟩
  · exact ⟨rfl, by change i.val - 1 + 1 = k; omega⟩
  · exact ⟨rfl, by change i.val - 1 + 1 = i.val; omega⟩

theorem edgeEndpoints_step (F : SimpleGraph (A ⊕ B)) (k : ℕ) (i : EdgeIndex F k) :
    step F k (edgeEndpoints F k i).1 (edgeEndpoints F k i).2 := by
  rcases i with (a | b) | ⟨e, i⟩
  · trivial
  · trivial
  · exact segment_step F k e i

theorem edgeEndpoints_surjective_to_steps (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    {u v : Vertex F k} (h : step F k u v) :
    ∃ i : EdgeIndex F k, edgeEndpoints F k i = (u, v) := by
  rcases u with (a | b) | (r | ⟨e, i⟩) <;>
    rcases v with (c | d) | (s | ⟨f, j⟩)
  all_goals try { exact False.elim h }
  · obtain ⟨hk, hadj⟩ := h
    refine ⟨.inr (⟨(a, d), hadj⟩, 0), ?_⟩
    simp [edgeEndpoints, segmentStart, segmentEnd, hk]
  · cases s
    · exact ⟨.inl (.inl a), rfl⟩
    · exact False.elim h
  · obtain ⟨rfl, hj⟩ := h
    have hk : k ≠ 0 := by have := j.isLt; omega
    have hj' : (⟨0, by omega⟩ : Fin k) = j := Fin.ext hj.symm
    refine ⟨.inr (f, 0), ?_⟩
    simp [edgeEndpoints, segmentStart, segmentEnd, Ne.symm hk, hj']
  · cases s
    · exact False.elim h
    · exact ⟨.inl (.inr b), rfl⟩
  · obtain ⟨rfl, hi⟩ := h
    have hk : k ≠ 0 := by omega
    have hi' : (⟨k - 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    refine ⟨.inr (e, Fin.last k), ?_⟩
    simp [edgeEndpoints, segmentStart, segmentEnd, hk, hi']
  · obtain ⟨rfl, hij⟩ := h
    let t : Fin (k + 1) := ⟨j.val, by omega⟩
    have hj0 : j.val ≠ 0 := by omega
    have hjk : j.val ≠ k := by have := j.isLt; omega
    have hi' : (⟨j.val - 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    refine ⟨.inr (e, t), ?_⟩
    simp [edgeEndpoints, segmentStart, segmentEnd, t, hj0, hjk, hi']

theorem segmentEndpoints_injective (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    Injective (fun z : Edge F × Fin (k + 1) =>
      (segmentStart F k z.1 z.2, segmentEnd F k z.1 z.2)) := by
  rintro ⟨e, i⟩ ⟨d, j⟩ h
  have hs := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  change segmentStart F k e i = segmentStart F k d j at hs
  change segmentEnd F k e i = segmentEnd F k d j at ht
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · by_cases hk : k = 0
      · have he : e = d := by
          apply Subtype.ext
          apply Prod.ext
          · simpa [segmentStart, hi, hj] using hs
          · simpa [segmentEnd, hi, hj, hk] using ht
        exact Prod.ext he (Fin.ext (hi.trans hj.symm))
      · have hik : i.val ≠ k := by omega
        have hjk : j.val ≠ k := by omega
        simp only [segmentEnd, hik, hjk, dite_false, Sum.inr.injEq, Prod.mk.injEq] at ht
        exact Prod.ext ht.1 (Fin.ext (hi.trans hj.symm))
    · simp [segmentStart, hi, hj] at hs
  · by_cases hj : j.val = 0
    · simp [segmentStart, hi, hj] at hs
    · simp only [segmentStart, hi, hj, dite_false, Sum.inr.injEq, Prod.mk.injEq] at hs
      have hv := congrArg Fin.val hs.2
      change i.val - 1 = j.val - 1 at hv
      have hval : i.val = j.val := by omega
      exact Prod.ext hs.1 (Fin.ext hval)

theorem edgeEndpoints_injective (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    Injective (edgeEndpoints F k) := by
  rintro ((a | b) | ⟨e, i⟩) ((c | d) | ⟨g, j⟩) h
  · simpa [edgeEndpoints] using h
  · simp [edgeEndpoints] at h
  · have ht := congrArg Prod.snd h
    change Sum.inr (Sum.inl false) = segmentEnd F k g j at ht
    unfold segmentEnd at ht
    split_ifs at ht; simp at ht
  · simp [edgeEndpoints] at h
  · simpa [edgeEndpoints] using h
  · have ht := congrArg Prod.snd h
    change Sum.inr (Sum.inl true) = segmentEnd F k g j at ht
    unfold segmentEnd at ht
    split_ifs at ht; simp at ht
  · have ht := congrArg Prod.snd h
    change segmentEnd F k e i = Sum.inr (Sum.inl false) at ht
    unfold segmentEnd at ht
    split_ifs at ht; simp at ht
  · have ht := congrArg Prod.snd h
    change segmentEnd F k e i = Sum.inr (Sum.inl true) at ht
    unfold segmentEnd at ht
    split_ifs at ht; simp at ht
  · exact congrArg Sum.inr (segmentEndpoints_injective F k h)

def indexedEdge (F : SimpleGraph (A ⊕ B)) (k : ℕ) (i : EdgeIndex F k) :
    (graph F k).edgeSet :=
  ⟨s((edgeEndpoints F k i).1, (edgeEndpoints F k i).2), by
    rw [SimpleGraph.mem_edgeSet]
    have h := edgeEndpoints_step F k i
    exact ⟨fun heq => step_asymm F k h (heq ▸ h), Or.inl h⟩⟩

theorem indexedEdge_injective (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    Injective (indexedEdge F k) := by
  intro i j h
  have hv := congrArg Subtype.val h
  change s((edgeEndpoints F k i).1, (edgeEndpoints F k i).2) =
    s((edgeEndpoints F k j).1, (edgeEndpoints F k j).2) at hv
  rcases Sym2.eq_iff.mp hv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact edgeEndpoints_injective F k (Prod.ext hu hv)
  · have hj := edgeEndpoints_step F k j
    rw [← hu, ← hv] at hj
    exact False.elim (step_asymm F k (edgeEndpoints_step F k i) hj)

theorem indexedEdge_surjective (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    Surjective (indexedEdge F k) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv := (graph F k).mem_edgeSet.mp he
    rcases huv.2 with h | h
    · obtain ⟨i, hi⟩ := edgeEndpoints_surjective_to_steps F k h
      refine ⟨i, ?_⟩
      apply Subtype.ext
      change s((edgeEndpoints F k i).1, (edgeEndpoints F k i).2) = s(u, v)
      rw [hi]
    · obtain ⟨i, hi⟩ := edgeEndpoints_surjective_to_steps F k h
      refine ⟨i, ?_⟩
      apply Subtype.ext
      change s((edgeEndpoints F k i).1, (edgeEndpoints F k i).2) = s(u, v)
      rw [hi]
      exact Sym2.eq_swap

/-- Exact enumeration of anchor edges and replacement-path segments. -/
noncomputable def indexedEdgesEquiv (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    EdgeIndex F k ≃ (graph F k).edgeSet :=
  Equiv.ofBijective (indexedEdge F k)
    ⟨indexedEdge_injective F k, indexedEdge_surjective F k⟩

open scoped Classical in
theorem card_edgeSet [Fintype A] [Fintype B] (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    Fintype.card (graph F k).edgeSet =
      Fintype.card (A ⊕ B) + Fintype.card (Edge F) * (k + 1) := by
  classical
  have h := (Fintype.card_congr (indexedEdgesEquiv F k)).symm
  simpa [EdgeIndex, Fintype.card_sum, Fintype.card_prod] using h

open scoped Classical in
theorem card_edges [Fintype A] [Fintype B] (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) :
    (graph F k).edgeFinset.card =
      Fintype.card (A ⊕ B) + F.edgeFinset.card * (k + 1) := by
  classical
  have he := Fintype.card_congr (edgeEquiv F hA hB)
  simpa only [he, SimpleGraph.card_edgeSet] using card_edgeSet F k

end Erdos571.AnchoredPaths
