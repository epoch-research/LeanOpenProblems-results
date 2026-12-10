import Submission.StreamProfile
import Submission.StreamCounts
import Submission.StreamGraphRows

/-! # The actual near key graph factors through the joint row profile

A filtered ordered count is the sum of a `0`/`1` function of the two keys.
`Configuration.graph_congr` then recovers the undirected support, its exact
natural multiplicity and the real excess weight. Only live rows in the key
orientation need to be profiled; loops are not edges. No probability or
symmetry assumption is needed for these equalities.
-/

namespace Erdos66.Stream.Profiles

open Finset
noncomputable section

variable {C : Configuration} (h : Law C) {I : Finset (ℕ × ℕ)} {n m : ℕ}

/-- Each row in the joint descriptor admits the shared digit window. -/
def RowWindows (C : Configuration) (I : Finset (ℕ × ℕ)) : Prop :=
  ∀ u ∈ I, lowCut C u ≤ highCut C u ∧ C.hi u.1 ≤ u.1 ∧ C.hi u.2 ≤ u.2

/-- Equality of every count whose filter only reads the two stream keys. -/
theorem key_filter_card_eq_of_code_eq (eq : code h I n = code h I m)
    (hw : RowWindows C I) {u : ℕ × ℕ} (hu : u ∈ I)
    (P : Key → Key → Prop) [DecidableRel P] :
    ((C.rawPairs u.1 u.2 n).filter fun z ↦ P (C.key u.1 z.1) (C.key u.2 z.2)).card =
      ((C.rawPairs u.1 u.2 m).filter fun z ↦ P (C.key u.1 z.1) (C.key u.2 z.2)).card := by
  simpa only [Finset.card_filter] using
    row_eq_of_code_eq h eq hu (hw u hu).1 (hw u hu).2 (fun a b ↦ if P a b then (1 : ℕ) else 0)

/-- In particular the zero-, one-, and two-key fibers of `StreamCounts` descend. -/
theorem fiber_card_eq_of_code_eq (eq : code h I n = code h I m)
    (hw : RowWindows C I) {u : ℕ × ℕ} (hu : u ∈ I) (s t : Option Key) :
    (C.fiber u.1 u.2 n s t).card = (C.fiber u.1 u.2 m s t).card := by
  classical
  exact key_filter_card_eq_of_code_eq h eq hw hu
    (fun a b ↦ (∀ x ∈ s, a = x) ∧ (∀ y ∈ t, b = y))

/-- The exact ordered `pairKey` counts requested by `graph_congr_of_counts`. -/
theorem pairKey_card_eq_of_code_eq (eq : code h I n = code h I m)
    (hw : RowWindows C I) {u : ℕ × ℕ} (hu : u ∈ I) (k l : Key) :
    ((C.rawPairs u.1 u.2 n).filter fun z ↦ C.pairKey u.1 u.2 z = (k,l)).card =
      ((C.rawPairs u.1 u.2 m).filter fun z ↦ C.pairKey u.1 u.2 z = (k,l)).card :=
  key_filter_card_eq_of_code_eq h eq hw hu (fun a b ↦ (a,b) = (k,l))

/-- Only nonempty retained rows with smaller stage first can contain an oriented edge. -/
def CoversLiveRows (C : Configuration) (I : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i j, i ≤ j → R (i,j) → (C.rawPairs i j n).Nonempty → (i,j) ∈ I

/-- For a symmetric near list formed from upper triangular rows, descriptor entries
are needed only for the upper triangle itself. -/
theorem coversLiveRows_symm (I : Finset (ℕ × ℕ)) (hI : ∀ u ∈ I, u.1 ≤ u.2) :
    CoversLiveRows C I (fun u ↦ u ∈ I ∨ u.swap ∈ I) n := by
  rintro i j hij (hij' | hji) _
  · exact hij'
  · have he : i = j := hij.antisymm (hI _ hji)
    subst j; exact hji

private lemma stage_le_of_key_lt {k l : Key} (hlt : k < l) : k.stage ≤ l.stage := by
  change k.stage :: k.low :: k.high :: k.hues < l.stage :: l.low :: l.high :: l.hues at hlt
  exact List.head_le_of_lt hlt

private lemma rowWeight_zero_outside {R : ℕ × ℕ → Prop} (hc : CoversLiveRows C I R n)
    {k l : Key} (hlt : k < l) (hout : (k.stage,l.stage) ∉ I) : C.rowWeight R n k l = 0 := by
  classical
  by_cases hr : R (k.stage,l.stage)
  · have he : C.rawPairs k.stage l.stage n = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hz ↦ hout (hc _ _ (stage_le_of_key_lt hlt) hr hz))
    simp [Configuration.rowWeight, hr, he]
  · simp [Configuration.rowWeight, hr]

/-- Version allowing two retention predicates: their decisions must agree on the
profiled rows, but their values on unrepresented, empty rows need not agree. -/
theorem graph_eq_of_code_eq_of_agree (j : ℕ → ℕ) (hj : C.ValidIndex j)
    {R R' : ℕ × ℕ → Prop} (eq : code h I n = code h I m) (hw : RowWindows C I)
    (hn : CoversLiveRows C I R n) (hm : CoversLiveRows C I R' m)
    (hag : ∀ u ∈ I, R u ↔ R' u) :
    C.graphKeys j R n = C.graphKeys j R' m ∧ C.keyMult j R n = C.keyMult j R' m ∧
      C.extra j R n = C.extra j R' m := by
  classical
  apply C.graph_congr j R n hj
  intro k l hlt
  by_cases hu : (k.stage,l.stage) ∈ I
  · by_cases hr : R (k.stage,l.stage)
    · simpa only [Configuration.rowWeight, if_pos hr, if_pos ((hag _ hu).mp hr)] using
        pairKey_card_eq_of_code_eq h eq hw hu k l
    · simp only [Configuration.rowWeight, if_neg hr, if_neg (hr ∘ (hag _ hu).mpr)]
  · rw [rowWeight_zero_outside hn hlt hu, rowWeight_zero_outside hm hlt hu]

/-- Equal codes imply equality of the actual support `E`, natural multiplicity `W`,
and real `extra = ↑(W-1)` as functions on *all* finite key supports. -/
theorem graph_eq_of_code_eq (j : ℕ → ℕ) (hj : C.ValidIndex j) {R : ℕ × ℕ → Prop}
    (eq : code h I n = code h I m) (hw : RowWindows C I)
    (hn : CoversLiveRows C I R n) (hm : CoversLiveRows C I R m) :
    C.graphKeys j R n = C.graphKeys j R m ∧ C.keyMult j R n = C.keyMult j R m ∧
      C.extra j R n = C.extra j R m :=
  graph_eq_of_code_eq_of_agree h j hj eq hw hn hm (fun _ _ ↦ Iff.rfl)

/-- Type of joint descriptors used for the `StageRisk` index. -/
abbrev JointCode (I : Finset (ℕ × ℕ)) := (u : I) → RowProfile h u.1

/-- Only realized codes are used for the risk net. In particular, an empty target
set needs no stage-bound witness. -/
def realizedCodes (I : Finset (ℕ × ℕ)) (N : Finset ℕ) : Finset (JointCode h I) := by
  classical exact N.image (code h I)

lemma code_mem_realized {N : Finset ℕ} (hn : n ∈ N) : code h I n ∈ realizedCodes h I N := by
  classical exact mem_image_of_mem _ hn

def codeRep (N : Finset ℕ) (c : JointCode h I) : ℕ := by
  classical exact if H : ∃ n ∈ N, code h I n = c then H.choose else 0

lemma codeRep_spec {N : Finset ℕ} {c : JointCode h I} (hc : c ∈ realizedCodes h I N) :
    codeRep h N c ∈ N ∧ code h I (codeRep h N c) = c := by
  classical
  have H : ∃ n ∈ N, code h I n = c := mem_image.mp hc
  simpa only [codeRep, dif_pos H] using H.choose_spec

/-- The real `StageRisk` edge family, evaluated at a representative of the code. -/
def edgesFor (j : ℕ → ℕ) (R : ℕ × ℕ → Prop) (N : Finset ℕ) (c : JointCode h I) :=
  C.graphKeys j R (codeRep h N c)

def multFor (j : ℕ → ℕ) (R : ℕ × ℕ → Prop) (N : Finset ℕ) (c : JointCode h I) :=
  C.keyMult j R (codeRep h N c)

def extraFor (j : ℕ → ℕ) (R : ℕ × ℕ → Prop) (N : Finset ℕ) (c : JointCode h I) :=
  C.extra j R (codeRep h N c)

/-- `edgesFor` and `extraFor` plug into `StageRisk.stage_risk` without any change
in the graph or weights of any target in `N`. Bounds at a net point can be
checked at its representative by `codeRep_spec`. -/
theorem graph_at_code (j : ℕ → ℕ) (hj : C.ValidIndex j) (R : ℕ × ℕ → Prop)
    {N : Finset ℕ} (hw : RowWindows C I) (hc : ∀ a ∈ N, CoversLiveRows C I R a) (hn : n ∈ N) :
    edgesFor h j R N (code h I n) = C.graphKeys j R n ∧
      multFor h j R N (code h I n) = C.keyMult j R n ∧
      extraFor h j R N (code h I n) = C.extra j R n := by
  obtain ⟨hm, heq⟩ := codeRep_spec h (code_mem_realized h (I := I) hn)
  exact graph_eq_of_code_eq h j hj heq hw (hc _ hm) (hc _ hn)

end
end Erdos66.Stream.Profiles
