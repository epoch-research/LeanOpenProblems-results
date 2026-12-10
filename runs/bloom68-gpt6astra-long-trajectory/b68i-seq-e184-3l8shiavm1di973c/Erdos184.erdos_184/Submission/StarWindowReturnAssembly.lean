import Submission.StarWindowReturnSelection

/-!
# Constructed complete original-atom return family

A supported run of the TWO actual roster laws computes a literal frozen
family for EVERY retained original atom. Internal atoms are unextended;
normal and exceptional atoms use their two actual history targets. Complete
fresh-edge disjointness is proved, including collisions between the two
systems, and original-edge coverage is exactly the complement of the computed
whole-atom omission ledger. This is NOT final host assembly/FixedStarPacking.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V} {P : Partition G S}

namespace Roster
variable (D : Finset P.atoms) (h : History V (size D))
def tableEdges (a : D) : Finset (Sym2 V) :=
  {s(a.val.val.port false, h (position D a false)), s(a.val.val.port true, h (position D a true))}

lemma mem_tableEdges (a : D) (e : Sym2 V) : e ∈ tableEdges D h a ↔
    ∃ b, e = s(a.val.val.port b, h (position D a b)) := by
  constructor
  · intro he
    rcases Finset.mem_insert.mp he with he | he
    · exact ⟨false, he⟩
    · exact ⟨true, Finset.mem_singleton.mp he⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [tableEdges]

lemma tableEdges_disjoint (hinj : Function.Injective (fun i => s(origin D i, h i))) :
    Pairwise fun a b => Disjoint (tableEdges D h a) (tableEdges D h b) := by
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro e hea heb
  obtain ⟨c, hc⟩ := (mem_tableEdges D h a e).mp hea
  obtain ⟨d, hd⟩ := (mem_tableEdges D h b e).mp heb
  have he : position D a c = position D b d := hinj (by simpa only [origin_position] using hc.symm.trans hd)
  have he' := congrArg (enumeration D) he
  exact hab (congrArg Prod.fst (by simpa only [enumeration_position] using he' : (a, c) = (b, d)))
end Roster

namespace Assembly.Run
variable {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable {hhost : ∀ v ∈ S, ∃ j, home v = some j} {fallback : V}
variable (R : Run G A S X home B hhost fallback)

/-- These pairs are computed from the complete normal history. -/
def normalPair (hSA : S ⊆ A) (a : normal G A S X home B) : ReturnPair G S home a.val.val :=
  normalRosterPair G A S X home B (normal G A S X home B) hSA
    (fun _ ha => normal_kind G A S X home B ha) (fun _ ha b => normal_good G A S X home B ha b)
    fallback R.normalHistory R.normal_pos a

/-- These pairs are computed from the complete exceptional history. -/
def exceptionalPair (hXA : Disjoint X A) (hSA : S ⊆ A) (a : exceptional G A S X home B) :
    ReturnPair G S home a.val.val :=
  exceptionalRosterPair G A S home X B (exceptional G A S X home B)
    (fun a => sourceHost G S X home B hhost a.val) hXA hSA
    (fun _ ha => exceptional_kind G A S X home B ha)
    (fun a => sourceHost_eq G S X home B hhost a.val)
    (fun a b => exceptional_good G A S X home B hhost a.property b)
    fallback R.exceptionalHistory R.exceptional_pos a

lemma normalPair_rows (hSA : S ⊆ A) (a : normal G A S X home B) :
    (R.normalPair hSA a).left ∈ normalRow G A home a.val.val.left ∧
      (R.normalPair hSA a).right ∈ normalRow G A home a.val.val.right :=
  normalRosterPair_rows G A S X home B _ hSA
    (fun _ ha => normal_kind G A S X home B ha) (fun _ ha b => normal_good G A S X home B ha b)
    fallback R.normalHistory R.normal_pos a

lemma exceptionalPair_rows (hXA : Disjoint X A) (hSA : S ⊆ A) (a : exceptional G A S X home B) :
    (R.exceptionalPair hXA hSA a).left ∈ exceptionalRow G A home (sourceHost G S X home B hhost a.val) a.val.val.left ∧
      (R.exceptionalPair hXA hSA a).right ∈ exceptionalRow G A home (sourceHost G S X home B hhost a.val) a.val.val.right :=
  exceptionalRosterPair_rows G A S home X B _
    (fun a => sourceHost G S X home B hhost a.val) hXA hSA
    (fun _ ha => exceptional_kind G A S X home B ha)
    (fun a => sourceHost_eq G S X home B hhost a.val)
    (fun a b => exceptional_good G A S X home B hhost a.property b)
    fallback R.exceptionalHistory R.exceptional_pos a

lemma normalPair_edges (hSA : S ⊆ A) (a : normal G A S X home B) :
    (R.normalPair hSA a).edges = Roster.tableEdges _ R.normalHistory a := rfl

lemma exceptionalPair_edges (hXA : Disjoint X A) (hSA : S ⊆ A) (a : exceptional G A S X home B) :
    (R.exceptionalPair hXA hSA a).edges = Roster.tableEdges _ R.exceptionalHistory a := rfl

lemma normalPair_disjoint (hSA : S ⊆ A) : Pairwise fun a b =>
    Disjoint (R.normalPair hSA a).edges (R.normalPair hSA b).edges := by
  simp_rw [R.normalPair_edges hSA]
  apply Roster.tableEdges_disjoint
  exact normal_roster_edges_injective G A S X home B _ hSA
    (fun _ ha => normal_kind G A S X home B ha) (fun _ ha b => normal_good G A S X home B ha b)
    fallback R.normalHistory R.normal_pos

lemma exceptionalPair_disjoint (hXA : Disjoint X A) (hSA : S ⊆ A) : Pairwise fun a b =>
    Disjoint (R.exceptionalPair hXA hSA a).edges (R.exceptionalPair hXA hSA b).edges := by
  simp_rw [R.exceptionalPair_edges hXA hSA]
  apply Roster.tableEdges_disjoint
  exact exceptional_roster_edges_injective G A S home X B _
    (fun a => sourceHost G S X home B hhost a.val) hXA hSA
    (fun _ ha => exceptional_kind G A S X home B ha)
    (fun a => sourceHost_eq G S X home B hhost a.val)
    (fun a b => exceptional_good G A S X home B hhost a.property b)
    fallback R.exceptionalHistory R.exceptional_pos

/-- Normal and exceptional returns cannot share a fresh undirected edge. -/
lemma normal_exceptional_disjoint (hXA : Disjoint X A) (hSA : S ⊆ A)
    (a : normal G A S X home B) (b : exceptional G A S X home B) :
    Disjoint (R.normalPair hSA a).edges (R.exceptionalPair hXA hSA b).edges := by
  rw [R.normalPair_edges hSA, R.exceptionalPair_edges hXA hSA]
  apply Finset.disjoint_left.mpr
  intro e hea heb
  obtain ⟨c, hc⟩ := (Roster.mem_tableEdges _ R.normalHistory a e).mp hea
  obtain ⟨d, hd⟩ := (Roster.mem_tableEdges _ R.exceptionalHistory b e).mp heb
  have hxN := (constructed_normal_ports G S X home B a.val.property
    (normal_kind G A S X home B a.property) c).1
  have hxX := ((exceptional_geometry G S X home
    (exceptional_kind G A S X home B b.property)).2 d).1
  have hyN : R.normalHistory (Roster.position _ a c) ∈ normalRow G A home (a.val.val.port c) := by
    cases c
    · exact (R.normalPair_rows hSA a).1
    · exact (R.normalPair_rows hSA a).2
  have hyX : R.exceptionalHistory (Roster.position _ b d) ∈
      exceptionalRow G A home (sourceHost G S X home B hhost b.val) (b.val.val.port d) := by
    cases d
    · exact (R.exceptionalPair_rows hXA hSA b).1
    · exact (R.exceptionalPair_rows hXA hSA b).2
  exact normal_exceptional_edges_ne G A X home hXA hxN hyN hxX hyX (hc.symm.trans hd)

/-- Computed physical family for EVERY retained original atom. -/
def frozen (hXA : Disjoint X A) (hSA : S ⊆ A) : Frozen B.partition home (kept G A S X home B) where
  atom := Subtype.val
  injective := Subtype.val_injective
  returns := fun a =>
    if hn : a.val ∈ normal G A S X home B then some (R.normalPair hSA ⟨a.val, hn⟩)
    else if hx : a.val ∈ exceptional G A S X home B then some (R.exceptionalPair hXA hSA ⟨a.val, hx⟩)
    else none

lemma frozen_returns_normal (hXA : Disjoint X A) (hSA : S ⊆ A) (a : kept G A S X home B)
    (hn : a.val ∈ normal G A S X home B) :
    (R.frozen hXA hSA).returns a = some (R.normalPair hSA ⟨a.val, hn⟩) := by simp [frozen, hn]

lemma frozen_returns_exceptional (hXA : Disjoint X A) (hSA : S ⊆ A) (a : kept G A S X home B)
    (hx : a.val ∈ exceptional G A S X home B) :
    (R.frozen hXA hSA).returns a = some (R.exceptionalPair hXA hSA ⟨a.val, hx⟩) := by
  have hn : a.val ∉ normal G A S X home B := by
    intro hn
    have hn' := normal_kind G A S X home B hn
    have hx' := exceptional_kind G A S X home B hx
    simp [hn'] at hx'
  simp [frozen, hn, hx]

lemma frozen_fresh_eq (hXA : Disjoint X A) (hSA : S ⊆ A) (a : kept G A S X home B) :
    (R.frozen hXA hSA).fresh a =
      if hn : a.val ∈ normal G A S X home B then (R.normalPair hSA ⟨a.val, hn⟩).edges
      else if hx : a.val ∈ exceptional G A S X home B then (R.exceptionalPair hXA hSA ⟨a.val, hx⟩).edges else ∅ := by
  by_cases hn : a.val ∈ normal G A S X home B
  · simp [Frozen.fresh, Frozen.extension, frozen, hn, ReturnPair.extension, ReturnPair.edges, doubleExtension]
  · by_cases hx : a.val ∈ exceptional G A S X home B
    · simp [Frozen.fresh, Frozen.extension, frozen, hn, hx, ReturnPair.extension, ReturnPair.edges, doubleExtension]
    · simp [Frozen.fresh, Frozen.extension, frozen, hn, hx, internalExtension]

/-- Full finite freshness, with no routing assumption left as a record field. -/
theorem frozen_fresh (hXA : Disjoint X A) (hSA : S ⊆ A) : (R.frozen hXA hSA).Fresh := by
  intro a b hab
  rw [R.frozen_fresh_eq hXA hSA a, R.frozen_fresh_eq hXA hSA b]
  split_ifs with haN hbN hbX haX hbN hbX <;> try simp
  · exact R.normalPair_disjoint hSA (fun he => hab (Subtype.ext (congrArg (fun x : normal G A S X home B => x.val) he)))
  · exact R.normal_exceptional_disjoint hXA hSA _ _
  · exact (R.normal_exceptional_disjoint hXA hSA _ _).symm
  · exact R.exceptionalPair_disjoint hXA hSA (fun he => hab (Subtype.ext (congrArg (fun x : exceptional G A S X home B => x.val) he)))

/-- All geometric/coloring input tests are discharged by the computed table. -/
theorem frozen_geometry (hXA : Disjoint X A) (hSA : S ⊆ A) : Geometry G A S X home B (R.frozen hXA hSA) := by
  constructor
  · intro a
    exact kept_kind G A S X home B a.property
  · intro a
    by_cases hn : a.val ∈ normal G A S X home B
    · simp [frozen, hn, normal_kind G A S X home B hn]
    · by_cases hx : a.val ∈ exceptional G A S X home B
      · simp [frozen, hn, hx, exceptional_kind G A S X home B hx]
      · have hi : a.val ∈ internal G S X home B := by
          have ha := a.property
          change a.val ∈ internal G S X home B ∪ normal G A S X home B ∪ exceptional G A S X home B at ha
          simpa [hn, hx] using ha
        simp [frozen, hn, hx, internal_kind G S X home B hi]
  · intro a T hT hk
    have hn := kept_normal G A S X home B a.property hk
    have he : R.normalPair hSA ⟨a.val, hn⟩ = T := Option.some.inj ((R.frozen_returns_normal hXA hSA a hn).symm.trans hT)
    rw [← he]
    exact R.normalPair_rows hSA ⟨a.val, hn⟩
  · intro a T hT hk
    have hx := kept_exceptional G A S X home B a.property hk
    have he : R.exceptionalPair hXA hSA ⟨a.val, hx⟩ = T := Option.some.inj ((R.frozen_returns_exceptional hXA hSA a hx).symm.trans hT)
    rw [← he]
    exact ⟨sourceHost G S X home B hhost a.val, sourceHost_eq G S X home B hhost a.val,
      R.exceptionalPair_rows hXA hSA ⟨a.val, hx⟩⟩

/-- The complete emitted literal walks are edge-disjoint. -/
theorem frozen_edge_disjoint (hXA : Disjoint X A) (hSA : S ⊆ A) : Pairwise fun a b =>
    Disjoint ((R.frozen hXA hSA).paths a).walk.edges.toFinset ((R.frozen hXA hSA).paths b).walk.edges.toFinset :=
  (R.frozen hXA hSA).edge_disjoint (R.frozen_fresh hXA hSA)

/-- Every ORIGINAL edge is emitted iff its unique original atom is NOT wholly
omitted. Fresh returns never alter this exact selected-star ownership ledger. -/
theorem original_edge_coverage (hXA : Disjoint X A) (hSA : S ⊆ A) (e : Sym2 V) (he : e ∈ originalEdges G S) :
    (∃ a, e ∈ ((R.frozen hXA hSA).paths a).walk.edges) ↔
      e ∉ B.partition.omittedEdges (omitted G A S X home B) := by
  obtain ⟨owner, howner, unique⟩ := B.partition.edge_owner he
  constructor
  · rintro ⟨a, ha⟩ homit
    obtain ⟨b, hb, heb⟩ := Finset.mem_biUnion.mp homit
    have ha' := ((R.frozen hXA hSA).original_ownership e he a).mp ha
    have hab : a.val = b := (unique a.val ha').trans (unique b heb).symm
    have hbn := (Finset.mem_sdiff.mp hb).2
    exact hbn (hab ▸ a.property)
  · intro hn
    have hk : owner ∈ kept G A S X home B := by
      by_contra hnot
      apply hn
      exact Finset.mem_biUnion.mpr ⟨owner, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, howner⟩
    refine ⟨⟨owner, hk⟩, ?_⟩
    exact ((R.frozen hXA hSA).original_ownership e he ⟨owner, hk⟩).mpr howner
end Assembly.Run
end StarWindowReturn
