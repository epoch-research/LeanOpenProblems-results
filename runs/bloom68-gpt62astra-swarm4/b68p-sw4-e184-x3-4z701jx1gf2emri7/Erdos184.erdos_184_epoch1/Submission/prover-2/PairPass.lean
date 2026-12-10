import Submission.PortAPI
import Submission.PairMatching
import Submission.PairFrame

/-! Blueprints for all edges between two disjoint light fibers. -/
namespace E184
namespace Pair

private theorem orient {c d l r : Nodes} {E : Edges} (hl : l ⊆ c) (hr : r ⊆ d)
    (hcd : Disjoint c d) (ce : E = cut E l r) : Nonempty (Sides E c d) := by
  classical
  have ex (e : Edge) : ∃ x y : ℕ, e ∈ E → s(x,y) = e ∧ x ∈ c ∧ y ∈ d ∧ x ≠ y := by
    by_cases he : e ∈ E
    · obtain ⟨_, x, hx, y, hy, eq⟩ := mem_cut.mp (ce ▸ he)
      exact ⟨x, y, fun _ => ⟨eq.symm, hl hx, hr hy, fun h => Finset.disjoint_left.mp hcd
        (hl hx) (h ▸ hr hy)⟩⟩
    · exact ⟨0, 0, fun h => (he h).elim⟩
  choose x y h using ex
  exact ⟨⟨x, y, fun e he => (h e he).1, fun e he => (h e he).2.1,
    fun e he => (h e he).2.2.1, fun e he => (h e he).2.2.2⟩⟩

private theorem pair_up : ∀ b : List Edge, ∃ ps : List Duo, ∃ r : Option Edge,
    listed ps ++ r.toList = b
  | [] => ⟨[], none, rfl⟩
  | [e] => ⟨[], some e, rfl⟩
  | e :: t :: b => by
    obtain ⟨ps, r, h⟩ := pair_up b
    exact ⟨(e,t) :: ps, r, congrArg (e :: t :: ·) h⟩

private abbrev Entry := List Edge × Frame

/-- A bounded matching gives one frame for its even part, plus a closed single
edge when the matching has odd size. The labels record exact edge ownership. -/
private theorem one_batch {E : Edges} {c d : Nodes} (D : Sides E c d) (b : List Edge)
    (mem : ∀ e ∈ b, e ∈ E) (hd : b.Pairwise (fun e q => Disjoint e.toFinset q.toFinset)) :
    ∃ A : List Entry, A.flatMap Prod.fst = b ∧ A.length ≤ 2 ∧
      ∀ p ∈ A, Describes c d p.1 p.2 := by
  obtain ⟨ps, r, rfl⟩ := pair_up b
  have even : ∃ A : List Entry, A.flatMap Prod.fst = listed ps ∧ A.length ≤ 1 ∧
      ∀ p ∈ A, Describes c d p.1 p.2 := by
    by_cases h : ps = []
    · exact ⟨[], by subst ps; rfl, by decide, by simp⟩
    · have cert := D.describes_frame ps h (fun e he => mem _ (List.mem_append_left _ he))
          (List.pairwise_append.mp hd).1
      exact ⟨[(listed ps, D.frame ps)], by simp, by simp, by simpa using cert⟩
  have odd : ∃ A : List Entry, A.flatMap Prod.fst = r.toList ∧ A.length ≤ 1 ∧
      ∀ p ∈ A, Describes c d p.1 p.2 := by
    cases r with
    | none => exact ⟨[], rfl, by decide, by simp⟩
    | some e =>
      have cert := D.describes_single e (mem _ (List.mem_append_right _ (by simp)))
      exact ⟨[([e], D.single e)], by simp, by simp, by simpa using cert⟩
  obtain ⟨A, eqA, lenA, HA⟩ := even
  obtain ⟨B, eqB, lenB, HB⟩ := odd
  refine ⟨A ++ B, by simp [eqA, eqB], by simp only [List.length_append]; omega, fun p hp => ?_⟩
  exact (List.mem_append.mp hp).elim (HA p) (HB p)

private theorem group {E : Edges} {c d : Nodes} (D : Sides E c d) (bs : List (List Edge)) (L : ℕ)
    (mem : ∀ b ∈ bs, ∀ e ∈ b, e ∈ E)
    (ok : ∀ b ∈ bs, b.length ≤ 2*L ∧ b.Pairwise (fun e q => Disjoint e.toFinset q.toFinset)) :
    ∃ A : List Entry, A.flatMap Prod.fst = bs.flatten ∧ A.length ≤ 2 * bs.length ∧
      ∀ p ∈ A, Describes c d p.1 p.2 ∧ p.1.length ≤ 2*L := by
  induction bs with
  | nil => exact ⟨[], rfl, by decide, by simp⟩
  | cons b bs ih =>
    obtain ⟨hl, hp⟩ := ok b (by simp)
    obtain ⟨A, eqA, lenA, HA⟩ := one_batch D b (mem b (by simp)) hp
    obtain ⟨B, eqB, lenB, HB⟩ := ih (fun t ht => mem t (by simp [ht])) (fun t ht => ok t (by simp [ht]))
    refine ⟨A ++ B, by simp [eqA, eqB], by simp only [List.length_append, List.length_cons]; omega, ?_⟩
    intro p h
    rcases List.mem_append.mp h with h | h
    · have sub := List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Prod.fst) h)
      exact ⟨HA p h, sub.length_le.trans (eqA ▸ hl : (A.flatMap Prod.fst).length ≤ 2*L)⟩
    · exact HB p h

private theorem entry_tiles {A : List Entry} {c d : Nodes} {E : Edges}
    (perm : (A.flatMap Prod.fst).Perm E.toList) (hg : ∀ p ∈ A, Describes c d p.1 p.2) :
    Tiles ((A.map Prod.snd).map Frame.fixed) E := by
  have hn := perm.nodup_iff.mpr E.nodup_toList
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left (g := fun p : Entry => p.1.toFinset) (fun p hp => (hg p hp).fixed)]
  constructor
  · apply List.pairwise_map.mpr
    exact (List.nodup_flatMap.mp hn).2.imp (fun h => Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
      h (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂)))
  · ext e
    calc
      e ∈ Union (A.map (fun p => p.1.toFinset)) ↔ ∃ p ∈ A, e ∈ p.1 := by simp
      _ ↔ e ∈ A.flatMap Prod.fst := List.mem_flatMap.symm
      _ ↔ e ∈ E := perm.mem_iff.trans Finset.mem_toList

private theorem entry_costs {A : List Entry} {c d : Nodes} (hg : ∀ p ∈ A, Describes c d p.1 p.2) :
    ((A.map Prod.snd).flatMap Frame.holes).length ≤ (A.flatMap Prod.fst).length ∧
    ∀ z : ℕ, FramesLoad (A.map Prod.snd) z ≤ (A.flatMap Prod.fst).countP (fun e => decide (z ∈ e)) := by
  induction A with
  | nil => exact ⟨by rfl, fun _ => by rfl⟩
  | cons p A ih =>
    have hp := hg p (by simp)
    obtain ⟨mass, load⟩ := ih (fun q hq => hg q (by simp [hq]))
    constructor
    · simpa only [List.map_cons, List.flatMap_cons, List.length_append] using Nat.add_le_add hp.holes mass
    · intro z
      simpa only [FramesLoad, List.map_cons, List.flatMap_cons, List.flatMap_append,
        List.count_append, List.countP_append] using Nat.add_le_add (hp.load z) (load z)

private theorem construct {E : Edges} {c d : Nodes} (D : Sides E c d) (τ L : ℕ) (hL : 0 < L)
    (star : ∀ z : ℕ, (E.filter (fun e => z ∈ e)).card ≤ τ) :
    Nonempty (Blueprint E (fun j => (j.dom = c ∨ j.dom = d) ∧ j.allow = j.dom)
      (8*(τ+1) + 2*(E.card/L)) E.card τ (4*L) (2*L)) := by
  obtain ⟨bs, hperm, ok, nbs⟩ := matchings E τ L hL star
  have mem (b : List Edge) (hb : b ∈ bs) (e : Edge) (he : e ∈ b) : e ∈ E :=
    Finset.mem_toList.mp (hperm.subset (List.mem_flatten.mpr ⟨b,hb,he⟩))
  obtain ⟨A, eqA, nA, hA⟩ := group D bs L mem ok
  have perm : (A.flatMap Prod.fst).Perm E.toList := eqA ▸ hperm
  have hg := fun p hp => (hA p hp).1
  obtain ⟨mass, load⟩ := entry_costs hg
  refine ⟨{fs := A.map Prod.snd
           valid := ?_, tiles := entry_tiles perm hg, good := ?_, price := ?_, mass := ?_,
           load := ?_, anchors := ?_, block := ?_}⟩
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact (hg p hp).valid
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact (hg p hp).good
  · simp only [List.length_map]; omega
  · simpa only [perm.length_eq, Finset.length_toList] using mass
  · intro z
    have hit := E.nodup_toList.card_eq_countP (P := fun e => z ∈ e)
    rw [Finset.toList_toFinset, ← perm.countP_eq] at hit
    exact (load z).trans (hit ▸ star z)
  · intro f hf j _
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    have hh := (hg p hp).body
    have size := (hA p hp).2
    exact (Finset.card_le_card Finset.inter_subset_right).trans (p.2.body.toFinset_card_le.trans (by omega))
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact (hg p hp).holes.trans (hA p hp).2

end Pair

/-- Batch a bipartite light cut into alternating frames, charging each gap tip
to a distinct original incidence at that vertex. -/
theorem pairPass : PairPass := by
  intro V c d l r E τ L hg hl hr _ _ hcd ce hL deg
  obtain ⟨D⟩ := Pair.orient hl hr hcd ce
  exact Pair.construct D τ L hL (Pair.incidence_bound hg ce deg)

end E184
