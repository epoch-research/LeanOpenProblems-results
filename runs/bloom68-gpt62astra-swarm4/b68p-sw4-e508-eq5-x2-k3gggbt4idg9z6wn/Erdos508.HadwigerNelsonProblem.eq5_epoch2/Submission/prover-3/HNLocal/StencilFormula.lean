import Submission.HNLocal.StencilGeometry
import Mathlib.Tactic.Sat.FromLRAT

namespace HNLocal.Stencil
open Sat

/-- Zero-based internal variable; DIMACS stores `var i c + 1`. -/
def var (i : Site) (c : Ink) : ℕ := 5*i.val + c.val

def need (i : Site) (cs : List Ink) : Sat.Clause := cs.map fun c => .pos (var i c)
def ban (i j : Site) (c : Ink) : Sat.Clause := [.neg (var i c), .neg (var j c)]

def demands : Sat.Fmla := (List.finRange 49).flatMap fun i =>
  if Rim i then (List.finRange 5).map (fun b => need i ((List.finRange 5).filter (· != b)))
  else [need i (List.finRange 5)]

def bans : Sat.Fmla := edges.flatMap fun (i,j) => (List.finRange 5).map (ban i j)
def physicalCNF : Sat.Fmla := demands ++ bans

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem clause_count : physicalCNF.length = 862 := by decide +kernel

/-- All vertices receive a label, all twelve marked vertices receive at least two,
and all pairs of assignments at adjacent vertices are disjoint. -/
structure Assignment (D : Site → Finset Ink) : Prop where
  nonempty : ∀ i, (D i).Nonempty
  two : ∀ i, Rim i → 2 ≤ (D i).card
  disjoint : ∀ i j, Edge i j → Disjoint (D i) (D j)

private def valuation (D : Site → Finset Ink) : Valuation :=
  fun n => Fin.ofNat 5 n ∈ D (Fin.ofNat 49 (n/5))

private lemma val_var (D : Site → Finset Ink) (i : Site) (k : Ink) :
    valuation D (var i k) ↔ k ∈ D i := by
  have h1 : Fin.ofNat 5 (var i k) = k := by apply Fin.ext; change (5*i.val + k.val)%5 = k.val; omega
  have h2 : Fin.ofNat 49 (var i k / 5) = i := by apply Fin.ext; change ((5*i.val + k.val)/5)%49 = i.val; omega
  simp only [valuation,h1,h2]

private lemma satisfies_of_witness (v : Valuation) (ls : List Sat.Literal)
    (h : ∃ l ∈ ls, ¬v.neg l) : v.satisfies ls := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    intro hn; apply ih; obtain ⟨a,ha,hnot⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (hnot hn).elim
    · exact ⟨a,ha,hnot⟩

private lemma sat_need {D : Site → Finset Ink} {i : Site} {cs : List Ink}
    (h : ∃ c ∈ cs, c ∈ D i) : (valuation D).satisfies (need i cs) := by
  obtain ⟨c,hc,hd⟩ := h
  exact satisfies_of_witness _ _ ⟨.pos (var i c),List.mem_map.2 ⟨c,hc,rfl⟩,fun h => h ((val_var ..).2 hd)⟩

/-- Sound translation to the unpinned DIMACS instance; no permutation or shrinking of the
assignment is necessary. -/
theorem assignment_sat {D : Site → Finset Ink} (h : Assignment D) :
    ∃ v : Sat.Valuation, v.satisfies_fmla physicalCNF := by
  refine ⟨valuation D,⟨?_⟩⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.1 hc
    split at hc
    next hr =>
      obtain ⟨b,_,rfl⟩ := List.mem_map.1 hc
      apply sat_need
      have hn : ¬ D i ⊆ {b} := fun hb => by have := Finset.card_le_card hb; simp at this; have := h.two i hr; omega
      obtain ⟨a,ha,hab⟩ := Finset.not_subset.mp hn
      refine ⟨a,List.mem_filter.2 ⟨List.mem_finRange a,?_⟩,ha⟩
      simpa using hab
    next =>
      obtain rfl := List.mem_singleton.1 hc
      obtain ⟨a,ha⟩ := h.nonempty i
      exact sat_need ⟨a,List.mem_finRange a,ha⟩
  · obtain ⟨⟨i,j⟩,he,hc⟩ := List.mem_flatMap.1 hc
    have hedge : Edge i j := by
      obtain ⟨u,_,hu⟩ := List.mem_flatMap.1 he
      obtain ⟨v,hv,huv⟩ := List.mem_map.1 hu
      change (u,v) = (i,j) at huv
      cases huv
      exact (of_decide_eq_true (List.mem_filter.1 hv).2).2
    obtain ⟨a,_,rfl⟩ := List.mem_map.1 hc
    intro hi hj
    exact Finset.disjoint_left.1 (h.disjoint i j hedge) ((val_var ..).1 hi) ((val_var ..).1 hj)

end HNLocal.Stencil
