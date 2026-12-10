import Submission.JourneySeal184Walk

/-! # The request table and its haltwise accounts -/

namespace EG184.Routing.JourneySeal

variable {V I : Type*}

open scoped Classical in
noncomputable def ticket (h : Halt I V) : Option (V × V) :=
  if h.enter = h.exit then none else some (h.enter, h.exit)

open scoped Classical in
noncomputable def request (r : List (Halt I V)) (i : I) : Option (V × V) :=
  if hi : i ∈ r.map Halt.idx then ticket (List.mem_map.mp hi).choose else none

noncomputable def makeJob (cp : Colored V) (r : List (Halt I V)) : Job I V :=
  ⟨cp.1, wordEdges cp.2 + wordSum (linkWords r), request r⟩

open scoped Classical in
noncomputable def coreRun (w : I → List V) (h : Halt I V) : List V :=
  if h.enter = h.exit then [h.enter] else w h.idx

variable {r : List (Halt I V)}

/-- Distinctness of the indices makes the lookup independent of choice. -/
theorem request_at (hd : (r.map Halt.idx).Nodup) {h : Halt I V} (hh : h ∈ r) :
    request r h.idx = ticket h := by
  classical
  have hi : h.idx ∈ r.map Halt.idx := List.mem_map_of_mem hh
  have hs := (List.mem_map.mp hi).choose_spec
  rw [request, dif_pos hi, List.inj_on_of_nodup_map hd hs.1 hh hs.2]

theorem halt_of_request (hd : (r.map Halt.idx).Nodup) {i : I} {x y : V}
    (he : request r i = some (x,y)) :
    ∃ h ∈ r, h.idx = i ∧ h.enter = x ∧ h.exit = y ∧ x ≠ y := by
  classical
  by_cases hi : i ∈ r.map Halt.idx
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hi
    rw [request_at hd hh] at he
    by_cases ht : h.enter = h.exit
    · simp [ticket, ht] at he
    · obtain ⟨rfl, rfl⟩ : h.enter = x ∧ h.exit = y := by simpa [ticket, ht] using he
      exact ⟨h, hh, rfl, rfl, rfl, ht⟩
  · simp [request, hi] at he

/-- Any additive account which is zero for `none` may instead be summed over halts. -/
private theorem sum_request [Fintype I] {A : Type*} [AddCommMonoid A] (hd : (r.map Halt.idx).Nodup)
    (g : I → Option (V × V) → A) (hn : ∀ i, g i none = 0) :
    ∑ i, g i (request r i) = (r.map (fun h ↦ g h.idx (ticket h))).sum := by
  classical
  let f (i : I) := g i (request r i)
  calc
    ∑ i, f i = ∑ i ∈ (r.map Halt.idx).toFinset, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      have hi : i ∉ r.map Halt.idx := fun hm ↦ h (List.mem_toFinset.mpr hm)
      simp only [f, request, dif_neg hi, hn]
    _ = ((r.map Halt.idx).map f).sum := List.sum_toFinset f hd
    _ = _ := by
      rw [List.map_map]
      apply congrArg List.sum (List.map_congr_left ?_)
      intro h hh
      exact congrArg (g h.idx) (request_at hd hh)

private def drawCost (w : I → List V) (i : I) : Option (V × V) → Multiset (Sym2 V)
  | none => 0
  | some _ => wordEdges (w i)

theorem drawn_eq [Fintype I] (cp : Colored V) (hd : (r.map Halt.idx).Nodup) (w : I → List V) :
    (makeJob cp r).drawn w = (r.map (fun h ↦ wordEdges (coreRun w h))).sum := by
  classical
  change ∑ i, drawCost w i (request r i) = _
  rw [sum_request hd (drawCost w) (fun _ ↦ rfl)]
  apply congrArg List.sum (List.map_congr_left ?_)
  intro h _
  by_cases he : h.enter = h.exit <;> simp [drawCost, ticket, coreRun, he, wordEdges, edges]

private def tipCost : Option (V × V) → Multiset V
  | none => 0
  | some (a,b) => {a} + {b}

private def ports (h : Halt I V) : Multiset V := {h.enter} + {h.exit}

private theorem ends_linkOf (h k : Halt I V) : ends (linkOf h k) = {h.exit} + {k.enter} := by
  cases he : h.middle <;> simp only [linkOf, ends, he] <;> rfl

/-- Every port occurrence is counted: the outer two are the boundary, and
all the others occur once as an endpoint of the corresponding link. -/
private theorem all_ports (r : List (Halt I V)) :
    (r.map ports).sum = ((r.map Halt.enter).head?.toList : Multiset V) +
      ((r.map Halt.exit).getLast?.toList : Multiset V) + (linkWords r).bind ends := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    cases r with
    | nil => rfl
    | cons k t =>
      rw [List.map_cons, List.sum_cons, ih, links_step, Multiset.cons_bind, ends_linkOf]
      simp only [ports, List.map_cons, List.head?_cons, List.getLast?_cons_cons, Option.toList_some,
        Multiset.coe_singleton]
      ac_rfl

theorem tips_le [Fintype I] {C : I → Finset V} {lab : V → Label} {cp : Colored V} (hj : Journey C lab cp r) :
    (makeJob cp r).tips ≤ ends cp.2 + (linkWords r).bind ends := by
  classical
  change ∑ i, tipCost (request r i) ≤ _
  rw [sum_request hj.distinct (fun _ ↦ tipCost) (fun _ ↦ rfl)]
  calc
    _ ≤ (r.map ports).sum := by
      apply List.sum_le_sum
      intro h _
      by_cases he : h.enter = h.exit <;> simp [ticket, he, ports, tipCost]
    _ = _ := by rw [all_ports, hj.beginAt, hj.endAt, ends, ← Multiset.coe_add]; ac_rfl

end EG184.Routing.JourneySeal
