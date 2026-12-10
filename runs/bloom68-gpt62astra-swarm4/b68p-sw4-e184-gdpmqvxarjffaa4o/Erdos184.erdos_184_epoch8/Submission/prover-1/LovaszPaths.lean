import Mathlib

/-!
# Odd-degree path decompositions

`all_odd_path_decomposition` gives exactly `|V| / 2` edge-disjoint simple paths,
with every vertex an endpoint exactly once. More generally, `prescribed_paths` realizes
any endpoint counts of the right parity between one and the degree at each nonisolated
vertex (and zero at isolated vertices). `endpoint_congestion_two` takes the smallest
such counts. The graph need not be connected.

**Proof.** Start with the partition into single edges. To remove two surplus ends at `v`,
remove a path from `v` to `w` and reinsert its edges in order. With `x` the current vertex,
the current end multiset plus `{w}` equals the desired multiset for this step plus `{x}`.
To insert `xu`, split each path through `u` into its limbs on either side of `u`.
Reversing a limb swaps its far endpoint and its attachment vertex without changing its
internal edges or vertices. Search for a sequence of such swaps ending at a path avoiding
`u`, which can then be extended. If the search stops without such a path, its reached set
`S` has at least `|S|` ends by the multiset invariant, yet these would have to attach to
distinct vertices in `S \ {x}`. This proves the exchange and hence the reduction.

For the classical statement see Lovász, *On covering of graphs* (1968). The addibility
viewpoint also appears in the technical lemmas of *Towards Gallai's path decomposition
conjecture*, arXiv:1911.04546. Here the required exchange is proved directly.
-/

namespace LovaszPaths
open Multiset SimpleGraph
open scoped Classical

variable {V : Type*}

/-! ### The finite port exchange -/

/-- A limb `(a,b)` is attached at `a` and has free end `b`. Switching it attaches
it at `b` instead. The old attachment vertices are distinct. -/
private def newHead [DecidableEq V] (T : Finset V) (p : V × V) :=
  if p.1 ∈ T then p.2 else p.1

private lemma newHead_flip [DecidableEq V] {M : Multiset (V × V)}
    (hn : (M.map Prod.fst).Nodup) {a b : V} (hab : (a,b) ∈ M)
    {T : Finset V} (ha : a ∉ T) :
    M.map (newHead (insert a T)) + {a} = M.map (newHead T) + {b} := by
  obtain ⟨L, rfl⟩ := exists_cons_of_mem hab
  have hL : a ∉ L.map Prod.fst := (nodup_cons.mp (by simpa only [map_cons] using hn)).1
  have he : L.map (newHead (insert a T)) = L.map (newHead T) := by
    apply map_congr rfl
    intro p hp
    have hne : p.1 ≠ a := fun h ↦ hL (h ▸ mem_map_of_mem Prod.fst hp)
    simp [newHead, hne]
  simp only [map_cons, he]
  simp only [newHead, Finset.mem_insert_self, if_pos, ha, if_false,
    ← singleton_add]
  ac_rfl

/-- Find a sequence of independent flips that brings an available free path end
into play. `S` contains reached holes; each witness uses only flips within `S`.
If `S` stops growing with no free end, distinct old heads inject all its ends
into `S.erase x`, contradicting `mass`. -/
private lemma portExchange [Fintype V] [DecidableEq V] (M : Multiset (V × V)) (F : Multiset V)
    (x u : V) (hn : (M.map Prod.fst).Nodup) (hx : x ∉ M.map Prod.fst)
    (hu : u ∉ M.map Prod.fst) (hxu : x ≠ u)
    (mass : ∀ S : Finset V, x ∈ S → u ∉ S → (∀ a ∈ S, a = x ∨ a ∈ M.map Prod.fst) →
      S.card ≤ ((F + M.map Prod.snd).filter (· ∈ S)).card) :
    ∃ (T : Finset V) (y : V), y ∈ F ∧ M.map (newHead T) + {y} = M.map Prod.fst + {x} := by
  classical
  let Q (S : Finset V) : Prop := ∀ y ∈ S, ∃ T ⊆ S,
    M.map (newHead T) + {y} = M.map Prod.fst + {x}
  suffices grow : ∀ S : Finset V, x ∈ S → u ∉ S →
      (∀ a ∈ S, a = x ∨ a ∈ M.map Prod.fst) → Q S → _ by
    apply grow {x} (by simp) (by simpa using hxu.symm)
    · simp
    · intro y hy
      obtain rfl : y = x := by simpa using hy
      have he : newHead (∅ : Finset V) = Prod.fst := by funext p; simp [newHead]
      exact ⟨∅, Finset.empty_subset _, by rw [he]⟩
  intro S
  generalize hk : Fintype.card V - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro hxS huS hS hQ
    by_cases hit : ∃ y ∈ S, y ∈ F
    · obtain ⟨y, hy, hF⟩ := hit
      obtain ⟨T, -, he⟩ := hQ y hy
      exact ⟨T, y, hF, he⟩
    by_cases step : ∃ p ∈ M, p.2 ∈ S ∧ p.1 ∉ S
    · obtain ⟨⟨a,b⟩, hab, hb, ha⟩ := step
      have ham : a ∈ M.map Prod.fst := mem_map_of_mem _ hab
      have haU : u ≠ a := fun h ↦ hu (h ▸ ham)
      have newQ : Q (insert a S) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · obtain ⟨T, hT, he⟩ := hQ b hb
          exact ⟨insert y T, Finset.insert_subset_insert _ hT,
            (newHead_flip hn hab (fun hy ↦ ha (hT hy))).trans he⟩
        · obtain ⟨T, hT, he⟩ := hQ y hy
          exact ⟨T, hT.trans (Finset.subset_insert ..), he⟩
      have smaller : Fintype.card V - (insert a S).card < Fintype.card V - S.card := by
        have h := Finset.card_le_univ (insert a S)
        rw [Finset.card_insert_of_notMem ha] at h ⊢; omega
      -- Induct on the number of vertices not reached yet.
      exact ih _ (smaller.trans_eq hk) (insert a S) rfl (Finset.mem_insert_of_mem hxS) (by simp [haU, huS])
        (fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun e ↦ Or.inr (e ▸ ham)) (hS z)) newQ
    · have hf : F.filter (· ∈ S) = 0 := by
        apply eq_zero_of_forall_notMem
        intro y h; have hy := mem_filter.mp h; exact hit ⟨y, hy.2, hy.1⟩
      let L := M.filter (fun p ↦ p.2 ∈ S)
      have hL : L.map Prod.fst ≤ M.map Prod.fst := map_le_map (filter_le ..)
      have lt : (L.map Prod.fst) ≤ (S.erase x).val := by
        apply (le_iff_subset (nodup_of_le hL hn)).2
        intro a h
        obtain ⟨p, hp, rfl⟩ := mem_map.mp h
        obtain ⟨hm, hs⟩ := mem_filter.mp hp
        exact Finset.mem_erase.mpr ⟨fun e ↦ hx (e ▸ mem_map_of_mem Prod.fst hm),
          by_contra fun hnot ↦ step ⟨p, hm, hs, hnot⟩⟩
      have hcard := card_le_card lt
      have lb := mass S hxS huS hS
      simp only [filter_add, hf, zero_add, filter_map, card_map] at lb
      change S.card ≤ L.card at lb
      simp only [card_map, ← Finset.card_def, Finset.card_erase_of_mem hxS] at hcard
      have := Finset.card_pos.mpr ⟨_, hxS⟩
      omega

/-! ### Vertex words and limbs at a fixed vertex -/

/-- Unordered edges with multiplicities, in traversal order before quotienting. -/
def wordEdges : List V → Multiset (Sym2 V)
  | [] | [_] => 0
  | a :: b :: t => {s(a,b)} + wordEdges (b :: t)

/-- The two ends of a nonempty word, with multiplicity. -/
def wordEnds (p : List V) : Multiset V := (p.head?.toList : Multiset V) + p.getLast?.toList

/-- All paths used in a pack are simple and contain at least one edge. -/
def Good (p : List V) := p.Nodup ∧ 2 ≤ p.length

private lemma edges_snoc (p : List V) (a : V) : wordEdges (p ++ [a]) = wordEdges p +
    (p.getLast?.toList : Multiset V).map (fun b ↦ s(b,a)) := by
  induction p with
  | nil => simp [wordEdges]
  | cons b t ih =>
    cases t with
    | nil => simp [wordEdges]
    | cons c t =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, wordEdges, ih, List.getLast?_cons_cons, add_assoc]

private lemma edges_reverse (p : List V) : wordEdges p.reverse = wordEdges p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, edges_snoc, ih, List.getLast?_reverse]
    cases t with
    | nil => simp [wordEdges]
    | cons b t => simp [wordEdges, Sym2.eq_swap (a := b) (b := a), add_comm]

private lemma edges_center (l r : List V) (u : V) :
    wordEdges (l.reverse ++ u :: r) = wordEdges (u :: l) + wordEdges (u :: r) := by
  induction l generalizing r u with
  | nil => simp [wordEdges]
  | cons a t ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [ih (r := u :: r) (u := a)]
    cases t with
    | nil => simp [wordEdges, Sym2.eq_swap (a := a) (b := u)]
    | cons b t => simp [wordEdges, Sym2.eq_swap (a := a) (b := u), add_comm, add_left_comm, add_assoc]

private lemma ends_reverse (p : List V) : wordEnds p.reverse = wordEnds p := by
  simp [wordEnds, add_comm]

private lemma ends_center (l r : List V) (u : V) :
    wordEnds (l.reverse ++ u :: r) = {l.getLast?.getD u} + {r.getLast?.getD u} := by
  simp only [wordEnds, List.head?_append, List.head?_reverse, List.head?_cons, List.getLast?_append,
    List.getLast?_reverse]
  cases l with
  | nil => cases r <;> simp [List.getLast?_eq_some_getLast]
  | cons a l => cases r <;> simp [List.getLast?_eq_some_getLast]

private def port (l : List V) : Multiset (V × V) :=
  if h : l = [] then 0 else {(l.head h, l.getLast h)}

private def flipped [DecidableEq V] (T : Finset V) (l : List V) : List V :=
  if h : l = [] then [] else if l.head h ∈ T then l.reverse else l

private lemma flipped_perm [DecidableEq V] (T : Finset V) (l : List V) :
    (flipped T l).Perm l := by
  by_cases h : l = []
  · simp [flipped, h]
  · simp only [flipped, dif_neg h]; split <;> simp [List.reverse_perm]

private lemma limb_edges (u : V) (l : List V) :
    wordEdges (u :: l) = wordEdges l + ((port l).map Prod.fst).map (fun b ↦ s(u,b)) := by
  cases l <;> simp [port, wordEdges, add_comm]

private lemma flip_edges [DecidableEq V] (T : Finset V) (u : V) (l : List V) :
    wordEdges (u :: flipped T l) = wordEdges l + ((port l).map (newHead T)).map (fun b ↦ s(u,b)) := by
  by_cases h : l = []
  · simp [h, flipped, wordEdges, port]
  · rw [limb_edges]; simp only [flipped, dif_neg h]
    by_cases hi : l.head h ∈ T
    · simp [hi, edges_reverse, port, h, newHead]
    · simp [hi, port, h, newHead]

private lemma flip_ends [DecidableEq V] (T : Finset V) (u : V) (l : List V) :
    ({(flipped T l).getLast?.getD u} : Multiset V) + (port l).map (newHead T) =
    {l.getLast?.getD u} + (port l).map Prod.fst := by
  by_cases h : l = []
  · simp [h, flipped, port]
  · by_cases hi : l.head h ∈ T
    · simp [hi, flipped, port, h, newHead, List.getLast?_eq_some_getLast h,
        List.head?_eq_some_head h]
      exact cons_swap _ _ 0
    · simp [hi, flipped, port, h, newHead]

/-- A word missing `u`, or two limbs written outwards from `u`. -/
private inductive Frame (V : Type*)
  | free (p : List V)
  | hit (l r : List V)

namespace Frame

private def word (u : V) : Frame V → List V
  | .free p => p
  | .hit l r => l.reverse ++ u :: r

private def valid (u : V) (f : Frame V) := Good (f.word u) ∧
  match f with | .free p => u ∉ p | .hit _ _ => True

private def ports : Frame V → Multiset (V × V)
  | .free _ => 0
  | .hit l r => port l + port r

private def freeEnds : Frame V → Multiset V
  | .free p => wordEnds p
  | .hit _ _ => 0

private def pad (u : V) (l : List V) : Multiset V := if l = [] then {u} else 0

private def pads (u : V) : Frame V → Multiset V
  | .free _ => 0
  | .hit l r => pad u l + pad u r

private def rotate [DecidableEq V] (u : V) (T : Finset V) : Frame V → List V
  | .free p => p
  | .hit l r => (flipped T l).reverse ++ u :: flipped T r

private lemma rotate_perm [DecidableEq V] (u : V) (T : Finset V) (f : Frame V) :
    (f.rotate u T).Perm (f.word u) := by
  cases f with
  | free p => rfl
  | hit l r =>
    exact (((flipped T l).reverse_perm.trans (flipped_perm T l)).trans l.reverse_perm.symm).append
      ((flipped_perm T r).cons u)

private lemma rotate_good [DecidableEq V] {u : V} (T : Finset V) {f : Frame V} (hf : f.valid u) :
    Good (f.rotate u T) := by
  have h := f.rotate_perm u T
  exact ⟨h.nodup_iff.mpr hf.1.1, h.length_eq ▸ hf.1.2⟩

private lemma end_split (u : V) (f : Frame V) :
    wordEnds (f.word u) = f.freeEnds + f.ports.map Prod.snd + f.pads u := by
  cases f with
  | free p => simp [word, ports, freeEnds, pads]
  | hit l r =>
    have limb (p : List V) : ({p.getLast?.getD u} : Multiset V) = (port p).map Prod.snd + pad u p := by
      cases p <;> simp [port, pad, List.getLast?_eq_some_getLast]
    simp only [word, ends_center, limb, ports, freeEnds, pads, Multiset.map_add, zero_add]; ac_rfl

private lemma pads_mem {u y : V} {f : Frame V} (hy : y ∈ f.pads u) : y = u := by
  cases f with
  | free p => simp [pads] at hy
  | hit l r =>
    have aux (p : List V) (h : y ∈ pad u p) : y = u := by
      cases p with
      | nil => simpa [pad] using h
      | cons a p => simp [pad] at h
    exact (mem_add.mp hy).elim (aux l) (aux r)

private lemma spokes_le (u : V) (f : Frame V) :
    (f.ports.map Prod.fst).map (fun b ↦ s(u,b)) ≤ wordEdges (f.word u) := by
  cases f with
  | free p => simp [ports]
  | hit l r =>
    simp only [word, edges_center, limb_edges, ports, Multiset.map_add]
    exact add_le_add (le_add_self) (le_add_self)

private lemma rotate_edges [DecidableEq V] (u : V) (T : Finset V) (f : Frame V) :
    wordEdges (f.rotate u T) + (f.ports.map Prod.fst).map (fun b ↦ s(u,b)) =
    wordEdges (f.word u) + (f.ports.map (newHead T)).map (fun b ↦ s(u,b)) := by
  cases f with
  | free p => simp [rotate, word, ports]
  | hit l r =>
    simp only [rotate, word, edges_center, flip_edges]
    simp only [limb_edges, ports, Multiset.map_add]; ac_rfl

private lemma rotate_ends [DecidableEq V] (u : V) (T : Finset V) (f : Frame V) :
    wordEnds (f.rotate u T) + f.ports.map (newHead T) = wordEnds (f.word u) + f.ports.map Prod.fst := by
  cases f with
  | free p => simp [rotate, word, ports]
  | hit l r =>
    simp only [rotate, word, ends_center, ports, Multiset.map_add]
    simpa only [add_add_add_comm] using congrArg₂ (· + ·) (flip_ends T u l) (flip_ends T u r)

end Frame

private lemma frames_of (u : V) (D : Multiset (List V)) (hg : ∀ p ∈ D, Good p) :
    ∃ A : Multiset (Frame V), A.map (Frame.word u) = D ∧ ∀ f ∈ A, f.valid u := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, rfl, by simp⟩
  | cons p D ih =>
    obtain ⟨A, hA, hv⟩ := ih (fun q hq ↦ hg q (mem_cons_of_mem hq))
    have gp := hg p (mem_cons_self ..)
    obtain ⟨f, hf, h⟩ : ∃ f : Frame V, f.word u = p ∧ f.valid u := by
      by_cases hu : u ∈ p
      · obtain ⟨l,r,rfl,-⟩ := List.eq_append_cons_of_mem hu
        exact ⟨.hit l.reverse r, by simp [Frame.word], by simpa [Frame.valid, Frame.word] using gp⟩
      · exact ⟨.free p, rfl, gp, hu⟩
    exact ⟨f ::ₘ A, by simp [hA, hf], fun q hq ↦ (mem_cons.mp hq).elim (fun e ↦ e ▸ h) (hv q)⟩

private lemma orient_end {p : List V} {y : V} (hy : y ∈ wordEnds p) :
    ∃ t, (y :: t).Perm p ∧ wordEdges (y :: t) = wordEdges p ∧ wordEnds (y :: t) = wordEnds p := by
  simp only [wordEnds, mem_add, mem_coe, Option.mem_toList] at hy
  rcases hy with h | h
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
    exact ⟨t, .refl _, rfl, rfl⟩
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp (List.head?_reverse.trans h)
    exact ⟨t, ht ▸ p.reverse_perm, ht ▸ edges_reverse p, ht ▸ ends_reverse p⟩

private lemma extend_word {p : List V} {u y : V} (hg : Good p) (hn : u ∉ p) (hy : y ∈ wordEnds p) :
    ∃ q : List V, Good q ∧ wordEdges q = wordEdges p + {s(u,y)} ∧
    wordEnds q + {y} = wordEnds p + {u} := by
  obtain ⟨t, hp, he, hb⟩ := orient_end hy
  refine ⟨u :: y :: t, ⟨List.nodup_cons.mpr ⟨fun h ↦ hn (hp.mem_iff.mp h), hp.nodup_iff.mpr hg.1⟩,
    by simp⟩, by rw [wordEdges, he, add_comm], ?_⟩
  rw [← hb]; simp only [wordEnds, List.head?_cons, Option.toList_some, List.getLast?_cons_cons,
    Multiset.coe_singleton]; ac_rfl

private lemma extend_rotated [DecidableEq V] (u : V) (T : Finset V) (A : Multiset (Frame V))
    (hv : ∀ f ∈ A, f.valid u) {y : V} (hy : y ∈ A.bind Frame.freeEnds) :
    ∃ D' : Multiset (List V), (∀ p ∈ D', Good p) ∧
      D'.bind wordEdges = (A.map (Frame.rotate u T)).bind wordEdges + {s(u,y)} ∧
      D'.bind wordEnds + {y} = (A.map (Frame.rotate u T)).bind wordEnds + {u} := by
  obtain ⟨f, hf, hyf⟩ := mem_bind.mp hy
  obtain ⟨R, rfl⟩ := exists_cons_of_mem hf
  cases f with
  | hit l r => simp [Frame.freeEnds] at hyf
  | free p =>
    have hp := hv _ (mem_cons_self ..)
    obtain ⟨q, hg, he, hb⟩ := extend_word hp.1 hp.2 hyf
    let L := R.map (Frame.rotate u T)
    refine ⟨q ::ₘ L, ?_, ?_, ?_⟩
    · intro t ht
      rcases mem_cons.mp ht with rfl | hm
      · exact hg
      · obtain ⟨f, hf, rfl⟩ := mem_map.mp hm
        exact Frame.rotate_good T (hv _ (mem_cons_of_mem hf))
    · simp only [map_cons, cons_bind, he, Frame.rotate, L]; ac_rfl
    · simp only [map_cons, cons_bind, Frame.rotate, L]
      rw [add_right_comm, hb, add_right_comm]; rfl

private lemma binds_le {α β : Type*} (m : Multiset α) (f g : α → Multiset β) (h : ∀ a, f a ≤ g a) :
    m.bind f ≤ m.bind g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simpa only [cons_bind] using add_le_add (h a) ih

/-- Insert the unused edge `x→u` and move one end from `x` to `u`. The boundary
invariant allows just one debt, at `w`. Every live port vertex has a token in `B`. -/
private lemma absorb_edge [Fintype V] (D : Multiset (List V)) (x u w : V) (B : Multiset V)
    (hg : ∀ p ∈ D, Good p) (hn : (D.bind wordEdges).Nodup) (hxu : x ≠ u)
    (hmiss : s(u,x) ∉ D.bind wordEdges) (hloop : s(u,u) ∉ D.bind wordEdges)
    (heq : D.bind wordEnds + {w} = B + {x})
    (hlive : ∀ a, a = x ∨ s(u,a) ∈ D.bind wordEdges → a ∈ B) :
    ∃ D' : Multiset (List V), (∀ p ∈ D', Good p) ∧ D'.bind wordEdges = D.bind wordEdges + {s(u,x)} ∧
      D'.bind wordEnds + {w} = B + {u} := by
  classical
  obtain ⟨A, rfl, hv⟩ := frames_of u D hg
  let D := A.map (Frame.word u)
  let M := A.bind Frame.ports
  let F := A.bind Frame.freeEnds
  let spoke := fun a : V ↦ s(u,a)
  have hsub : (M.map Prod.fst).map spoke ≤ D.bind wordEdges := by
    simp only [D, M, spoke, Multiset.map_bind, Multiset.bind_map]
    exact binds_le _ _ _ (Frame.spokes_le u)
  have old_nodup : (M.map Prod.fst).Nodup := Nodup.of_map spoke (nodup_of_le hsub hn)
  have spoke_mem {a : V} (ha : a ∈ M.map Prod.fst) : s(u,a) ∈ D.bind wordEdges :=
    mem_of_le hsub (mem_map_of_mem spoke ha)
  have hend : D.bind wordEnds = F + M.map Prod.snd + A.bind (Frame.pads u) := by
    simp only [D, F, M, Multiset.bind_map, Multiset.map_bind, ← bind_add]
    exact Multiset.bind_congr fun f _ ↦ f.end_split u
  obtain ⟨T, y, hy, hs⟩ := portExchange M F x u old_nodup (fun h ↦ hmiss (spoke_mem h))
      (fun h ↦ hloop (spoke_mem h)) hxu (by
    intro S hxS huS hS
    have hpad : (A.bind (Frame.pads u)).filter (· ∈ S) = 0 := filter_eq_nil.mpr (by
      intro a ha; obtain ⟨f, -, hh⟩ := mem_bind.mp ha; exact Frame.pads_mem hh ▸ huS)
    have hB : S.val ≤ B.filter (· ∈ S) := (le_iff_subset S.nodup).mpr (by
      intro a ha; exact mem_filter.mpr ⟨hlive a ((hS a ha).imp id spoke_mem), ha⟩)
    change D.bind wordEnds + {w} = _ at heq
    have hfc := congrArg (fun m : Multiset V ↦ (m.filter (· ∈ S)).card) heq
    rw [hend] at hfc
    simp only [filter_add, hpad, add_zero, card_add, filter_singleton, if_pos hxS, card_singleton] at hfc
    have hbc : S.card ≤ (B.filter (· ∈ S)).card := card_le_card hB
    rw [filter_add, card_add]
    by_cases hwS : w ∈ S
    · rw [if_pos hwS, card_singleton] at hfc; omega
    · rw [if_neg hwS, show (∅ : Multiset V).card = 0 from rfl] at hfc; omega)
  let R := A.map (Frame.rotate u T)
  have edge_bal : R.bind wordEdges + (M.map Prod.fst).map spoke =
      D.bind wordEdges + (M.map (newHead T)).map spoke := by
    simp only [D, R, M, spoke, Multiset.bind_map, Multiset.map_bind, ← bind_add]
    exact Multiset.bind_congr fun f _ ↦ f.rotate_edges u T
  have end_bal : R.bind wordEnds + M.map (newHead T) = D.bind wordEnds + M.map Prod.fst := by
    simp only [D, R, M, Multiset.bind_map, Multiset.map_bind, ← bind_add]
    exact Multiset.bind_congr fun f _ ↦ f.rotate_ends u T
  obtain ⟨D', hD', hed, hen⟩ := extend_rotated u T A hv hy
  change D'.bind wordEdges = R.bind wordEdges + {spoke y} at hed
  change D'.bind wordEnds + {y} = R.bind wordEnds + {u} at hen
  refine ⟨D', hD', ?_, ?_⟩
  · have hh := congrArg (map spoke) hs
    simp only [Multiset.map_add, map_singleton] at hh
    change D'.bind wordEdges = D.bind wordEdges + {spoke x}
    rw [hed]; apply add_right_cancel (b := (M.map Prod.fst).map spoke)
    rw [add_right_comm, edge_bal, add_assoc, hh, ← add_assoc, add_right_comm]
  · change D.bind wordEnds + {w} = _ at heq
    ext a
    have h₁ := congrArg (count a) hen
    have h₂ := congrArg (count a) end_bal
    have h₃ := congrArg (count a) hs
    have h₄ := congrArg (count a) heq
    simp only [count_add] at h₁ h₂ h₃ h₄ ⊢; omega

/-! ### Eliminating a pair of surplus ends -/

private lemma absorb_word [Fintype V] (E : Multiset (Sym2 V)) (B : Multiset V)
    (hn : E.Nodup) (hl : ∀ a, s(a,a) ∉ E) (live : ∀ a b, s(a,b) ∈ E → a ∈ B)
    (D : Multiset (List V)) (x w : V) (t : List V) (hg : ∀ p ∈ D, Good p)
    (ht : D.bind wordEdges + wordEdges (x :: t) = E) (hw : (x :: t).getLast (by simp) = w)
    (hb : D.bind wordEnds + {w} = B + {x}) :
    ∃ D' : Multiset (List V), (∀ p ∈ D', Good p) ∧ D'.bind wordEdges = E ∧ D'.bind wordEnds = B := by
  induction t generalizing D x with
  | nil =>
    obtain rfl : x = w := hw
    exact ⟨D, hg, by simpa [wordEdges] using ht, add_right_cancel hb⟩
  | cons u t ih =>
    have ht' : s(u,x) ::ₘ (D.bind wordEdges + wordEdges (u :: t)) = E := by
      rw [← ht, wordEdges, ← singleton_add, Sym2.eq_swap (a := u) (b := x)]; ac_rfl
    have hx := ht' ▸ mem_cons_self s(u,x) (D.bind wordEdges + wordEdges (u :: t))
    have hs : D.bind wordEdges ≤ E := by
      rw [← ht]; exact le_self_add
    have hxu : x ≠ u := fun h ↦ hl u (h ▸ hx)
    have hnot := (nodup_cons.mp (ht' ▸ hn : (s(u,x) ::ₘ _).Nodup)).1
    obtain ⟨A, hA, ha, hab⟩ := absorb_edge D x u w B hg (nodup_of_le hs hn) hxu
      (fun h ↦ hnot (mem_add.mpr (Or.inl h))) (fun h ↦ hl u (mem_of_le hs h)) hb (by
        intro a ha; rcases ha with rfl | ha
        · exact live _ _ (Sym2.eq_swap ▸ hx)
        · exact live _ _ (Sym2.eq_swap ▸ mem_of_le hs ha))
    apply ih A u hA _ hw hab
    rw [ha, ← ht', ← singleton_add]; ac_rfl

/-- Starting with a simple edge partition whose end multiset is `B + K + K`,
remove pairs until exactly `B` remains. No live vertex may have zero budget in `B`. -/
private lemma reduce_surplus [Fintype V] (E : Multiset (Sym2 V)) (B K : Multiset V)
    (hn : E.Nodup) (hl : ∀ a, s(a,a) ∉ E) (live : ∀ a b, s(a,b) ∈ E → a ∈ B)
    (D : Multiset (List V)) (hg : ∀ p ∈ D, Good p) (ht : D.bind wordEdges = E)
    (hb : D.bind wordEnds = B + K + K) :
    ∃ D' : Multiset (List V), (∀ p ∈ D', Good p) ∧ D'.bind wordEdges = E ∧ D'.bind wordEnds = B := by
  classical
  induction K using Multiset.induction_on generalizing D with
  | empty => exact ⟨D, hg, ht, by simpa using hb⟩
  | cons v K ih =>
    have hv : v ∈ D.bind wordEnds := by simp [hb]
    obtain ⟨p, hp, hvp⟩ := mem_bind.mp hv
    obtain ⟨R, rfl⟩ := exists_cons_of_mem hp
    obtain ⟨t, -, he, hend⟩ := orient_end hvp
    let w := (v :: t).getLast (by simp)
    have ends : wordEnds p = {v} + {w} := by
      rw [← hend]; simp [wordEnds, List.getLast?_eq_some_getLast, w]
    have hsmall : R.bind wordEnds + {w} = B + K + K + {v} := by
      rw [cons_bind, ends] at hb
      ext a
      have h := congrArg (count a) hb
      simp only [← singleton_add, count_add] at h ⊢; omega
    obtain ⟨A, hA, heA, hbA⟩ := absorb_word E (B + K + K) hn hl
      (fun a b h ↦ mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (live a b h))))) R v w t
      (fun p hp ↦ hg p (mem_cons_of_mem hp))
      (by rw [he, add_comm, ← cons_bind, ht]) rfl hsmall
    exact ih A hA heA hbA

/-! ### Starting with the singleton-edge partition -/

private noncomputable def edgeWord (e : Sym2 V) : List V := [e.out.1, e.out.2]

private lemma edgeWord_spec (e : Sym2 V) : s(e.out.1, e.out.2) = e := e.out_eq

private lemma edgeWord_edges (e : Sym2 V) : wordEdges (edgeWord e) = {e} := by
  simp [edgeWord, wordEdges, edgeWord_spec]

private lemma edgeWord_good (G : SimpleGraph V) {e : Sym2 V} (h : e ∈ G.edgeSet) : Good (edgeWord e) := by
  have ha : G.Adj e.out.1 e.out.2 := by change s(e.out.1,e.out.2) ∈ G.edgeSet; rwa [edgeWord_spec e]
  simp [Good, edgeWord, ha.ne]

private lemma edgeWord_ends_count [DecidableEq V] (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (v : V) : (wordEnds (edgeWord e)).count v = if v ∈ e then 1 else 0 := by
  have ha : G.Adj e.out.1 e.out.2 := by change s(e.out.1,e.out.2) ∈ G.edgeSet; rwa [edgeWord_spec e]
  have hm : v ∈ e ↔ v = e.out.1 ∨ v = e.out.2 := by
    conv_lhs => rw [← edgeWord_spec e]
    exact Sym2.mem_iff
  simp only [edgeWord, wordEnds, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.toList_some, coe_singleton, count_add, count_singleton, hm]
  have := ha.ne; split_ifs <;> grind

private lemma initial_count [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.edgeFinset.val.map edgeWord).bind wordEnds).count v = G.degree v := by
  classical
  rw [Multiset.bind_map, count_bind, ← Finset.sum_eq_multiset_sum, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun e he ↦ edgeWord_ends_count G (mem_edgeFinset.mp he) v

private noncomputable def tokens [Fintype V] (b : V → ℕ) : Multiset V :=
  (Finsupp.equivFunOnFinite.symm b).toMultiset

private lemma count_tokens [Fintype V] [DecidableEq V] (b : V → ℕ) (v : V) :
    (tokens b).count v = b v := by simp [tokens]

/-- Prescribe positive endpoint counts at every nonisolated vertex, up to degree
and with the same parity as degree. Edge equality is multiset equality: neither
missing edges nor repeated edges are allowed. -/
theorem prescribed_path_words [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (hle : ∀ v, b v ≤ G.degree v) (hpar : ∀ v, Even (G.degree v - b v))
    (hpos : ∀ v, 0 < G.degree v → 0 < b v) :
    ∃ D : Multiset (List V), (∀ p ∈ D, Good p) ∧ D.bind wordEdges = G.edgeFinset.val ∧
      ∀ v, (D.bind wordEnds).count v = b v := by
  classical
  let D := G.edgeFinset.val.map edgeWord
  let B := tokens b
  let K := tokens (fun v ↦ (G.degree v - b v) / 2)
  have hgood : ∀ p ∈ D, Good p := by
    intro p hp; obtain ⟨e, he, rfl⟩ := mem_map.mp hp
    exact edgeWord_good G (mem_edgeFinset.mp he)
  have hed : D.bind wordEdges = G.edgeFinset.val := by
    simp only [D, Multiset.bind_map, edgeWord_edges]
    exact (Multiset.bind_singleton _ (id : Sym2 V → Sym2 V)).trans (Multiset.map_id _)
  have hends : D.bind wordEnds = B + K + K := by
    ext v
    simp only [D, initial_count, B, K, count_add, count_tokens]
    obtain ⟨j, hj⟩ := hpar v; have := hle v; omega
  obtain ⟨A, hg, he, hb⟩ := reduce_surplus G.edgeFinset.val B K G.edgeFinset.nodup
    (fun a h ↦ G.loopless.irrefl a (mem_edgeFinset.mp h))
    (fun a c h ↦ count_pos.mp (by
      rw [show B.count a = b a from count_tokens ..]
      exact hpos a ((G.degree_pos_iff_exists_adj a).mpr ⟨c, mem_edgeFinset.mp h⟩)))
    D hgood hed hends
  exact ⟨A, hg, he, by intro v; rw [hb]; exact count_tokens ..⟩

/-! ### Indexed decompositions into actual `SimpleGraph.Walk.IsPath` paths -/

/-- An oriented, nontrivial simple path of `G`. -/
structure Piece (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  isPath : walk.IsPath
  distinct : src ≠ dst

/-- The vertex is one of the two (distinct) endpoints. -/
def Piece.IsEnd {G : SimpleGraph V} (P : Piece G) (v : V) : Prop := v = P.src ∨ v = P.dst

private lemma chain_of_edges (G : SimpleGraph V) (p : List V)
    (hp : ∀ e ∈ wordEdges p, e ∈ G.edgeSet) : p.IsChain G.Adj := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    cases p with
    | nil => exact .singleton a
    | cons b t =>
      exact .cons_cons (hp s(a,b) (by simp [wordEdges]))
        (ih (fun e he ↦ hp e (mem_add.mpr (Or.inr he))))

private lemma edges_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    wordEdges p.support = (p.edges : Multiset (Sym2 V)) := by
  induction p with
  | nil => rfl
  | @cons a b c ha p ih =>
    have head : wordEdges (a :: p.support) = {s(a,b)} + wordEdges p.support := by cases p <;> rfl
    rw [Walk.support_cons, head, ih, singleton_add]; rfl

private lemma realize_word (G : SimpleGraph V) (p : List V) (hg : Good p)
    (hp : ∀ e ∈ wordEdges p, e ∈ G.edgeSet) :
    ∃ P : Piece G, (P.walk.edges : Multiset (Sym2 V)) = wordEdges p ∧
      ({P.src} + {P.dst} : Multiset V) = wordEnds p := by
  have hn : p ≠ [] := by rintro rfl; simp [Good] at hg
  let w := Walk.ofSupport p hn (chain_of_edges G p hp)
  have hs : w.support = p := Walk.support_ofSupport ..
  have he : p.head hn ≠ p.getLast hn := by
    intro h; obtain ⟨x, rfl⟩ := (List.Nodup.head_eq_getLast_iff hn hg.1).mp h
    simp [Good] at hg
  refine ⟨⟨_, _, w, w.isPath_def.mpr (by rw [hs]; exact hg.1), he⟩, ?_, ?_⟩
  · change (w.edges : Multiset (Sym2 V)) = _; rw [← edges_support, hs]
  · simp [wordEnds, List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn]

private lemma ends_card (D : Multiset (List V)) (hD : ∀ p ∈ D, Good p) :
    (D.bind wordEnds).card = 2 * D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons p D ih =>
    have hp := hD p (mem_cons_self ..)
    have hn : p ≠ [] := by rintro rfl; simp [Good] at hp
    simp only [cons_bind, card_add, ih (fun q hq ↦ hD q (mem_cons_of_mem hq)), card_cons]
    simp [wordEnds, List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn]; omega

private lemma sum_index_count {W : Type*} [DecidableEq W] (D : Multiset (List V))
    (f : List V → Multiset W) (x : W) :
    ∑ i : Fin D.toList.length, (f (D.toList.get i)).count x = (D.bind f).count x := by
  have he : (Finset.univ : Finset (Fin D.toList.length)).val.map D.toList.get = D := by
    change ((List.map D.toList.get (List.finRange D.toList.length)) : Multiset (List V)) = _
    rw [List.map_get_finRange, coe_toList]
  conv_rhs => rw [← he, Multiset.bind_map, count_bind]
  rfl

/-- A simple path partition with any admissible positive prescribed endpoint
counts. The `∃!` quantifies over path indices, so the coverage is edge-disjoint. -/
theorem prescribed_paths [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (hle : ∀ v, b v ≤ G.degree v) (hpar : ∀ v, Even (G.degree v - b v))
    (hpos : ∀ v, 0 < G.degree v → 0 < b v) :
    ∃ (k : ℕ) (P : Fin k → Piece G),
      2 * k = ∑ v, b v ∧
      (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).walk.edges) ∧
      ∀ v, (Finset.univ.filter fun i ↦ (P i).IsEnd v).card = b v := by
  classical
  obtain ⟨D, hD, hed, hend⟩ := prescribed_path_words G b hle hpar hpos
  let word := D.toList.get
  have hm (i : Fin D.toList.length) : word i ∈ D := mem_toList.mp (D.toList.get_mem i)
  have hreal (i : Fin D.toList.length) := realize_word G (word i) (hD _ (hm i)) (by
    intro e he; apply mem_edgeFinset.mp; change e ∈ G.edgeFinset.val
    rw [← hed]; exact mem_of_le (le_bind D (hm i)) he)
  choose P heP hbP using hreal
  refine ⟨_, P, ?_, ?_, ?_⟩
  · rw [length_toList, ← ends_card D hD]
    simpa only [← hend] using (sum_count_eq_card (m := D.bind wordEnds) (s := Finset.univ)
      (by simp)).symm
  · intro e he
    rw [Fintype.existsUnique_iff_card_one, Finset.card_filter]
    calc
      _ = ∑ i, (wordEdges (word i)).count e := Finset.sum_congr rfl (by
        intro i _
        rw [← heP]
        by_cases h : e ∈ (P i).walk.edges
        · rw [if_pos h, count_eq_one_of_mem (by exact (P i).isPath.isTrail.edges_nodup) (mem_coe.mpr h)]
        · rw [if_neg h, count_eq_zero.mpr (by simpa using h)])
      _ = _ := (sum_index_count D wordEdges e).trans (hed ▸ count_eq_one_of_mem G.edgeFinset.nodup
        (mem_edgeFinset.mpr he))
  · intro v; rw [Finset.card_filter]
    calc
      _ = ∑ i, (wordEnds (word i)).count v := Finset.sum_congr rfl (by
        intro i _
        rw [← hbP, count_add, count_singleton, count_singleton]
        have h := (P i).distinct
        simp only [Piece.IsEnd]; split_ifs <;> grind)
      _ = _ := (sum_index_count D wordEnds v).trans (hend v)

/-- **All-odd case of Lovász's path decomposition theorem.** Exactly `n / 2`
nontrivial simple paths partition the edges, and each vertex is an endpoint
of exactly one of them. No connectivity or nonempty-vertex assumption. -/
theorem all_odd_path_decomposition [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v, Odd (G.degree v)) :
    ∃ P : Fin (Fintype.card V / 2) → Piece G,
      (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).walk.edges) ∧ (∀ v, ∃! i, (P i).IsEnd v) := by
  classical
  obtain ⟨k, P, hk, he, hb⟩ := prescribed_paths G (fun _ ↦ 1)
    (fun v ↦ by have := Nat.odd_iff.mp (hodd v); omega)
    (fun v ↦ by rw [Nat.even_iff]; have := Nat.odd_iff.mp (hodd v); omega) (by simp)
  have hk' : k = Fintype.card V / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hk; omega
  subst k
  exact ⟨P, he, fun v ↦ (Fintype.existsUnique_iff_card_one _).mpr (hb v)⟩

/-- Instance-independent version: finiteness alone suffices. The degree of `v`
is the cardinality of its neighbor set, with no decision procedure in the statement. -/
theorem all_odd_path_decomposition_of_finite [Finite V] (G : SimpleGraph V)
    (hodd : ∀ v, Odd (G.neighborSet v).ncard) :
    ∃ P : Fin (Nat.card V / 2) → Piece G,
      (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).walk.edges) ∧ (∀ v, ∃! i, (P i).IsEnd v) := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  apply all_odd_path_decomposition G
  intro v; rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]; exact hodd v

/-- Without a parity hypothesis one still needs no exceptional edges: there is
an edge partition into at most `n` simple paths, with endpoint congestion at most two. -/
theorem endpoint_congestion_two [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (P : Fin k → Piece G), k ≤ Fintype.card V ∧
      (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).walk.edges) ∧
      ∀ v, (Finset.univ.filter fun i ↦ (P i).IsEnd v).card ≤ 2 := by
  classical
  let b (v : V) := if G.degree v = 0 then 0 else if Odd (G.degree v) then 1 else 2
  obtain ⟨k, P, hk, he, hb⟩ := prescribed_paths G b
    (fun v ↦ by simp only [b, Nat.odd_iff]; split_ifs <;> omega)
    (fun v ↦ by simp only [b, Nat.odd_iff, Nat.even_iff]; split_ifs <;> omega)
    (fun v h ↦ by simp only [b]; split_ifs <;> omega)
  have h₂ (v : V) : b v ≤ 2 := by dsimp [b]; split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ h₂ v)
  simp at hsum
  exact ⟨k, P, by omega, he, fun v ↦ (hb v).le.trans (h₂ v)⟩

end LovaszPaths
