import Submission.FramesFragments

/-!
# Expanding the visits of a child cycle

`expand` is dual to `ofFragments`: **between** successive blocks the edges are fixed;
**within** each block every consecutive pair is a gap. `Visits n` specializes this to the
quotient lift, with one arrival and one departure port for each of the `n` child positions.
`ofVisits` collapses equal ports, so they are prescribed exactly once and have no request.
Distinct child positions need disjoint real ports. For a child word `c`, take `n := c.length`.

`Visits.ofLists` accepts lists of length one or two. `Visits.gapEquiv` indexes requests by
just the nontrivial visits, while `ofVisits_fixedEdges_map` permits lifting the actual child
edge multiset through an edge map. Restricted vertex bounds count trivial visits too.
-/

namespace EG184.Frame

variable {n : ℕ}

/-- Expand each position of a cyclic word to a nonempty block of real prescribed vertices.
The child edges run between blocks. Unlike `ofFragments`, these positions are **not** gaps. -/
def expand (B : Blocks n) (hn : B.verts.Nodup) (h₂ : 2 ≤ n) : Frame where
  verts := B.verts
  nodup := hn
  two_le := h₂.trans B.le_length
  gaps := B.boundariesᶜ

theorem expand_fixedEdges (B : Blocks n) (hn : B.verts.Nodup) (h₂ : 2 ≤ n) :
    (expand B hn h₂).fixedEdges = ∑ i, {ed (B.last i) (B.head (next i))} := by
  change ∑ a ∈ B.boundariesᶜᶜ, ({ed (B.verts.get a) (B.verts.get (next a))} : Multiset Edge) = _
  rw [compl_compl, B.boundary_edges]

/-- General local criterion, valid for expansions of any block sizes. -/
theorem expand_gap_iff (B : Blocks n) (hn : B.verts.Nodup) (h₂ : 2 ≤ n)
    (i : Fin n) (k : Fin ((B.tail i).length + 1)) :
    B.place i k ∈ (expand B hn h₂).gaps ↔ k ≠ Fin.last (B.tail i).length := by
  change _ ∈ B.boundariesᶜ ↔ _
  rw [Finset.mem_compl, B.place_mem_boundaries_iff]

/-- Actual incoming and outgoing ports in cyclic child order. Unchanged or trivial positions
have `arrive i = depart i`; only *different* child positions must have disjoint port sets. -/
structure Visits (n : ℕ) where
  arrive : Fin n → ℕ
  depart : Fin n → ℕ
  separate : Pairwise fun i j => Disjoint ({arrive i, depart i} : Finset ℕ) {arrive j, depart j}

namespace Visits

variable (V : Visits n)

/-- Ports of the visit as a set; used for forbidden-set and load bounds. -/
def ports (i : Fin n) : Finset ℕ := {V.arrive i, V.depart i}

/-- Word layout: `[arrival]` or `[arrival, departure]`. -/
def blocks : Blocks n := ⟨V.arrive, fun i => if V.arrive i = V.depart i then [] else [V.depart i]⟩

/-- Positions (in the child word) which ask for a path. -/
def nontrivial : Finset (Fin n) := Finset.univ.filter fun i => V.arrive i ≠ V.depart i

@[simp] theorem mem_nontrivial {i : Fin n} : i ∈ V.nontrivial ↔ V.arrive i ≠ V.depart i := by
  simp [nontrivial]

@[simp] theorem blocks_head (i : Fin n) : V.blocks.head i = V.arrive i := rfl

@[simp] theorem blocks_last (i : Fin n) : V.blocks.last i = V.depart i := by
  by_cases h : V.arrive i = V.depart i <;> simp [Blocks.last_eq_getLast, Blocks.part, blocks, h]

@[simp] theorem part_toFinset (i : Fin n) : (V.blocks.part i).toFinset = V.ports i := by
  by_cases h : V.arrive i = V.depart i <;> simp [Blocks.part, blocks, ports, h]

theorem blocks_nodup : V.blocks.verts.Nodup := by
  apply Blocks.nodup_verts
  · intro i; by_cases h : V.arrive i = V.depart i <;> simp [Blocks.part, blocks, h]
  · intro i j hij
    rw [← List.disjoint_toFinset_iff_disjoint, part_toFinset, part_toFinset]; exact V.separate hij

@[simp] theorem mem_verts {v : ℕ} : v ∈ V.blocks.verts ↔ ∃ i, v ∈ V.ports i := by
  simp only [Blocks.mem_verts, ← V.part_toFinset, List.mem_toFinset]

theorem length_verts : V.blocks.verts.length = n + V.nontrivial.card := by
  rw [Blocks.length_verts_eq, nontrivial, Finset.card_filter]; congr 1
  apply Finset.sum_congr rfl; intro i _
  by_cases h : V.arrive i = V.depart i <;> simp [blocks, h]

private theorem word_of_ports (l : List ℕ) (hne : l ≠ []) (hs : l.Nodup) (hl : l.length ≤ 2) :
    l.head hne :: (if l.head hne = l.getLast hne then [] else [l.getLast hne]) = l := by
  cases l with
  | nil => contradiction
  | cons x t =>
    cases t with
    | nil => simp
    | cons y u =>
      have hempty : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst u
      have hxy : x ≠ y := by simpa using hs
      simp [hxy]

/-- If the input is already in list form, keep its order, not a toFinset enumeration.
The hypotheses rule out dropping intermediate or repeated vertices. -/
def ofLists (p : Fin n → List ℕ) (hne : ∀ i, p i ≠ []) (hshort : ∀ i, (p i).length ≤ 2)
    (hs : ∀ i, (p i).Nodup) (hd : Pairwise fun i j => (p i).Disjoint (p j)) : Visits n where
  arrive i := (p i).head (hne i)
  depart i := (p i).getLast (hne i)
  separate := by
    have eq (i : Fin n) : ({(p i).head (hne i), (p i).getLast (hne i)} : Finset ℕ) = (p i).toFinset := by
      have h := congrArg List.toFinset (word_of_ports _ (hne i) (hs i) (hshort i))
      by_cases he : (p i).head (hne i) = (p i).getLast (hne i) <;> simpa [he] using h
    intro i j hij
    rw [eq, eq]; exact List.disjoint_toFinset_iff_disjoint.mpr (hd hij)

/-- For simple lists of size at most two, reconstructing from their two ports is exact. -/
@[simp] theorem ofLists_part (p : Fin n → List ℕ) (hne : ∀ i, p i ≠ []) (hshort : ∀ i, (p i).length ≤ 2)
    (hs : ∀ i, (p i).Nodup) (hd : Pairwise fun i j => (p i).Disjoint (p j)) (i : Fin n) :
    (ofLists p hne hshort hs hd).blocks.part i = p i := word_of_ports _ (hne i) (hs i) (hshort i)

@[simp] theorem ofLists_verts (p : Fin n → List ℕ) (hne : ∀ i, p i ≠ []) (hshort : ∀ i, (p i).length ≤ 2)
    (hs : ∀ i, (p i).Nodup) (hd : Pairwise fun i j => (p i).Disjoint (p j)) :
    (ofLists p hne hshort hs hd).blocks.verts = (List.ofFn p).flatten := by
  rw [Blocks.verts, show (ofLists p hne hshort hs hd).blocks.part = p from funext (ofLists_part p hne hshort hs hd)]

end Visits

variable (V : Visits n) (h₂ : 2 ≤ n)

/-- The quotient lift frame, indexed by the child cycle positions. -/
def ofVisits : Frame := expand V.blocks V.blocks_nodup h₂

@[simp] theorem ofVisits_mem_verts {v : ℕ} : v ∈ (ofVisits V h₂).verts ↔ ∃ i, v ∈ V.ports i := V.mem_verts

theorem ofVisits_fixedEdges : (ofVisits V h₂).fixedEdges = ∑ i, {ed (V.depart i) (V.arrive (next i))} := by
  simp only [ofVisits, expand_fixedEdges, V.blocks_head, V.blocks_last]

@[simp] theorem ofVisits_card_fixedEdges : (ofVisits V h₂).fixedEdges.card = n := by
  simp [ofVisits_fixedEdges, Multiset.card_sum]

/-- The number of requests is the number of unequal pairs of real ports, not the child length. -/
@[simp] theorem ofVisits_card_gaps : (ofVisits V h₂).gaps.card = V.nontrivial.card := by
  change V.blocks.boundariesᶜ.card = _
  simp [Finset.card_compl, V.length_verts]

@[simp] theorem ofVisits_length : (ofVisits V h₂).verts.length = n + V.nontrivial.card := V.length_verts

theorem ofVisits_length_bounds : n ≤ (ofVisits V h₂).verts.length ∧ (ofVisits V h₂).verts.length ≤ 2*n := by
  have hc : V.nontrivial.card ≤ n := by simpa using Finset.card_le_univ V.nontrivial
  rw [ofVisits_length]; omega

theorem ofVisits_card_gaps_le (P : Finset (Fin n)) (hp : V.nontrivial ⊆ P) :
    (ofVisits V h₂).gaps.card ≤ P.card := by rw [ofVisits_card_gaps]; exact Finset.card_le_card hp

/-- The unique gap of a nontrivial visit, between its arrival and departure. -/
def Visits.gap (i : ↥V.nontrivial) : (ofVisits V h₂).Gap := by
  refine ⟨V.blocks.start i, (expand_gap_iff V.blocks V.blocks_nodup h₂ i 0).mpr ?_⟩
  intro h
  have he := congrArg Fin.val h
  simp [Visits.blocks, V.mem_nontrivial.mp i.prop] at he

/-- All gaps are of this form, with no routing at equal-port visits. -/
noncomputable def Visits.gapEquiv : ↥V.nontrivial ≃ (ofVisits V h₂).Gap :=
  Equiv.ofBijective (V.gap h₂) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Subtype.ext (V.blocks.start_injective (congrArg Subtype.val h)), by
      simp only [Gap, Fintype.card_coe, ofVisits_card_gaps]⟩

@[simp] theorem Visits.gapEquiv_apply (i : ↥V.nontrivial) : V.gapEquiv h₂ i = V.gap h₂ i := rfl

@[simp] theorem Visits.gap_src (i : ↥V.nontrivial) :
    (ofVisits V h₂).src (V.gap h₂ i) = V.arrive i := V.blocks.get_start i

@[simp] theorem Visits.gap_dst (i : ↥V.nontrivial) : (ofVisits V h₂).dst (V.gap h₂ i) = V.depart i := by
  have hlen : (V.blocks.tail i).length = 1 := by simp [Visits.blocks, V.mem_nontrivial.mp i.prop]
  let k : Fin (V.blocks.tail i).length := ⟨0, by omega⟩
  have hlast : k.succ = Fin.last (V.blocks.tail i).length := Fin.ext hlen.symm
  change V.blocks.verts.get (next (V.blocks.place i k.castSucc)) = _
  rw [Blocks.next_place_castSucc, hlast]; exact (V.blocks.get_stop i).trans (V.blocks_last i)

/-- End load is contributed only by nontrivial visits and with their original orientation. -/
theorem ofVisits_end_sum {M : Type*} [AddCommMonoid M] (s t : ℕ → M) :
    ∑ g : (ofVisits V h₂).Gap, (s ((ofVisits V h₂).src g) + t ((ofVisits V h₂).dst g)) =
      ∑ i ∈ V.nontrivial, (s (V.arrive i) + t (V.depart i)) := by
  calc _ = ∑ i : ↥V.nontrivial, (s (V.arrive i) + t (V.depart i)) := by
         rw [← (V.gapEquiv h₂).sum_comp (fun g => s ((ofVisits V h₂).src g) + t ((ofVisits V h₂).dst g))]
         simp only [Visits.gapEquiv_apply, Visits.gap_src, Visits.gap_dst]
       _ = _ := (Finset.sum_subtype (p := fun i => i ∈ V.nontrivial) V.nontrivial (fun _ => Iff.rfl)
         (fun i => s (V.arrive i) + t (V.depart i))).symm

/-- Exact forbidden-set size, including the singleton block of a trivial visit. -/
theorem ofVisits_card_prescribed_inter (A : Finset ℕ) :
    ((ofVisits V h₂).verts.toFinset ∩ A).card = ∑ i, (V.ports i ∩ A).card := by
  change (V.blocks.verts.toFinset ∩ A).card = _
  simp only [Blocks.card_inter_verts _ V.blocks_nodup, V.part_toFinset]

/-- Charge the `A`-vertices of ordinary visits to `T`, and at most two per visit in `P`
(e.g. the visited proxies). This does not charge exterior vertices outside `A`. -/
theorem ofVisits_prescribed_bound (A T : Finset ℕ) (P : Finset (Fin n))
    (h : ∀ i ∉ P, V.ports i ∩ A ⊆ T) :
    ((ofVisits V h₂).verts.toFinset ∩ A).card ≤ T.card + 2*P.card := by
  have hs : (ofVisits V h₂).verts.toFinset ∩ A ⊆ T ∪ P.biUnion V.ports := by
    intro v hv
    obtain ⟨hv, ha⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, hi⟩ := (ofVisits_mem_verts V h₂).mp (List.mem_toFinset.mp hv)
    by_cases hp : i ∈ P
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hp, hi⟩)
    · exact Finset.mem_union_left _ (h i hp (Finset.mem_inter.mpr ⟨hi, ha⟩))
  refine (Finset.card_le_card hs).trans <| (Finset.card_union_le ..).trans <| Nat.add_le_add_left ?_ _
  refine Finset.card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using P.sum_le_card_nsmul (fun i => (V.ports i).card) 2 (fun _ _ => Finset.card_le_two)

/-- Compatibility with an edge-by-edge interpretation of the actual child word. Each child
edge fixes exactly the edge from *this departure* to the *next arrival*. -/
theorem ofVisits_fixedEdges_map (c : List ℕ) (V : Visits c.length) (h₂ : 2 ≤ c.length)
    (lift : Edge → Edge) (hlift : ∀ i, ed (V.depart i) (V.arrive (next i)) =
      lift (ed (c.get i) (c.get (next i)))) :
    (ofVisits V h₂).fixedEdges = (↑(cycleEdges c) : Multiset Edge).map lift := by
  rw [ofVisits_fixedEdges, cycleEdges_eq_sum]
  change _ = Multiset.mapAddMonoidHom lift _
  rw [map_sum]
  simp only [hlift, Multiset.mapAddMonoidHom_apply, Multiset.map_singleton]

end EG184.Frame
