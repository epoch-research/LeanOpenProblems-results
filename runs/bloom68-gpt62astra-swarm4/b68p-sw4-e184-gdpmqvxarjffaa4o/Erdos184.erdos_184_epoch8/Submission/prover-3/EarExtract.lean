import Submission.EarDefs

/-!
# Pairing spokes into short ears

A *label* specifies one independent group of ports. Use one label per hub for
boundary spokes, and one label per `(hub, cluster)` for within-cluster pairing.
Ports need only be distinct **within a label**. The construction never identifies
occurrences in different groups, even if the centers coincide.
-/

namespace EG.EarExtract

open Finset

variable {ι V M : Type*}

/-- Consecutive pairs in the supplied order, dropping only a final odd element. -/
def pairs : List V → List (V × V)
  | [] | [_] => []
  | x :: z :: t => (x, z) :: pairs t

/-- The single unpaired element, if any. -/
def unpaired : List V → Option V
  | [] => none
  | [x] => some x
  | _ :: _ :: t => unpaired t

/-- Read back both ports of an oriented pair. -/
def pairPorts (p : V × V) : List V := [p.1, p.2]

/-- Exact reconstruction as a list, not merely as a union or up to permutation. -/
theorem join_pairs : ∀ l : List V, (pairs l).flatMap pairPorts ++ (unpaired l).toList = l
  | [] => rfl
  | [_] => rfl
  | x :: z :: t => congrArg (x :: z :: ·) (join_pairs t)

theorem length_pairs : ∀ l : List V, (pairs l).length = l.length / 2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | _ :: _ :: t => by simp only [pairs, List.length_cons, length_pairs t]; omega

theorem unpaired_iff_odd : ∀ l : List V, (unpaired l).isSome ↔ l.length % 2 = 1
  | [] => by simp [unpaired]
  | [_] => by simp [unpaired]
  | _ :: _ :: t => by rw [unpaired, unpaired_iff_odd t, List.length_cons, List.length_cons]; omega

theorem mem_of_mem_pair {l : List V} {p : V × V} (hp : p ∈ pairs l)
    {v : V} (hv : v ∈ pairPorts p) : v ∈ l :=
  join_pairs l ▸ List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩)

theorem mem_of_unpaired {l : List V} {v : V} (hv : unpaired l = some v) : v ∈ l := by
  rw [← join_pairs l]; exact List.mem_append_right _ (by simp [hv])

/-- A port cannot be used twice: not within one pair, across two pair occurrences,
or between the paired and unpaired lists. -/
theorem pairwise_ports {l : List V} (h : l.Nodup) :
    (∀ p ∈ pairs l, (pairPorts p).Nodup) ∧
    (pairs l).Pairwise (fun p q => (pairPorts p).Disjoint (pairPorts q)) ∧
    ((pairs l).flatMap pairPorts).Disjoint (unpaired l).toList := by
  rw [← join_pairs l] at h
  have hp := List.nodup_flatMap.mp (List.nodup_append.mp h).1
  exact ⟨hp.1, hp.2, h.disjoint⟩

/-- Local additive accounting: the weight of the pair slots and optional last port
is exactly the sum over the original list. No distinctness assumption is needed. -/
private theorem sum_pairs [AddCommMonoid M] (f : V → M) (d : V) : ∀ l : List V,
    ((pairs l).map (fun p => f p.1 + f p.2)).sum +
      (if (unpaired l).isSome then f ((unpaired l).getD d) else 0) = (l.map f).sum
  | [] => by simp [pairs, unpaired]
  | [_] => by simp [pairs, unpaired]
  | x :: z :: t => by
    simp only [pairs, unpaired, List.map_cons, List.sum_cons, add_assoc]
    exact congrArg (fun a => f x + (f z + a)) (sum_pairs f d t)

noncomputable section

/-- Occurrence indices, retaining the label as the first projection. -/
abbrev Index (N : ι → Finset V) := (i : ι) × Fin (pairs (N i).toList).length

/-- All occurrences over the selected labels. No `Fintype` on the label type is needed. -/
def indices (I : Finset ι) (N : ι → Finset V) : Finset (Index N) := I.sigma fun _ => univ

@[simp] theorem mem_indices {I : Finset ι} {N : ι → Finset V} {j : Index N} :
    j ∈ indices I N ↔ j.1 ∈ I := by simp [indices]

/-- The two ports at a particular pair occurrence. -/
def pairAt (N : ι → Finset V) (j : Index N) : V × V := (pairs (N j.1).toList).get j.2

/-- The segment `x - c(i) - z`; its orientation is just the enumeration order. -/
def ear (c : ι → V) (N : ι → Finset V) (j : Index N) : Segment V :=
  ⟨(pairAt N j).1, [c j.1], (pairAt N j).2⟩

@[simp] theorem ear_mid (c : ι → V) (N : ι → Finset V) (j : Index N) :
    (ear c N j).mid = [c j.1] := rfl

theorem endpoints_mem (c : ι → V) (N : ι → Finset V) (j : Index N) :
    (ear c N j).src ∈ N j.1 ∧ (ear c N j).dst ∈ N j.1 := by
  have hp : pairAt N j ∈ pairs (N j.1).toList := List.get_mem ..
  constructor <;> apply Finset.mem_toList.mp <;> apply mem_of_mem_pair hp <;> simp [ear, pairPorts]

theorem endpoints_ne (c : ι → V) (N : ι → Finset V) (j : Index N) :
    (ear c N j).src ≠ (ear c N j).dst := by
  have hp : pairAt N j ∈ pairs (N j.1).toList := List.get_mem ..
  simpa [ear, pairPorts] using (pairwise_ports (N j.1).nodup_toList).1 _ hp

/-- One local condition suffices for each individual ear. -/
theorem ear_short (c : ι → V) (N : ι → Finset V) (j : Index N) (hc : c j.1 ∉ N j.1) :
    (ear c N j).Short := by
  obtain ⟨hx, hz⟩ := endpoints_mem c N j
  have h₁ : (ear c N j).src ≠ c j.1 := fun e => hc (e ▸ hx)
  have h₂ : c j.1 ≠ (ear c N j).dst := fun e => hc (e ▸ hz)
  simp [Segment.Short, Segment.word, h₁, h₂, endpoints_ne c N j]

/-- The global separated-roles input implies shortness and *cross-index* separation
(the latter matters when bounding conflicts using just endpoint and midpoint loads). -/
theorem separated {I : Finset ι} {c : ι → V} {N : ι → Finset V} {Y X : Finset V}
    (hd : Disjoint Y X) (hc : ∀ i ∈ I, c i ∈ Y) (hN : ∀ i ∈ I, N i ⊆ X) :
    (∀ j ∈ indices I N, (ear c N j).Short) ∧ ∀ j ∈ indices I N, ∀ k ∈ indices I N,
      (ear c N j).src ∉ (ear c N k).mid ∧ (ear c N j).dst ∉ (ear c N k).mid := by
  constructor
  · intro j hj
    exact ear_short c N j fun h => disjoint_left.mp hd (hc _ (mem_indices.mp hj))
      (hN _ (mem_indices.mp hj) h)
  · intro j hj k hk
    have h := disjoint_right.mp hd
    obtain ⟨hx, hz⟩ := endpoints_mem c N j
    have hy := hc _ (mem_indices.mp hk)
    have hx' := hN _ (mem_indices.mp hj) hx
    have hz' := hN _ (mem_indices.mp hj) hz
    simp only [ear_mid, List.mem_singleton]
    exact ⟨fun e => h hx' (e ▸ hy), fun e => h hz' (e ▸ hy)⟩

/-- Labels that supply an unpaired spoke. A finset, *not* a list with possibly
repeated labels. In the boundary application this is the set of outside leaves. -/
def leftLabels (I : Finset ι) (N : ι → Finset V) : Finset ι :=
  I.filter fun i => (unpaired (N i).toList).isSome

@[simp] theorem mem_leftLabels {I : Finset ι} {N : ι → Finset V} {i : ι} :
    i ∈ leftLabels I N ↔ i ∈ I ∧ (N i).card % 2 = 1 := by
  simp only [leftLabels, mem_filter, unpaired_iff_odd, length_toList]

theorem leftLabels_subset (I : Finset ι) (N : ι → Finset V) : leftLabels I N ⊆ I :=
  filter_subset ..

/-- The unpaired port on `leftLabels`, with an irrelevant fallback elsewhere.
This is total without any `Inhabited V` assumption. -/
def port (c : ι → V) (N : ι → Finset V) (i : ι) : V := (unpaired (N i).toList).getD (c i)

theorem unpaired_eq {I : Finset ι} (c : ι → V) {N : ι → Finset V} {i : ι}
    (hi : i ∈ leftLabels I N) : unpaired (N i).toList = some (port c N i) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
  simp [port, hx]

theorem port_mem {I : Finset ι} (c : ι → V) {N : ι → Finset V} {i : ι}
    (hi : i ∈ leftLabels I N) : port c N i ∈ N i :=
  Finset.mem_toList.mp (mem_of_unpaired (unpaired_eq c hi))

/-- Each leftover center occurs only once if centers are injective on this family.
With repeated physical centers the guaranteed uniqueness is per *label*. -/
theorem nodup_left_centers {I : Finset ι} {c : ι → V} (N : ι → Finset V)
    (hc : Set.InjOn c I) : ((leftLabels I N).val.map c).Nodup :=
  (Multiset.nodup_map_iff_inj_on (leftLabels I N).nodup).mpr fun _ hi _ hj =>
    hc (leftLabels_subset I N hi) (leftLabels_subset I N hj)

/-- Master identity, allowing a different weight for every *labeled port*.
In particular, equality of center vertices never causes multiplicities to be discarded. -/
theorem sum_ports [AddCommMonoid M] (I : Finset ι) (c : ι → V) (N : ι → Finset V)
    (f : ι → V → M) :
    (∑ j ∈ indices I N, (f j.1 (ear c N j).src + f j.1 (ear c N j).dst)) +
      ∑ i ∈ leftLabels I N, f i (port c N i) = ∑ i ∈ I, ∑ x ∈ N i, f i x := by
  rw [indices, sum_sigma, leftLabels, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_map_toList (N i) (f i)]
  refine Eq.trans (congrArg (· + _) (Fin.sum_univ_fun_getElem (pairs (N i).toList)
    (fun p => f i p.1 + f i p.2))) ?_
  exact sum_pairs (f i) (c i) (N i).toList

private theorem sum_singletons {α β : Type*} (S : Finset α) (f : α → β) :
    (∑ x ∈ S, ({f x} : Multiset β)) = S.val.map f := by
  rw [sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_def] using Multiset.sum_map_singleton (S.val.map f)

/-- Exact edges of an ear; the source spoke need not have been oriented toward the hub. -/
theorem ear_edges (c : ι → V) (N : ι → Finset V) (j : Index N) :
    (↑(ear c N j).edges : Multiset (Sym2 V)) =
      {s(c j.1, (ear c N j).src)} + {s(c j.1, (ear c N j).dst)} := by
  change (↑[s((ear c N j).src, c j.1), s(c j.1, (ear c N j).dst)] : Multiset (Sym2 V)) = _
  rw [Sym2.eq_swap (a := (ear c N j).src) (b := c j.1)]; rfl

/-- All input spokes, counting occurrences over different labels separately. -/
def spokes (I : Finset ι) (c : ι → V) (N : ι → Finset V) : Multiset (Sym2 V) :=
  ∑ i ∈ I, (N i).val.map (fun x => s(c i, x))

/-- The leftover edge multiset, one single edge for each label in `leftLabels`. -/
def leftEdges (I : Finset ι) (c : ι → V) (N : ι → Finset V) : Multiset (Sym2 V) :=
  (leftLabels I N).val.map (fun i => s(c i, port c N i))

/-- Exact multiset accounting. Hence any caller's identification of `spokes` with
an original simple edge set transfers directly, without another disjointness argument. -/
theorem edges_partition (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    (∑ j ∈ indices I N, (↑(ear c N j).edges : Multiset (Sym2 V))) + leftEdges I c N =
      spokes I c N := by
  simpa only [ear_edges, spokes, leftEdges, ← sum_singletons] using
    (sum_ports I c N fun i x => ({s(c i, x)} : Multiset (Sym2 V)))

/-- Disjointness of different local pairs at their actual occurrence indices. -/
theorem pairAt_disjoint (N : ι → Finset V) {i : ι} {a b : Fin (pairs (N i).toList).length}
    (hne : a ≠ b) : (pairPorts (pairAt N ⟨i, a⟩)).Disjoint (pairPorts (pairAt N ⟨i, b⟩)) := by
  have h := List.pairwise_iff_get.mp (pairwise_ports (N i).nodup_toList).2.1
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact h a b hab
  · exact (h b a hba).symm

/-- If a group leaves a spoke, no pair from that group contains its port. -/
theorem port_not_mem_pair {I : Finset ι} (c : ι → V) {N : ι → Finset V} (j : Index N)
    (hj : j.1 ∈ leftLabels I N) : port c N j.1 ∉ pairPorts (pairAt N j) := by
  intro hp
  exact (pairwise_ports (N j.1).nodup_toList).2.2
    (List.mem_flatMap.mpr ⟨_, List.get_mem _ j.2, hp⟩) (Option.mem_toList.mpr (unpaired_eq c hj))

/-- Realize the original spoke multiset as a single map on labeled input indices. -/
theorem spokes_eq_map (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    spokes I c N = (I.sigma N).val.map (fun p => s(c p.1, p.2)) := by
  simp only [spokes, ← sum_singletons, sum_sigma]

theorem spokes_nodup_iff (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    (spokes I c N).Nodup ↔ Set.InjOn (fun p : (_ : ι) × V => s(c p.1, p.2)) (I.sigma N) := by
  rw [spokes_eq_map, Multiset.nodup_map_iff_inj_on (I.sigma N).nodup]
  rfl

/-- In particular a simple graph's indexed edge representation yields a literal finset. -/
theorem spokes_eq_image_val [DecidableEq V] (I : Finset ι) (c : ι → V) (N : ι → Finset V)
    (hinj : Set.InjOn (fun p : (_ : ι) × V => s(c p.1, p.2)) (I.sigma N)) :
    spokes I c N = ((I.sigma N).image (fun p => s(c p.1, p.2))).val := by
  rw [spokes_eq_map, image_val_of_injOn hinj]

/-- With one label per hub the usual disjoint boundary hypotheses already give simplicity. -/
theorem boundary_nodup {Y X : Finset V} {N : V → Finset V}
    (hd : Disjoint Y X) (hN : ∀ y ∈ Y, N y ⊆ X) : (spokes Y id N).Nodup := by
  apply (spokes_nodup_iff ..).mpr
  rintro ⟨y, x⟩ hy ⟨z, w⟩ hz he
  obtain ⟨hy, hx⟩ := mem_sigma.mp hy
  obtain ⟨hz, hw⟩ := mem_sigma.mp hz
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨e, _⟩
  · rfl
  · change y = w at e
    exact (disjoint_left.mp hd hy (e ▸ hN _ hz hw)).elim

@[simp] theorem card_spokes (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    (spokes I c N).card = ∑ i ∈ I, (N i).card := by simp [spokes_eq_map]

@[simp] theorem card_leftEdges (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    (leftEdges I c N).card = (leftLabels I N).card := by simp [leftEdges]

theorem card_leftEdges_le (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    (leftEdges I c N).card ≤ I.card := (card_leftEdges ..).le.trans (card_le_card (leftLabels_subset ..))

/-- Two input spokes per ear and one per leftover. -/
theorem size_balance (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    2 * (indices I N).card + (leftLabels I N).card = (spokes I c N).card := by
  simpa [Nat.mul_comm] using sum_ports I c N (fun _ _ => (1 : ℕ))

theorem card_indices_le (I : Finset ι) (c : ι → V) (N : ι → Finset V) :
    (indices I N).card ≤ (spokes I c N).card := by have := size_balance I c N; omega

theorem card_indices (I : Finset ι) (N : ι → Finset V) :
    (indices I N).card = ∑ i ∈ I, (N i).card / 2 := by simp [indices, length_pairs]

/-- Counts for any selection of labels, e.g. only labels with a specified physical center. -/
theorem card_indices_where (I : Finset ι) (N : ι → Finset V) (P : ι → Prop) [DecidablePred P] :
    ((indices I N).filter fun j => P j.1).card = ∑ i ∈ I.filter P, (N i).card / 2 := by
  rw [← card_indices]
  congr 1
  ext j
  simp only [mem_filter, mem_indices]

theorem card_label [DecidableEq ι] {I : Finset ι} (N : ι → Finset V) {i : ι} (hi : i ∈ I) :
    ((indices I N).filter fun j => j.1 = i).card = (N i).card / 2 := by
  rw [card_indices_where I N (· = i), sum_filter, sum_ite_eq', if_pos hi]

/-- Physical midpoint load: add the local pair counts of *all* labels at this hub. -/
theorem mid_count [DecidableEq V] (I : Finset ι) (c : ι → V) (N : ι → Finset V) (y : V) :
    ((indices I N).filter fun j => y ∈ (ear c N j).mid).card =
      ∑ i ∈ I.filter (fun i => y = c i), (N i).card / 2 := by
  simpa only [ear_mid, List.mem_singleton] using card_indices_where I N (fun i => y = c i)

/-- When centers are distinct in the selected group family, this is the load at one hub. -/
theorem mid_count_at [DecidableEq V] {I : Finset ι} {c : ι → V} (N : ι → Finset V)
    (hc : Set.InjOn c I) {i : ι} (hi : i ∈ I) :
    ((indices I N).filter fun j => c i ∈ (ear c N j).mid).card = (N i).card / 2 := by
  classical
  rw [mid_count]
  have h : (I.filter fun k => c i = c k) = {i} := by
    ext k
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hk, e⟩ => (hc hi hk e).symm, by rintro rfl; exact ⟨hi, rfl⟩⟩
  simp [h]

section EndCounts
variable [DecidableEq V]

/-- Total endpoint multiplicity of an indexed family, counting *both* slots. -/
def endCount {α : Type*} (J : Finset α) (a : α → Segment V) (x : V) : ℕ :=
  (J.filter fun j => (a j).src = x).card + (J.filter fun j => (a j).dst = x).card

/-- For distinct-ended segments this is also the count used by `EarColor.endLoad`. -/
theorem endCount_eq_either {α : Type*} (J : Finset α) (a : α → Segment V) (x : V)
    (hn : ∀ j ∈ J, (a j).src ≠ (a j).dst) :
    endCount J a x = (J.filter fun j => x = (a j).src ∨ x = (a j).dst).card := by
  simp only [endCount, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hs := hn j hj
  split_ifs <;> grind

/-- All endpoint uses at `x`, including the unpaired ones, exactly equal the
number of labels carrying `x`. No disjointness between their port sets is assumed. -/
theorem endpoint_balance (I : Finset ι) (c : ι → V) (N : ι → Finset V) (x : V) :
    endCount (indices I N) (ear c N) x + ((leftLabels I N).filter fun i => port c N i = x).card =
      (I.filter fun i => x ∈ N i).card := by
  simpa only [endCount, card_filter, ← sum_add_distrib, sum_ite_eq'] using
    sum_ports I c N (fun _ z => if z = x then 1 else 0 : ι → V → ℕ)

theorem endCount_le (I : Finset ι) (c : ι → V) (N : ι → Finset V) (x : V) :
    endCount (indices I N) (ear c N) x ≤ (I.filter fun i => x ∈ N i).card := by
  have := endpoint_balance I c N x; omega

theorem port_count_le (I : Finset ι) (c : ι → V) (N : ι → Finset V) (x : V) :
    ((leftLabels I N).filter fun i => x = port c N i).card ≤ (I.filter fun i => x ∈ N i).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hl, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨leftLabels_subset I N hl, he ▸ port_mem c hl⟩

/-- Even with repeated centers, simplicity of the original spokes implies that
the labels carrying a *fixed* port have distinct centers. -/
theorem centers_injOn_carriers {I : Finset ι} {c : ι → V} {N : ι → Finset V}
    (hs : (spokes I c N).Nodup) (x : V) : Set.InjOn c (I.filter fun i => x ∈ N i) := by
  intro i hi k hk hik
  have h := (spokes_nodup_iff ..).mp hs
  exact congrArg Sigma.fst (h (x₁ := ⟨i, x⟩) (x₂ := ⟨k, x⟩)
    (mem_sigma.mpr (mem_filter.mp hi)) (mem_sigma.mpr (mem_filter.mp hk))
    (show s(c i, x) = s(c k, x) by rw [hik]))

theorem endCount_le_hubs {I : Finset ι} {c : ι → V} {N : ι → Finset V}
    (hs : (spokes I c N).Nodup) (x : V) :
    endCount (indices I N) (ear c N) x ≤ ((I.filter fun i => x ∈ N i).image c).card := by
  rw [card_image_of_injOn (centers_injOn_carriers hs x)]; exact endCount_le ..

end EndCounts

/-- If a finite edge set pays for all the labeled occurrences, its incident-edge
count bounds the entire carrier count (and thus paired and leftover uses together). -/
theorem carriers_le_incidence [DecidableEq V] {I : Finset ι} {c : ι → V} {N : ι → Finset V}
    {E : Finset (Sym2 V)} (he : spokes I c N ≤ E.val) (x : V) :
    (I.filter fun i => x ∈ N i).card ≤ (E.filter fun e => x ∈ e).card := by
  apply card_le_card_of_injOn (fun i => s(c i, x))
  · intro i hi
    apply mem_filter.mpr
    refine ⟨Multiset.subset_of_le he ?_, Sym2.mem_mk_right ..⟩
    rw [spokes_eq_map]
    exact Multiset.mem_map.mpr ⟨⟨i, x⟩, mem_sigma.mpr (mem_filter.mp hi), rfl⟩
  · intro i hi k hk hik
    exact centers_injOn_carriers (Multiset.nodup_of_le he E.nodup) x hi hk (Sym2.congr_left.mp hik)

/-- In the poor application the leftovers may simply be paid as singleton edges.
In the boundary application keep the *same* `leftEdges` for contraction instead. -/
theorem part_leftEdges (I : Finset ι) (c : ι → V) (N : ι → Finset V)
    (hc : ∀ i ∈ I, c i ∉ N i) : Part (leftEdges I c N) (leftLabels I N).card := by
  refine ⟨(leftLabels I N).toList.map (fun i => [c i, port c N i]), ?_, ?_, by simp⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hl := Finset.mem_toList.mp hi
    exact Or.inl ⟨_, _, rfl, fun e => hc i (leftLabels_subset I N hl) (e ▸ port_mem c hl)⟩
  · rw [List.flatMap_map]
    change (↑((leftLabels I N).toList.flatMap (fun i => [s(c i, port c N i)])) : Multiset (Sym2 V)) = _
    rw [← List.map_eq_flatMap, ← Multiset.map_coe, Finset.coe_toList]; rfl

section Orientation

private theorem links_snoc (l : List V) (x y : V) :
    links (l ++ [x, y]) = links (l ++ [x]) ++ [s(x, y)] := by
  induction l with
  | nil => rfl
  | cons z l ih => cases l with
    | nil => rfl
    | cons w t => exact congrArg (s(z, w) :: ·) ih

private theorem links_reverse : ∀ l : List V, links l.reverse = (links l).reverse
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      links_snoc, ← List.reverse_cons, links_reverse (y :: t)]
    change (links (y :: t)).reverse ++ [s(y, x)] = (s(x, y) :: links (y :: t)).reverse
    rw [List.reverse_cons, Sym2.eq_swap (a := y) (b := x)]

/-- Orient an occurrence independently; `true` reverses its traversal. -/
def orient (flip : Bool) (a : Segment V) : Segment V := if flip then a.reverse else a

private theorem reverse_word (a : Segment V) : a.reverse.word = a.word.reverse := by
  simp [Segment.word, Segment.reverse, List.reverse_cons]

@[simp] theorem orient_short (b : Bool) (a : Segment V) : (orient b a).Short ↔ a.Short := by
  cases b with
  | false => rfl
  | true =>
    change a.reverse.Short ↔ a.Short
    simp only [Segment.Short, reverse_word]
    simp [Segment.reverse]

@[simp] theorem orient_edges (b : Bool) (a : Segment V) :
    (↑(orient b a).edges : Multiset (Sym2 V)) = ↑a.edges := by
  cases b with
  | false => rfl
  | true =>
    change (↑(links a.reverse.word) : Multiset (Sym2 V)) = ↑(links a.word)
    rw [reverse_word, links_reverse]; exact Multiset.coe_eq_coe.mpr (List.reverse_perm _)

@[simp] theorem mem_orient_mid (b : Bool) (a : Segment V) (x : V) :
    x ∈ (orient b a).mid ↔ x ∈ a.mid := by cases b <;> simp [orient, Segment.reverse]

@[simp] theorem mem_orient_word (b : Bool) (a : Segment V) (x : V) :
    x ∈ (orient b a).word ↔ x ∈ a.word := by cases b <;> simp [orient, reverse_word]

@[simp] theorem endCount_orient [DecidableEq V] {α : Type*} (J : Finset α)
    (a : α → Segment V) (flip : α → Bool) (x : V) :
    endCount J (fun j => orient (flip j) (a j)) x = endCount J a x := by
  simp only [endCount, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases flip j <;> simp [orient, Segment.reverse, add_comm]

/-- Orient toward a prescribed ordered pair of endpoint classes, given an
unordered class match. Works also when the classes coincide. -/
theorem exists_orientation {P Q : V → Prop} {a : Segment V}
    (h : (P a.src ∧ Q a.dst) ∨ (P a.dst ∧ Q a.src)) :
    ∃ b : Bool, P (orient b a).src ∧ Q (orient b a).dst :=
  h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

end Orientation

/-- A low-low edge as a length-one segment. Taking `out` needs neither an order on
vertices nor any globally chosen orientation of the graph. -/
def single (e : Sym2 V) : Segment V := ⟨e.out.1, [], e.out.2⟩

private theorem mk_out (e : Sym2 V) : s(e.out.1, e.out.2) = e := e.out_eq

@[simp] theorem single_mid (e : Sym2 V) : (single e).mid = [] := rfl

@[simp] theorem single_edges (e : Sym2 V) : (single e).edges = [e] :=
  congrArg List.singleton (mk_out e)

@[simp] theorem single_short (e : Sym2 V) : (single e).Short ↔ ¬e.IsDiag := by
  have h := @Sym2.mk_isDiag_iff _ e.out.1 e.out.2
  rw [mk_out] at h
  simp [Segment.Short, Segment.word, single, h]

theorem single_ends (e : Sym2 V) (x : V) :
    x = (single e).src ∨ x = (single e).dst ↔ x ∈ e := by
  simpa only [single, mk_out] using (@Sym2.mem_iff _ x e.out.1 e.out.2).symm

/-- No loss in the low-low edge ledger before or after choosing orientations. -/
@[simp] theorem sum_single_edges (E : Finset (Sym2 V)) :
    (∑ e ∈ E, (↑(single e).edges : Multiset (Sym2 V))) = E.val := by
  simp [sum_multiset_singleton]

theorem endCount_single [DecidableEq V] (E : Finset (Sym2 V)) (hn : ∀ e ∈ E, ¬e.IsDiag) (x : V) :
    endCount E single x = (E.filter fun e => x ∈ e).card := by
  rw [endCount_eq_either]
  · simp only [single_ends]
  · intro e he
    simpa [single, Segment.word] using ((single_short e).mpr (hn e he)).1

/-- A disjoint sum of index types combines families without identifying equal data. -/
theorem endCount_disjSum [DecidableEq V] {α β : Type*} (J : Finset α) (K : Finset β)
    (a : α → Segment V) (b : β → Segment V) (x : V) :
    endCount (J.disjSum K) (Sum.elim a b) x = endCount J a x + endCount K b x := by
  simp only [endCount, card_filter, sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  exact add_add_add_comm ..

/-- Combined poor-edge family: two-spoke ears, simple low-low edges, and the odd
high-low leftovers. The `flip` function may orient every retained segment separately. -/
theorem mixed_edges_partition (I : Finset ι) (c : ι → V) (N : ι → Finset V)
    (E : Finset (Sym2 V)) (flip : Index N ⊕ Sym2 V → Bool) :
    (∑ j ∈ (indices I N).disjSum E,
      (↑(orient (flip j) (Sum.elim (ear c N) single j)).edges : Multiset (Sym2 V))) +
      leftEdges I c N = spokes I c N + E.val := by
  simp only [orient_edges, sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_single_edges]
  rw [add_right_comm, edges_partition]

end
end EG.EarExtract
