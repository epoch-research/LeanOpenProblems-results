import FormalConjecturesUtil

/-!
# Finite packet extraction from occupied product bins

An `L`-packet is an **ordered**, injective `Fin L`-tuple. A packet of a row is
made of actual edges in one product bin. Its two endpoint tuples are read in
*the same order*; the pairing and the original marks are not forgotten.

For `0 < L`, every entry in a bin of size at least `L` can occupy any prescribed
coordinate of some packet. All other bins together cost at most `L - 1` entries
per occupied bin. Because the packets are ordered, the lower bound for covered
entries is also a lower bound for packets, without dividing by `L`.

`finite_packet_extraction` puts all rows inside the same two marginal menus:
with sites in bins of size at most `K`, a menu has size at most `n * K^(L-1)`
and any one site occurs in at most `L * K^(L-1)` of its tuples. The analogous
reuse bound is per selected (row, edge). `MatchingRow.packetRow` is a matching
again, and `sum_productPackets_lower` counts the resulting tagged family.

The bin labels are arbitrary functions on finite site sets; no order on the
sites or finiteness of the ambient types is needed. This is the finite counting
step only: the small product-bin occupancy is an input, not a geometric conclusion.
-/

namespace Erdos104.PacketCount

noncomputable section

open scoped Classical

variable {α β γ ζ ι κ ρ : Type*}

/-- A partition of `sites` given by a single label per site. Unused labels are allowed. -/
structure Binning (α ι : Type*) where
  sites : Finset α
  label : α → ι

namespace Binning

variable (G : Binning α ι)

/-- The actual sites of label `j`, not all points of the ambient type with that label. -/
def bin (j : ι) : Finset α := G.sites.filter fun x => G.label x = j

@[simp] theorem mem_bin {x : α} {j : ι} : x ∈ G.bin j ↔ x ∈ G.sites ∧ G.label x = j :=
  Finset.mem_filter

/-- Only labels used by this finite input are charged for. -/
def occupied : Finset ι := G.sites.image G.label

@[simp] theorem mem_occupied {j : ι} : j ∈ G.occupied ↔ ∃ x ∈ G.sites, G.label x = j :=
  Finset.mem_image

/-- Uniform capacity, allowing empty bins. -/
def Bounded (K : ℕ) : Prop := ∀ j, (G.bin j).card ≤ K

/-- The same definition serves for marginal site tuples and tuples of row entries. -/
def packets (L : ℕ) : Finset (Fin L → α) :=
  (Fintype.piFinset fun _ : Fin L => G.sites).filter fun t =>
    Function.Injective t ∧ ∀ i j, G.label (t i) = G.label (t j)

theorem mem_packets {L : ℕ} {t : Fin L → α} : t ∈ G.packets L ↔
    (∀ i, t i ∈ G.sites) ∧ Function.Injective t ∧ ∀ i j, G.label (t i) = G.label (t j) := by
  simp only [packets, Finset.mem_filter, Fintype.mem_piFinset]

/-- Entries in bins large enough to form a packet. `image_eval_eq_covered` identifies
these with the entries that actually occur, even at a prescribed coordinate. -/
def covered (L : ℕ) : Finset α := G.sites.filter fun x => L ≤ (G.bin (G.label x)).card

@[simp] theorem mem_covered {L : ℕ} {x : α} : x ∈ G.covered L ↔
    x ∈ G.sites ∧ L ≤ (G.bin (G.label x)).card := Finset.mem_filter

/-- Internally enumerate `L` distinct sites of `s`, with the requested site at coordinate `i`. -/
private theorem exists_tuple_at (s : Finset α) {L : ℕ} (i : Fin L) {x : α}
    (hx : x ∈ s) (hL : L ≤ s.card) :
    ∃ t : Fin L → α, (∀ j, t j ∈ s) ∧ Function.Injective t ∧ t i = x := by
  obtain ⟨u⟩ : Nonempty (Fin L ↪ ↥s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hL)
  let σ := Equiv.swap (u i) (⟨x, hx⟩ : s)
  exact ⟨fun j => (σ (u j) : α), fun j => (σ (u j)).property,
    Subtype.val_injective.comp (σ.injective.comp u.injective), by simp [σ]⟩

/-- For positive length even the image at a *single* position is exactly the covered set. -/
theorem image_eval_eq_covered {L : ℕ} (i : Fin L) :
    (G.packets L).image (fun t => t i) = G.covered L := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hinj, hlabel⟩ := G.mem_packets.mp ht
    let u (j : Fin L) : G.bin (G.label (t i)) := ⟨t j, G.mem_bin.mpr ⟨hs j, hlabel j i⟩⟩
    have hu : Function.Injective u := fun _ _ h => hinj (congrArg Subtype.val h)
    exact G.mem_covered.mpr ⟨hs i, by simpa using Fintype.card_le_of_injective u hu⟩
  · intro hx
    obtain ⟨hs, hc⟩ := G.mem_covered.mp hx
    obtain ⟨t, ht, hinj, hi⟩ := exists_tuple_at (G.bin (G.label x)) i
      (G.mem_bin.mpr ⟨hs, rfl⟩) hc
    exact Finset.mem_image.mpr ⟨t, G.mem_packets.mpr ⟨fun j => (G.mem_bin.mp (ht j)).1,
      hinj, fun j k => (G.mem_bin.mp (ht j)).2.trans (G.mem_bin.mp (ht k)).2.symm⟩, hi⟩

/-- Uncovered entries cost at most `L - 1` per occupied bin. -/
theorem uncovered_card_le (L : ℕ) :
    (G.sites \ G.covered L).card ≤ (L - 1) * G.occupied.card := by
  let U := G.sites \ G.covered L
  have small (j : ι) : (U.filter fun x => G.label x = j).card ≤ L - 1 := by
    by_cases hj : L ≤ (G.bin j).card
    · have empty : (U.filter fun x => G.label x = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hu, heq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hu
        exact hn (G.mem_covered.mpr ⟨hs, heq.symm ▸ hj⟩)
      simp [empty]
    · have sub : (U.filter fun x => G.label x = j) ⊆ G.bin j := by
        intro x hx
        obtain ⟨hu, he⟩ := Finset.mem_filter.mp hx
        exact G.mem_bin.mpr ⟨(Finset.mem_sdiff.mp hu).1, he⟩
      exact (Finset.card_le_card sub).trans (by omega)
  calc
    U.card = ∑ j ∈ G.occupied, (U.filter fun x => G.label x = j).card :=
      Finset.card_eq_sum_card_fiberwise fun _ hx =>
        Finset.mem_image_of_mem G.label (Finset.mem_sdiff.mp hx).1
    _ ≤ ∑ _j ∈ G.occupied, (L - 1) := Finset.sum_le_sum fun j _ => small j
    _ = _ := by simp [Nat.mul_comm]

theorem covered_lower (L : ℕ) :
    G.sites.card - (L - 1) * G.occupied.card ≤ (G.covered L).card := by
  have h := Finset.card_sdiff_add_card_eq_card (show G.covered L ⊆ G.sites from
    Finset.filter_subset ..)
  have := G.uncovered_card_le L
  omega

/-- Ordered packets recover at least the covered count (a distinct first entry suffices). -/
theorem packet_lower {L : ℕ} (hL : 0 < L) :
    G.sites.card - (L - 1) * G.occupied.card ≤ (G.packets L).card := by
  have h := G.covered_lower L
  rw [← G.image_eval_eq_covered ⟨0, hL⟩] at h
  exact h.trans Finset.card_image_le

/-- Pinning coordinate `i` to `x` confines *every* other coordinate to the bin of `x`.
For the upper bound we can then forget injectivity. -/
theorem eval_fiber_card_le {L : ℕ} (i : Fin L) (x : α) :
    ((G.packets L).filter fun t => t i = x).card ≤ (G.bin (G.label x)).card ^ (L - 1) := by
  let S := G.bin (G.label x)
  have sub : ((G.packets L).filter fun t => t i = x) ⊆
      (Fintype.piFinset fun _ : Fin L => S).filter fun t => t i = x := by
    intro t ht
    obtain ⟨hp, hi⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs, _, hl⟩ := G.mem_packets.mp hp
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
      G.mem_bin.mpr ⟨hs j, (hl j i).trans (congrArg G.label hi)⟩, hi⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Fintype.card_filter_piFinset_const S i x, Fintype.card_fin]
  split_ifs <;> simp [S]

/-- A single marginal menu for all rows: count the first site and then its possible tails. -/
theorem packets_card_le {L K : ℕ} (hL : 0 < L) (hK : G.Bounded K) :
    (G.packets L).card ≤ G.sites.card * K ^ (L - 1) := by
  let i : Fin L := ⟨0, hL⟩
  calc
    _ = ∑ x ∈ G.sites, ((G.packets L).filter fun t => t i = x).card :=
      Finset.card_eq_sum_card_fiberwise fun _ ht => (G.mem_packets.mp ht).1 i
    _ ≤ ∑ _x ∈ G.sites, K ^ (L - 1) := Finset.sum_le_sum fun x _ =>
      (G.eval_fiber_card_le i x).trans (Nat.pow_le_pow_left (hK _) _)
    _ = _ := by simp

/-- Packets in which a specified site occurs, in any position. -/
def through (L : ℕ) (x : α) : Finset (Fin L → α) :=
  (G.packets L).filter fun t => ∃ i, t i = x

@[simp] theorem mem_through {L : ℕ} {t : Fin L → α} {x : α} :
    t ∈ G.through L x ↔ t ∈ G.packets L ∧ ∃ i, t i = x := Finset.mem_filter

/-- Individual-site multiplicity in the entire marginal menu, not just within one row. -/
theorem through_card_le (L : ℕ) (x : α) {K : ℕ} (hK : G.Bounded K) :
    (G.through L x).card ≤ L * K ^ (L - 1) := by
  let F (i : Fin L) := (G.packets L).filter fun t => t i = x
  have sub : G.through L x ⊆ Finset.univ.biUnion F := by
    intro t ht
    obtain ⟨hp, i, hi⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
  have h := Finset.card_biUnion_le_card_mul Finset.univ F (K ^ (L - 1)) (fun i _ =>
    (G.eval_fiber_card_le i x).trans (Nat.pow_le_pow_left (hK _) _))
  simpa using (Finset.card_le_card sub).trans h

end Binning

/-- A row is a finite matching of endpoint pairs with an actual mark on each edge.
All injectivity assumptions are restricted to the selected edges of this row. -/
structure MatchingRow (β γ ζ : Type*) where
  edges : Finset (β × γ)
  center : β × γ → ζ
  left_inj : Set.InjOn Prod.fst (edges : Set (β × γ))
  right_inj : Set.InjOn Prod.snd (edges : Set (β × γ))
  center_inj : Set.InjOn center (edges : Set (β × γ))

namespace MatchingRow

variable (R : MatchingRow β γ ζ) (B : Binning β ι) (C : Binning γ κ)

/-- Every selected edge has endpoints among the specified finite sites. -/
def Fits : Prop := R.edges ⊆ B.sites ×ˢ C.sites

/-- Occupancy here is computed on the actual matching, not the Cartesian product of the sites. -/
def cells : Binning (β × γ) (ι × κ) :=
  ⟨R.edges, fun e => (B.label e.1, C.label e.2)⟩

/-- Preserve the common coordinate index when splitting a tuple of edges. -/
def splitTuple {L : ℕ} (t : Fin L → β × γ) : (Fin L → β) × (Fin L → γ) :=
  (fun i => (t i).1, fun i => (t i).2)

theorem splitTuple_injective (L : ℕ) : Function.Injective (@splitTuple β γ L) := by
  intro s t h
  exact funext fun i => Prod.ext (congrArg (fun q => q.1 i) h) (congrArg (fun q => q.2 i) h)

/-- The paired endpoint tuples realized by the row. This is not the independent product
of its two marginal menus. -/
def productPackets (L : ℕ) : Finset ((Fin L → β) × (Fin L → γ)) :=
  ((R.cells B C).packets L).image splitTuple

@[simp] theorem card_productPackets (L : ℕ) :
    (R.productPackets B C L).card = ((R.cells B C).packets L).card :=
  Finset.card_image_of_injective _ (splitTuple_injective L)

/-- A bound on the number of occupied product bins gives many *distinct pairs* of tuples. -/
theorem productPackets_lower {L D : ℕ} (hL : 0 < L) (hD : (R.cells B C).occupied.card ≤ D) :
    R.edges.card - (L - 1) * D ≤ (R.productPackets B C L).card := by
  rw [card_productPackets]
  exact (Nat.sub_le_sub_left (Nat.mul_le_mul_left (L - 1) hD) R.edges.card).trans
    ((R.cells B C).packet_lower hL)

/-- Unzip/zip membership: the witness in the row is the coordinatewise pair itself. -/
theorem mem_productPackets_zip {L : ℕ} {q : (Fin L → β) × (Fin L → γ)} :
    q ∈ R.productPackets B C L ↔ (fun i => (q.1 i, q.2 i)) ∈ (R.cells B C).packets L := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact ht
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩

/-- Exact test in the two small marginal menus: the corresponding entries (not merely
some permutation of them) have to be selected edges of this very row. -/
theorem mem_productPackets_iff (hfit : R.Fits B C) {L : ℕ} {q : (Fin L → β) × (Fin L → γ)} :
    q ∈ R.productPackets B C L ↔ q.1 ∈ B.packets L ∧ q.2 ∈ C.packets L ∧
      ∀ i, (q.1 i, q.2 i) ∈ R.edges := by
  rw [R.mem_productPackets_zip B C, (R.cells B C).mem_packets]
  constructor
  · rintro ⟨hs, hi, hl⟩
    have hsites (i) := Finset.mem_product.mp (hfit (hs i))
    exact ⟨B.mem_packets.mpr ⟨fun i => (hsites i).1,
        fun i j h => hi (R.left_inj (hs i) (hs j) h), fun i j => congrArg Prod.fst (hl i j)⟩,
      C.mem_packets.mpr ⟨fun i => (hsites i).2,
        fun i j h => hi (R.right_inj (hs i) (hs j) h), fun i j => congrArg Prod.snd (hl i j)⟩, hs⟩
  · rintro ⟨hb, hc, hs⟩
    obtain ⟨_, hi, hbl⟩ := B.mem_packets.mp hb
    exact ⟨hs, fun _ _ h => hi (congrArg Prod.fst h),
      fun i j => Prod.ext (hbl i j) ((C.mem_packets.mp hc).2.2 i j)⟩

theorem productPackets_subset (hfit : R.Fits B C) (L : ℕ) :
    R.productPackets B C L ⊆ B.packets L ×ˢ C.packets L := by
  intro q hq
  obtain ⟨hb, hc, _⟩ := (R.mem_productPackets_iff B C hfit).mp hq
  exact Finset.mem_product.mpr ⟨hb, hc⟩

/-- The `L` original marked centers within each packet are distinct. -/
theorem centers_injective {L : ℕ} {q : (Fin L → β) × (Fin L → γ)}
    (hq : q ∈ R.productPackets B C L) : Function.Injective (fun i => R.center (q.1 i, q.2 i)) := by
  obtain ⟨hs, hi, _⟩ := (R.cells B C).mem_packets.mp ((R.mem_productPackets_zip B C).mp hq)
  exact fun i j he => hi (R.center_inj (hs i) (hs j) he)

private theorem coordinateMap_injOn {δ : Type*} {L : ℕ} {f : β × γ → δ}
    (hf : Set.InjOn f R.edges) : Set.InjOn
      (fun q : (Fin L → β) × (Fin L → γ) => fun i => f (q.1 i, q.2 i)) (R.productPackets B C L) := by
  intro q hq r hr he
  have sites {p} (hp : p ∈ R.productPackets B C L) :=
    ((R.cells B C).mem_packets.mp ((R.mem_productPackets_zip B C).mp hp)).1
  have eqs (i : Fin L) : (q.1 i, q.2 i) = (r.1 i, r.2 i) :=
    hf (sites hq i) (sites hr i) (congrFun he i)
  exact Prod.ext (funext fun i => congrArg Prod.fst (eqs i))
    (funext fun i => congrArg Prod.snd (eqs i))

/-- The packets themselves form a matching on tuple sites, with the tuple of *actual*
centers as its mark. In particular, neither choice of marginal projection collapses a
row's packet count. This output has the same interface as an input row. -/
def packetRow (L : ℕ) : MatchingRow (Fin L → β) (Fin L → γ) (Fin L → ζ) where
  edges := R.productPackets B C L
  center := fun q i => R.center (q.1 i, q.2 i)
  left_inj := R.coordinateMap_injOn B C R.left_inj
  right_inj := R.coordinateMap_injOn B C R.right_inj
  center_inj := R.coordinateMap_injOn B C R.center_inj

/-- Any relation witnessed by the original marks holds coordinatewise with the lifted
marks. No choice of a new witness on a tuple is necessary. -/
theorem packetRow_relation {P : β → γ → ζ → Prop}
    (hP : ∀ e ∈ R.edges, P e.1 e.2 (R.center e)) {L : ℕ} {q : (Fin L → β) × (Fin L → γ)}
    (hq : q ∈ (R.packetRow B C L).edges) (i : Fin L) :
    P (q.1 i) (q.2 i) ((R.packetRow B C L).center q i) :=
  hP _ (((R.cells B C).mem_packets.mp ((R.mem_productPackets_zip B C).mp hq)).1 i)

/-- Matching, rather than mere membership in a Cartesian product, bounds each cell by
*either* marginal bin size. -/
theorem cell_card_le (hfit : R.Fits B C) (j : ι) (k : κ) :
    ((R.cells B C).bin (j, k)).card ≤ min (B.bin j).card (C.bin k).card := by
  let S := (R.cells B C).bin (j, k)
  have sub : (S : Set (β × γ)) ⊆ R.edges := fun _ he => ((R.cells B C).mem_bin.mp he).1
  have lab {e : β × γ} (he : e ∈ S) : (B.label e.1, C.label e.2) = (j, k) :=
    ((R.cells B C).mem_bin.mp he).2
  apply le_min
  · apply Finset.card_le_card_of_injOn Prod.fst _ (R.left_inj.mono sub)
    exact fun _ he => B.mem_bin.mpr
      ⟨(Finset.mem_product.mp (hfit (sub he))).1, congrArg Prod.fst (lab he)⟩
  · apply Finset.card_le_card_of_injOn Prod.snd _ (R.right_inj.mono sub)
    exact fun _ he => C.mem_bin.mpr
      ⟨(Finset.mem_product.mp (hfit (sub he))).2, congrArg Prod.snd (lab he)⟩

theorem cells_bounded (hfit : R.Fits B C) {KB KC : ℕ} (hB : B.Bounded KB) (hC : C.Bounded KC) :
    (R.cells B C).Bounded (min KB KC) := by
  rintro ⟨j, k⟩
  exact (R.cell_card_le B C hfit j k).trans (min_le_min (hB j) (hC k))

/-- The actual paired packets in a row reusing the particular input edge `e`. -/
def usingEdge (L : ℕ) (e : β × γ) : Finset ((Fin L → β) × (Fin L → γ)) :=
  (R.productPackets B C L).filter fun q => ∃ i, (q.1 i, q.2 i) = e

@[simp] theorem mem_usingEdge {L : ℕ} {e : β × γ} {q : (Fin L → β) × (Fin L → γ)} :
    q ∈ R.usingEdge B C L e ↔ q ∈ R.productPackets B C L ∧ ∃ i, (q.1 i, q.2 i) = e :=
  Finset.mem_filter

/-- Bounded reuse per selected (row, edge), independent of the number of sites or rows.
There is no bound independent of row count for an *untagged* edge occurring in many rows. -/
theorem usingEdge_card_le (hfit : R.Fits B C) (L : ℕ) (e : β × γ) {KB KC : ℕ}
    (hB : B.Bounded KB) (hC : C.Bounded KC) :
    (R.usingEdge B C L e).card ≤ L * (min KB KC) ^ (L - 1) := by
  have sub : R.usingEdge B C L e ⊆ ((R.cells B C).through L e).image splitTuple := by
    intro q hq
    obtain ⟨hp, i, hi⟩ := (R.mem_usingEdge B C).mp hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨t, (R.cells B C).mem_through.mpr ⟨ht, i, hi⟩, rfl⟩
  exact (Finset.card_le_card sub).trans <| Finset.card_image_le.trans
    ((R.cells B C).through_card_le L e (R.cells_bounded B C hfit hB hC))

end MatchingRow

/-- Simultaneous finite extraction with explicit menus and marked output matchings.
`D a` is the allowed number of occupied product bins at `a`; it need not be constant.
The menu size and site multiplicity are bounds on the common lists, *not* sums over rows. -/
theorem finite_packet_extraction (A : Finset ρ) (R : ρ → MatchingRow β γ ζ)
    (B : Binning β ι) (C : Binning γ κ) (D : ρ → ℕ) {L KB KC : ℕ} (hL : 0 < L)
    (hB : B.Bounded KB) (hC : C.Bounded KC) (hf : ∀ a ∈ A, (R a).Fits B C)
    (hD : ∀ a ∈ A, ((R a).cells B C).occupied.card ≤ D a) :
    (B.packets L).card ≤ B.sites.card * KB ^ (L - 1) ∧
    (C.packets L).card ≤ C.sites.card * KC ^ (L - 1) ∧
    (∀ b, (B.through L b).card ≤ L * KB ^ (L - 1)) ∧
    (∀ c, (C.through L c).card ≤ L * KC ^ (L - 1)) ∧
    ∀ a ∈ A, ((R a).packetRow B C L).edges ⊆ B.packets L ×ˢ C.packets L ∧
      (R a).edges.card - (L - 1) * D a ≤ ((R a).packetRow B C L).edges.card ∧
      ∀ e, ((R a).usingEdge B C L e).card ≤ L * (min KB KC) ^ (L - 1) :=
  ⟨B.packets_card_le hL hB, C.packets_card_le hL hC, fun b => B.through_card_le L b hB,
    fun c => C.through_card_le L c hC, fun a ha => ⟨(R a).productPackets_subset B C (hf a ha) L,
      (R a).productPackets_lower B C hL (hD a ha),
      fun e => (R a).usingEdge_card_le B C (hf a ha) L e hB hC⟩⟩

/-- A tagged family version. Rows may have different occupancy budgets. Pairs realized at
multiple rows count once at each such row; they are not asserted distinct across rows. -/
theorem sum_productPackets_lower (A : Finset ρ) (R : ρ → MatchingRow β γ ζ)
    (B : Binning β ι) (C : Binning γ κ) (D : ρ → ℕ) {L : ℕ} (hL : 0 < L)
    (hD : ∀ a ∈ A, ((R a).cells B C).occupied.card ≤ D a) :
    (∑ a ∈ A, (R a).edges.card) - (L - 1) * (∑ a ∈ A, D a) ≤
      ∑ a ∈ A, ((R a).productPackets B C L).card := by
  have each (a : ρ) (ha : a ∈ A) : (R a).edges.card ≤
      ((R a).productPackets B C L).card + (L - 1) * D a := by
    have := (R a).productPackets_lower B C hL (hD a ha)
    omega
  have h := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  omega

end
end Erdos104.PacketCount
