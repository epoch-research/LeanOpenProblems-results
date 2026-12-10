import Submission.EG.RouteDegree

/-! # Requests and load ledger

Indices distinguish occurrences, not just request values. The public list
specialization uses `Fin requests.length`. Endpoint sets must be disjoint for
distinct requests of the **same** packet; no such restriction is made between
packets. A trivial request charges one unit of terminal load and uses no edges.
-/
namespace EG.Route

structure Request where
  x : ℕ
  y : ℕ
  packet : ℕ
  extra : VSet
  deriving DecidableEq

def Request.ends (r : Request) : VSet := {r.x, r.y}

/-- Treat the extra bans as internal bans: callers can supply an entire body
including its endpoints. -/
def Request.allowed (r : Request) (S : VSet) : VSet := S \ (r.extra \ r.ends)

/-- Sufficient uniform numerical bounds, with threshold `T = h/8` and edge
length cap `ℓ`. The four terms in `bans` count hot vertices, extra body bans,
packet terminals, and vertices on already routed links of this packet. -/
structure Budget (h : ℝ) (s m D b B ℓ : ℕ) : Prop where
  pos : 0 < h
  length : 6 * (s : ℝ) / h ≤ ℓ
  degree : h/8 + 2 + D ≤ h/4
  bans : 2 * (m : ℝ) * ℓ / (h/8) + B + 2*b + (b : ℝ)*(ℓ+1) ≤ h/4

variable {ι : Type*}

/-- Counts, among `I`, requests terminating at `v`. Endpoints shared by
*different* requests are counted with multiplicity. -/
def load (q : ι → Request) (I : Finset ι) (v : ℕ) : ℕ :=
  (I.filter fun i => v ∈ (q i).ends).card

def packetMembers (q : ι → Request) (I : Finset ι) (k : ℕ) : Finset ι :=
  I.filter fun i => (q i).packet = k

/-- Input-side bounds only; there are no paths or routability assumptions in `Demand`. -/
structure Demand [Fintype ι] (q : ι → Request) (S : VSet) (m D b B : ℕ) : Prop where
  count : Fintype.card ι ≤ m
  ends : ∀ i, (q i).ends ⊆ S
  terminal_load : ∀ v ∈ S, load q Finset.univ v ≤ D
  packet_size : ∀ k, (packetMembers q Finset.univ k).card ≤ b
  separate : ∀ ⦃i j⦄, i ≠ j → (q i).packet = (q j).packet → Disjoint (q i).ends (q j).ends
  extra_size : ∀ i, (q i).extra.card ≤ B

/-- Exactly the edges spent on requests in `I`. -/
def usedEdges (I : Finset ι) (p : ι → List ℕ) : Edges := I.biUnion (fun i => pathEdges (p i))

theorem Path.mono {E E' S S' x y l} (hp : Path E S x y l) (he : E ⊆ E') (hs : S ⊆ S') :
    Path E' S' x y l := { hp with edges := hp.edges.trans he, vertices := hp.vertices.trans hs }

/-- A short link avoiding its body and all other terminals of this packet,
including terminals of requests not yet routed. -/
structure Fits (q : ι → Request) (E : Edges) (S : VSet) (ℓ : ℕ) (i : ι) (l : List ℕ) : Prop where
  path : Path E ((q i).allowed S) (q i).x (q i).y l
  length : (line l).length ≤ ℓ
  reserved : ∀ j, i ≠ j → (q i).packet = (q j).packet → Disjoint l.toFinset (q j).ends

/-- Different links always have disjoint edges, and links in a single packet
have disjoint *vertex* sets (including the endpoints). -/
structure Compatible (r r' : Request) (l l' : List ℕ) : Prop where
  edges : Disjoint (pathEdges l) (pathEdges l')
  packet : r.packet = r'.packet → Disjoint l.toFinset l'.toFinset

theorem Compatible.symm {r r' l l'} (hc : Compatible r r' l l') : Compatible r' r l' l :=
  ⟨hc.edges.symm, fun he => (hc.packet he.symm).symm⟩

/-- Partial routing invariant. Only entries indexed by `I` matter. The load
on the right of `degree` is the **spent** terminal load, not the full budget. -/
structure State (q : ι → Request) (E : Edges) (S : VSet) (h : ℝ) (ℓ : ℕ)
    (I : Finset ι) (p : ι → List ℕ) : Prop where
  fits : ∀ i ∈ I, Fits q E S ℓ i (p i)
  pairs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Compatible (q i) (q j) (p i) (p j)
  degree : ∀ v ∈ S, ((nbr (usedEdges I p) v S).card : ℝ) ≤ h/8 + 2 + load q I v

theorem State.empty {q : ι → Request} {E S h ℓ} (hh : 0 ≤ h) (p : ι → List ℕ) :
    State q E S h ℓ ∅ p := by
  refine ⟨by simp, by simp, fun v _ => ?_⟩
  simp [usedEdges, nbr, load]
  linarith

variable {q : ι → Request} {E : Edges} {S : VSet} {h : ℝ} {s m D b B ℓ : ℕ}
  {I : Finset ι} {p : ι → List ℕ}

theorem State.used_inside (st : State q E S h ℓ I p) : usedEdges I p ⊆ inside E S :=
  Finset.biUnion_subset.mpr fun i hi =>
    ((st.fits i hi).path.mono (Finset.Subset.refl E) Finset.sdiff_subset).edges_inside

theorem State.card_used (st : State q E S h ℓ I p) : (usedEdges I p).card ≤ I.card * ℓ :=
  Finset.card_biUnion_le_card_mul I _ ℓ fun i hi => (List.toFinset_card_le (l := line (p i))).trans (st.fits i hi).length

theorem State.max_degree [Fintype ι] (st : State q E S h ℓ I p) (bd : Budget h s m D b B ℓ)
    (dem : Demand q S m D b B) (v : ℕ) (hv : v ∈ S) : ((nbr (usedEdges I p) v S).card : ℝ) ≤ h/4 := by
  have hload : load q I v ≤ D := (Finset.card_le_card
    (Finset.filter_subset_filter (fun i => v ∈ (q i).ends) (Finset.subset_univ I))).trans (dem.terminal_load v hv)
  exact (st.degree v hv).trans ((add_le_add_right (Nat.cast_le.mpr hload) _).trans bd.degree)

theorem State.card_hot [Fintype ι] (st : State q E S h ℓ I p) (hh : 0 < h) (hm : Fintype.card ι ≤ m) :
    ((hot (usedEdges I p) S (h/8)).card : ℝ) ≤ 2 * (m : ℝ) * ℓ / (h/8) := by
  have hc : (usedEdges I p).card ≤ m * ℓ := st.card_used.trans
    (Nat.mul_le_mul_right _ ((Finset.card_le_univ I).trans hm))
  apply (card_hot_le _ _ (by positivity : 0 < h/8)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2 * (usedEdges I p).card ≤ 2 * m * ℓ by rw [Nat.mul_assoc]; omega)

end EG.Route
