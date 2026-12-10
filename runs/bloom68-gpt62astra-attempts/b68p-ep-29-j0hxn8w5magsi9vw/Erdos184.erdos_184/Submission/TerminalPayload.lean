import Submission.TerminalAccess
import Submission.PackBasic
import Submission.Routing

/-! # Partition a payload missing one pool and assign its accesses

Paths are indexed by list positions. The two endpoint roles have separate
fibers of size at most two; thus even coinciding vertices on different paths
get different tickets. -/

namespace EG184.Terminal
open Finset SimpleGraph Routing

variable {V : Type*} [Fintype V] {U : Bool → Finset V} {j : Bool} {E : Finset (Sym2 V)}

/-- `true` is the base (first port on the return), `false` the tip. -/
structure Payload (U : Bool → Finset V) (j : Bool) (E : Finset (Sym2 V)) where
  k : ℕ
  number : k ≤ 2 * Fintype.card V
  path : Fin k → Strand V
  simple : ∀ i, (path i).vertices.Nodup
  length : ∀ i, 2 ≤ (path i).vertices.length
  outside : ∀ i x, x ∈ (path i).vertices → x ∉ U j
  ledger : ∑ i, (path i).edges = E.val
  ticket : Bool × Fin k ↪ Slot V
  port : ∀ z, ticket z ∈ ports U j
  base : ∀ i, (ticket (true,i)).1 = (path i).base
  tip : ∀ i, (ticket (false,i)).1 = (path i).tip

open scoped Classical in
private theorem label_fibers {α β : Type*} (P : List α) (f : α → β)
    (hc : ∀ v, (P.map f).count v ≤ 2) :
    ∃ c : Fin P.length → Fin 2, ∀ i i', f (P.get i) = f (P.get i') → c i = c i' → i = i' := by
  classical
  let endAt (i : Fin P.length) := f (P.get i)
  let I (v : β) := {i : Fin P.length // v = endAt i}
  have bound (v : β) : Fintype.card (I v) ≤ 2 := by
    calc Fintype.card (I v) = ((univ.val.map endAt).count v) := by
           rw [Fintype.card_subtype, Multiset.count_map]; rfl
         _ = (P.map f).count v := by
           rw [Fin.univ_val_map, ← Multiset.coe_count]
           change Multiset.count v (List.ofFn (f ∘ P.get) : List β) = _
           rw [← List.map_ofFn, List.ofFn_get]
         _ ≤ 2 := hc _
  let code (v : β) : I v ↪ Fin 2 := (Fintype.equivFin (I v)).toEmbedding.trans (Fin.castLEEmb (bound v))
  refine ⟨fun i => code (endAt i) ⟨i,rfl⟩, ?_⟩
  intro i i' h e
  have transport (v v' : β) (h : v = v') (i : Fin P.length) (hi : v' = endAt i) :
      code v' ⟨i,hi⟩ = code v ⟨i,h.trans hi⟩ := by subst v'; rfl
  have ee := e.trans (transport _ _ h i' rfl)
  exact congrArg Subtype.val ((code _).injective ee)

open scoped Classical in
/-- Partition the actual assigned edges on the complement subtype, so that
all payload vertices, not just their terminals, miss the pool. -/
theorem exists_payload (hs : E ⊆ (U j)ᶜ.sym2) (hn : ∀ e ∈ E, ¬e.IsDiag) :
    Nonempty (Payload U j E) := by
  classical
  let D := (U j)ᶜ
  obtain ⟨P, hp, hnum, hends⟩ := exists_bounded_path_partition (pieceGraph D E)
  let f (b : Bool) : Strand D → D := if b then Strand.base else Strand.tip
  have labels (b : Bool) : ∃ c : Fin P.length → Fin 2,
      ∀ i i', f b (P.get i) = f b (P.get i') → c i = c i' → i = i' := by
    cases b
    · exact label_fibers P Strand.tip (fun v => (hends v).1)
    · exact label_fibers P Strand.base (fun v => (hends v).2)
  choose c hc using labels
  let t (z : Bool × Fin P.length) : Slot V := ((f z.1 (P.get z.2)).val,j,z.1,c z.1 z.2)
  have inj : Function.Injective t := by
    rintro ⟨b,i⟩ ⟨d,i'⟩ he
    obtain rfl : b = d := congrArg (fun t : Slot V => t.2.2.1) he
    exact Prod.ext rfl (hc b i i' (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun t : Slot V => t.2.2.2) he))
  let emb : D ↪ V := Function.Embedding.subtype (· ∈ D)
  refine ⟨⟨P.length, ?_, fun i => (P.get i).map emb, ?_, ?_, ?_, ?_, ⟨t,inj⟩, ?_, ?_, ?_⟩⟩
  · exact hnum.trans (Nat.mul_le_mul_left _ (by simpa only [Fintype.card_coe] using card_le_univ D))
  · intro i; exact (Strand.vertices_map ..) ▸ (hp.simple _ (P.get_mem i)).map emb.injective
  · intro i
    simp only [Strand.vertices_map, List.length_map, Strand.length_vertices]
    have := Multiset.card_pos.mpr (hp.nontrivial _ (P.get_mem i)); omega
  · intro i x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (Strand.vertices_map .. ▸ hx)
    exact mem_compl.mp y.property
  · simp only [Strand.edges_map, ← List.sum_ofFn]
    change (List.ofFn ((fun p : Strand D => p.edges.map (Sym2.map emb)) ∘ P.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
    change (P : Multiset (Strand D)).bind (fun p => p.edges.map (Sym2.map emb)) = E.val
    rw [← Multiset.map_bind, hp.partition]
    exact congrArg Finset.val (map_pieceGraph_edgeFinset hs hn)
  · intro z; exact mem_ports.mpr ⟨mem_compl.mp (f z.1 (P.get z.2)).property, rfl⟩
  · intro i; exact (Strand.base_map emb (P.get i)).symm
  · intro i; exact (Strand.tip_map emb (P.get i)).symm

namespace Payload
variable (P : Payload U j E) {G : SimpleGraph V} {l : ℕ} {a : Slot V → V}

/-- Assign one unit of any nonnegative slot weight to each endpoint occurrence. -/
private theorem charge {M : Type*} [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M]
    (w : Slot V → M) (s : Finset (Slot V)) (hs : ∀ z, P.ticket z ∈ s) :
    (∑ i, (w (P.ticket (true,i)) + w (P.ticket (false,i)))) ≤ ∑ t ∈ s, w t := by
  classical
  have sub : univ.map P.ticket ⊆ s := by
    intro t ht; obtain ⟨z,_,rfl⟩ := mem_map.mp ht; exact hs z
  calc _ = ∑ z : Bool × Fin P.k, w (P.ticket z) := by rw [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
       _ = ∑ t ∈ univ.map P.ticket, w t := (sum_map ..).symm
       _ ≤ _ := sum_le_sum_of_subset sub

/-- Singleton groups have no peer overhead; the payload is entirely outside. -/
def requests (a : Slot V → V) (i : Fin P.k) : Request V (Fin P.k) :=
  ⟨a (P.ticket (true,i)), a (P.ticket (false,i)), i, ∅⟩

theorem terminal_bound (A : Reserved G U l (eligible U) a) (v : V) :
    terminalUses (P.requests a) univ v ≤ l := by
  classical
  let w (t : Slot V) := if v = a t then 1 else 0
  have h := P.charge w (eligible U) (fun z => (mem_filter.mp (P.port z)).1)
  have count : (∑ t ∈ eligible U, w t) = ((eligible U).filter fun t => a t = v).card := by
    rw [card_filter]; apply sum_congr rfl; intro t _; simp [w, eq_comm]
  exact h.trans (count ▸ A.load v)

/-- The charged *unordered* access multiset (unlike a mere union of edges)
fits inside the pool's reservations. -/
theorem access_bound (A : Reserved G U l (eligible U) a) :
    (∑ i, (({s((P.path i).base,a (P.ticket (true,i)))} : Multiset (Sym2 V)) +
      {s((P.path i).tip,a (P.ticket (false,i)))})) ≤ (reservedEdges U a j).val := by
  classical
  let edge (t : Slot V) := s(t.1,a t)
  have h := P.charge (fun t => ({edge t} : Multiset _)) _ P.port
  have eq : (∑ t ∈ ports U j, ({edge t} : Multiset _)) = (reservedEdges U a j).val := by
    rw [← sum_multiset_singleton (reservedEdges U a j), reservedEdges, sum_image]
    exact A.unique.mono (fun _ ht => (mem_filter.mp ht).1)
  simpa only [edge, P.tip, P.base] using h.trans_eq eq

end Payload
end EG184.Terminal
