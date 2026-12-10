import Submission.EGPathAugment
/-! # A linear decomposition into simple paths, with bounded endpoint multiplicity -/
namespace EG.PathPack
variable {V : Type*} [DecidableEq V]

private theorem incident_iff {R : Finset (Sym2 V)} {x : V} : x ∈ verts R ↔ ∃ y, s(x,y) ∈ R := by
  constructor
  · intro h; obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp <| Sym2.mem_toFinset.mp hx
    exact ⟨y,he⟩
  · rintro ⟨y,h⟩; exact Finset.mem_biUnion.mpr ⟨_,h,by simp⟩

private theorem endpoints_mem {R : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ R) :
    x ∈ verts R ∧ y ∈ verts R :=
  ⟨incident_iff.mpr ⟨_,h⟩, incident_iff.mpr ⟨_,Sym2.eq_swap (a:=x) (b:=y) ▸ h⟩⟩

private theorem verts_sub {E F : Finset (Sym2 V)} (h : E ⊆ F) : verts E ⊆ verts F := by
  intro x hx; obtain ⟨y,hy⟩ := incident_iff.mp hx; exact incident_iff.mpr ⟨y,h hy⟩

/-- All sites have 1--3 tokens. Among the still-active sites there is at most one deficit
and at most one surplus, which can be transported by orienting the next edge. -/
private structure Balanced (c : V → ℕ) (X A : Finset V) : Prop where
  bounds : ∀ z ∈ X, 1 ≤ c z ∧ c z ≤ 3
  low : ∀ z ∈ A, ∀ w ∈ A, c z < 2 → c w < 2 → z = w
  high : ∀ z ∈ A, ∀ w ∈ A, 2 < c z → 2 < c w → z = w

private structure Eligible (c : V → ℕ) (A : Finset V) (u v : V) : Prop where
  receive : c u < 3
  donate : 1 < c v
  low : c v = 2 → ∀ z ∈ A, c z < 2 → z = u
  high : c u = 2 → ∀ z ∈ A, 2 < c z → z = v

private theorem choose_edge {c : V → ℕ} {R : Finset (Sym2 V)} {X : Finset V}
    (hs : simple R) (hn : R.Nonempty) (hb : Balanced c X (verts R)) :
    ∃ u v, s(u,v) ∈ R ∧ Eligible c (verts R) u v := by
  classical
  by_cases lo : ∃ u ∈ verts R, c u < 2
  · obtain ⟨u,hu,hl⟩ := lo
    obtain ⟨v,he⟩ := incident_iff.mp hu
    have hv := (endpoints_mem he).2
    have hne : v ≠ u := fun e => hs u (e ▸ he)
    have hh : ¬ c v < 2 := fun hv' => hne (hb.low v hv u hu hv' hl)
    exact ⟨u,v,he,⟨by omega,by omega,fun _ z hz hz' => hb.low z hz u hu hz' hl,by omega⟩⟩
  by_cases hi : ∃ v ∈ verts R, 2 < c v
  · obtain ⟨v,hv,hh⟩ := hi
    obtain ⟨u,he⟩ := incident_iff.mp hv
    rw [Sym2.eq_swap] at he
    have hu := (endpoints_mem he).1
    have hne : u ≠ v := fun e => hs v (e ▸ he)
    have hl : ¬ 2 < c u := fun hu' => hne (hb.high u hu v hv hu' hh)
    exact ⟨u,v,he,⟨by omega,by omega,by omega,fun _ z hz hz' => hb.high z hz v hv hz' hh⟩⟩
  obtain ⟨e,he⟩ := hn; obtain ⟨u,v⟩ := e
  obtain ⟨hu,hv⟩ := endpoints_mem he
  push Not at lo hi
  exact ⟨u,v,he,⟨by have := hi u hu; omega,by have := lo v hv; omega,
    by intro _ z hz; have := lo z hz; omega,by intro _ z hz; have := hi z hz; omega⟩⟩

private theorem balanced_transfer {c c' : V → ℕ} {X A A' : Finset V} {u v : V}
    (huv : u ≠ v) (uX : u ∈ X) (vX : v ∈ X) (hb : Balanced c X A) (h : Eligible c A u v)
    (hA : A' ⊆ A) (delta : ∀ z, c' z + (if z = v then 1 else 0) = c z + (if z = u then 1 else 0)) :
    Balanced c' X A' := by
  classical
  have du : c' u = c u + 1 := by simpa [huv] using delta u
  have dv : c' v + 1 = c v := by simpa [huv.symm] using delta v
  have dn {z} (xu : z ≠ u) (xv : z ≠ v) : c' z = c z := by simpa [xu,xv] using delta z
  have bu := hb.bounds u uX; have bv := hb.bounds v vX
  have recv := h.receive; have don := h.donate
  refine ⟨?_,?_,?_⟩
  · intro z hz; have := hb.bounds z hz
    by_cases a : z = u
    · subst z; omega
    by_cases b : z = v
    · subst z; omega
    exact dn a b ▸ this
  · intro z hz w hw hz' hw'
    have hz := hA hz; have hw := hA hw
    by_contra ne
    by_cases zu : z = u <;> by_cases zv : z = v <;> by_cases wu : w = u <;> by_cases wv : w = v <;>
      first | (subst_vars; omega) | (grind [Eligible.low, Balanced.low])
  · intro z hz w hw hz' hw'
    have hz := hA hz; have hw := hA hw
    by_contra ne
    by_cases zu : z = u <;> by_cases zv : z = v <;> by_cases wu : w = u <;> by_cases wv : w = v <;>
      first | (subst_vars; omega) | (grind [Eligible.high, Balanced.high])

/-- Orient the next unprocessed edge so that no site loses its last endpoint, or gains a fourth. -/
private theorem finish (E R : Finset (Sym2 V)) (X : Finset V) (D : Multiset (List V))
    (hs : simple E) (hx : verts E ⊆ X) (hR : R ⊆ E)
    (hn : ∀ l ∈ D, l.Nodup) (he : D.bind edges = (E \ R).val)
    (hb : Balanced (fun z => (D.bind ends).count z) X (verts R)) :
    ∃ D' : Multiset (List V), (∀ l ∈ D', l.Nodup) ∧ D'.card = D.card ∧ D'.bind edges = E.val ∧
      ∀ z ∈ X, 1 ≤ (D'.bind ends).count z ∧ (D'.bind ends).count z ≤ 3 := by
  classical
  by_cases h : R = ∅
  · subst R; exact ⟨D,hn,rfl,by simpa using he,hb.bounds⟩
  obtain ⟨u,v,hmem,helm⟩ := choose_edge (R:=R) (fun z hz => hs z (hR hz))
    (Finset.nonempty_iff_ne_empty.mpr h) hb
  have hne : u ≠ v := by rintro rfl; exact hs _ (hR hmem)
  have hh := endpoints_mem (hR hmem)
  have hpos : ∀ z, z = v ∨ s(u,z) ∈ E \ R → z ∈ D.bind ends := by
    intro z hz; apply Multiset.count_pos.mp; apply (hb.bounds z _).1; apply hx
    rcases hz with rfl|hz
    · exact hh.2
    · exact (endpoints_mem (Finset.mem_sdiff.mp hz).1).2
  obtain ⟨D',hn',hc',he',hend⟩ := insert_edge he hn (fun z hz => hs z (Finset.mem_sdiff.mp hz).1)
    hne (by simp [hmem]) hpos
  have eqR : E \ R.erase s(u,v) = insert s(u,v) (E \ R) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    grind
  have hed : D'.bind edges = (E \ R.erase s(u,v)).val := by
    rw [eqR, Finset.insert_val_of_notMem (by simp [hmem]), he', he, ← Multiset.singleton_add, add_comm]
  have hb' : Balanced (fun z => (D'.bind ends).count z) X (verts (R.erase s(u,v))) := by
    apply balanced_transfer hne (hx hh.1) (hx hh.2) hb helm (verts_sub (Finset.erase_subset _ _))
    intro z; simpa only [Multiset.count_add, Multiset.count_singleton] using
      congrArg (Multiset.count z) hend
  obtain ⟨K,hnK,hcK,heK,htK⟩ := finish E (R.erase s(u,v)) X D' hs hx
    ((Finset.erase_subset _ _).trans hR) hn' hed hb'
  exact ⟨K,hnK,hcK.trans hc',heK,htK⟩
termination_by R.card
decreasing_by exact Finset.card_erase_lt_of_mem hmem

/-- Multiset form. Singleton vertex paths can be used as padding. No site carries more than
three endpoint occurrences (a singleton vertex path contributes two). -/
theorem path_multiset (E : Finset (Sym2 V)) (hs : simple E) :
    ∃ D : Multiset (List V), (∀ l ∈ D, l.Nodup) ∧ D.card = (verts E).card ∧ D.bind edges = E.val ∧
      ∀ z ∈ verts E, 1 ≤ (D.bind ends).count z ∧ (D.bind ends).count z ≤ 3 := by
  let X := verts E
  let D := X.val.map (fun v => [v])
  have hn : ∀ l ∈ D, l.Nodup := by
    intro l hl; obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hl; simp
  have he : D.bind edges = (E \ E).val := by simp [D, Multiset.bind_map, edges]
  have hend : D.bind ends = X.val + X.val := by
    simp [D, ends, first, Multiset.bind_map]
    simpa using Multiset.bind_singleton (s := X.val) id
  have count (z : V) (hz : z ∈ X) : (D.bind ends).count z = 2 := by
    have hc := Multiset.count_eq_one_of_mem X.nodup (show z ∈ X.val from hz)
    simp [hend,hc]
  have hb : Balanced (fun z => (D.bind ends).count z) X (verts E) :=
    ⟨fun z hz => by simp [count z hz], fun z hz => by simp [count z hz],
      fun z hz => by simp [count z hz]⟩
  obtain ⟨K,h₁,h₂,h₃,h₄⟩ := finish E E X D hs (by rfl) (by rfl) hn he hb
  exact ⟨K,h₁,by simpa [D,X] using h₂,h₃,h₄⟩

omit [DecidableEq V] in
private theorem length_two_of_mem_edges {e : Sym2 V} {l : List V} (h : e ∈ edges l) : 2 ≤ l.length := by
  cases l with
  | nil => simp [edges] at h
  | cons x l => cases l with
    | nil => simp [edges] at h
    | cons y l => simp

end EG.PathPack

namespace EG
open PathPack
variable {V : Type*} [DecidableEq V]

/-- Every finite simple graph has an edge partition into at most as many simple paths
as non-isolated vertices. The path-end multiplicity is bounded by three. -/
theorem linear_path_pack (E : Finset (Sym2 V)) (hs : simple E) :
    ∃ P : Finset (List V), P.card ≤ (verts E).card ∧
      (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length) ∧ (P : Set (List V)).PairwiseDisjoint pathEdges ∧
      P.biUnion pathEdges = E ∧ ∀ z ∈ verts E, (P.val.bind ends).count z ≤ 3 := by
  classical
  obtain ⟨D,hn,hc,he,ht⟩ := path_multiset E hs
  let P := D.toFinset.filter (fun l => 2 ≤ l.length)
  have mem {l} : l ∈ P ↔ l ∈ D ∧ 2 ≤ l.length := by simp [P]
  refine ⟨P, (Finset.card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans_eq hc),
    fun l hl => ⟨hn _ (mem.mp hl).1,(mem.mp hl).2⟩, ?_, ?_, ?_⟩
  · have nd : (D.bind edges).Nodup := he ▸ E.nodup
    have hd := (Multiset.nodup_bind.mp nd).2
    intro a ha b hb ne
    have hd' : Disjoint (edges a) (edges b) := hd.forall (mem.mp ha).1 (mem.mp hb).1 ne
    apply Finset.disjoint_left.mpr
    intro e ha' hb'
    rw [← edges_toFinset] at ha' hb'
    exact Multiset.disjoint_left.mp hd' (Multiset.mem_toFinset.mp ha') (Multiset.mem_toFinset.mp hb')
  · ext e
    change e ∈ P.biUnion pathEdges ↔ e ∈ E.val
    rw [← he, Multiset.mem_bind, Finset.mem_biUnion]
    constructor
    · rintro ⟨l,hl,he⟩
      exact ⟨l,(mem.mp hl).1,by simpa [← edges_toFinset] using he⟩
    · rintro ⟨l,hl,he⟩
      exact ⟨l,mem.mpr ⟨hl,length_two_of_mem_edges he⟩,by simpa [← edges_toFinset] using he⟩
  · intro z hz
    have hPD : P.val ≤ D := (Finset.val_le_iff.mpr (Finset.filter_subset ..)).trans D.dedup_le
    obtain ⟨R,hr⟩ := exists_add_of_le hPD
    have h := (ht z hz).2
    rw [hr,Multiset.add_bind,Multiset.count_add] at h
    exact (Nat.le_add_right _ _).trans h

/-- In the mixed weak Lovász formulation, one can take `C = 1` and no leftover edges. -/
theorem weak_lovasz (E : Finset (Sym2 V)) (hs : simple E) :
    ∃ (P : Finset (List V)) (H : Finset (Sym2 V)), H ⊆ E ∧ cost H + P.card ≤ (verts E).card ∧
      (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length) ∧ (P : Set (List V)).PairwiseDisjoint pathEdges ∧
      Disjoint H (P.biUnion pathEdges) ∧ E = H ∪ P.biUnion pathEdges := by
  obtain ⟨P,hc,hP,hd,he,_⟩ := linear_path_pack E hs
  have hz : cost (∅ : Finset (Sym2 V)) = 0 := Nat.eq_zero_of_le_zero (cost_le_card _)
  exact ⟨P,∅,by simp,by simpa [hz] using hc,hP,hd,by simp,by simpa using he.symm⟩

/-- Handy conversion from endpoint occurrence counts to a bound on the number of incident paths. -/
theorem path_end_card_le (P : Finset (List V)) (z : V) :
    (P.filter (fun l => l.head? = some z ∨ l.getLast? = some z)).card ≤ (P.val.bind ends).count z := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert l P hl ih =>
    rw [Finset.insert_val_of_notMem hl, Multiset.cons_bind, Multiset.count_add]
    by_cases h : l.head? = some z ∨ l.getLast? = some z
    · have h' : z ∈ ends l := by
        rcases h with h|h <;> simp [ends,first,h]
      have hc := Multiset.count_pos.mpr h'
      simp [Finset.filter_insert, h, hl]; omega
    · simp [Finset.filter_insert,h]; omega

universe u
/-- Universe-polymorphic weak Lovász bound with the requested absolute constant. -/
theorem weak_lovasz_bound : ∃ C : ℕ, ∀ {W : Type u} [DecidableEq W] (E : Finset (Sym2 W)),
    simple E → ∃ (P : Finset (List W)) (H : Finset (Sym2 W)), H ⊆ E ∧
      cost H + P.card ≤ C * (verts E).card ∧ (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length) ∧
      (P : Set (List W)).PairwiseDisjoint pathEdges ∧ Disjoint H (P.biUnion pathEdges) ∧
      E = H ∪ P.biUnion pathEdges := by
  refine ⟨1, ?_⟩
  intro W _ E hs
  simpa only [one_mul] using weak_lovasz E hs

end EG
