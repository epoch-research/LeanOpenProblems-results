import Submission.ReservoirDef

/-! # Allocating bridges to authentic cluster jumps -/

namespace Erdos184

open SimpleGraph

variable {V K : Type*}

/-- Cluster adjacency witnessed by an edge of `E`. Edges internal to a cluster are ignored. -/
private def clusterGraph (cl : V → K) (E : Set (Sym2 V)) : SimpleGraph K where
  Adj X Y := X ≠ Y ∧ ∃ e ∈ E, Sym2.map cl e = s(X, Y)
  symm := ⟨fun _ _ ⟨hne, e, he, hk⟩ ↦ ⟨hne.symm, e, he, hk.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem cluster_reachable {G : SimpleGraph V} (cl : V → K) (E : Set (Sym2 V))
    {u v : V} (p : G.Walk u v) (hp : p.edgeSet ⊆ E) :
    (clusterGraph cl E).Reachable (cl u) (cl v) := by
  induction p with
  | nil => exact .rfl
  | @cons u v z huv p ih =>
    rw [Walk.edgeSet_cons] at hp
    have htail := ih ((Set.subset_insert _ _).trans hp)
    by_cases h : cl u = cl v
    · exact h ▸ htail
    · have hstep : (clusterGraph cl E).Adj (cl u) (cl v) :=
        ⟨h, s(u, v), hp (Set.mem_insert ..), rfl⟩
      exact hstep.reachable.trans htail

/-- Simplify the projected walk inside its own cluster graph. In particular every jump
of the resulting simple word is witnessed by an edge of the original walk. -/
private theorem authentic_word {G : SimpleGraph V} (cl : V → K) {u v : V} (p : G.Walk u v) :
    ∃ w : ClusterWord cl u v, ∀ j, ∃ e ∈ p.edgeSet, Sym2.map cl e = w.jump j := by
  obtain ⟨q, hq⟩ := (cluster_reachable cl p.edgeSet p Set.Subset.rfl).exists_isPath
  let w : ClusterWord cl u v :=
    { len := q.length
      word := fun j ↦ q.getVert j.val
      inj := fun a b hab ↦ Fin.ext (hq.getVert_injOn (Nat.le_of_lt_succ a.isLt)
        (Nat.le_of_lt_succ b.isLt) hab)
      left := q.getVert_zero
      right := q.getVert_length }
  exact ⟨w, fun j ↦ (q.adj_getVert_succ (i := j.val) j.isLt).2⟩

/-- Even as *unordered* cluster pairs, the jumps in one word are distinct. -/
private theorem jump_injective {cl : V → K} {u v : V} (w : ClusterWord cl u v) :
    Function.Injective w.jump := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact Fin.castSucc_inj.mp (w.inj h)
  · have h₁' := congrArg Fin.val (w.inj h₁)
    have h₂' := congrArg Fin.val (w.inj h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
    omega

/-- A jump requests an edge in the opposite half and with the specified cluster pair. -/
private def useKey {G : SimpleGraph V} {cl : V → K} {col : V → Cell} {n : ℕ}
    (F : MonoFamily G col n) (W : ∀ i, ClusterWord cl (F.p i).src (F.p i).dst)
    (ij : Σ i, Fin (W i).len) : Bool × Sym2 K :=
  (!(col (F.p ij.1).src).1, (W ij.1).jump ij.2)

/-- Each key's demand embeds into its supply. The two bounds come from forgetting the
jump position and from sending each jump to an authentic edge, respectively. -/
private theorem demand_embedding [Fintype V] {G : SimpleGraph V} {col : V → Cell} {n : ℕ}
    (F : MonoFamily G col n) (cl : V → K) (W : ∀ i, ClusterWord cl (F.p i).src (F.p i).dst)
    (auth : ∀ i j, ∃ e ∈ (F.p i).walk.edgeSet, Sym2.map cl e = (W i).jump j)
    (Supply : Bool → Sym2 K → Finset (Sym2 V))
    (hcap : ∀ h (k : Sym2 K), ¬ k.IsDiag → min n (requestEdges F cl (!h) k).card ≤ (Supply h k).card)
    (t : Bool × Sym2 K) : Nonempty ({ij // useKey F W ij = t} ↪ ↥(Supply t.1 t.2)) := by
  classical
  rcases t with ⟨h, k⟩
  let D := {ij // useKey F W ij = (h, k)}
  have path_inj : Function.Injective (fun x : D ↦ x.val.1) := by
    rintro ⟨⟨i, j⟩, hx⟩ ⟨⟨i', j'⟩, hy⟩ (hi : i = i')
    subst i'
    apply Subtype.ext
    apply congrArg (Sigma.mk i)
    exact jump_injective (W i) (congrArg Prod.snd (hx.trans hy.symm))
  have hpaths : Fintype.card D ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ path_inj
  choose ae hmem hmap using auth
  let witness (x : D) : Sym2 V := ae x.val.1 x.val.2
  have seen (x : D) : witness x ∈ (F.p x.val.1).walk.edgeSet := hmem _ _
  have requested (x : D) : witness x ∈ requestEdges F cl (!h) k := by
    have hh : (!(col (F.p x.val.1).src).1) = h := congrArg Prod.fst x.property
    have hk : (W x.val.1).jump x.val.2 = k := congrArg Prod.snd x.property
    simp only [requestEdges, Finset.mem_filter, mem_edgeFinset]
    exact ⟨(F.p x.val.1).walk.edges_subset_edgeSet (seen x), (hmap _ _).trans hk,
      x.val.1, seen x, by simpa only [Bool.not_not] using congrArg Bool.not hh⟩
  let req (x : D) : ↥(requestEdges F cl (!h) k) := ⟨witness x, requested x⟩
  have req_inj : Function.Injective req := by
    intro x y he
    apply path_inj
    by_contra hne
    have hxy : witness x = witness y := congrArg Subtype.val he
    exact Set.disjoint_left.mp (F.disj hne) (seen x) (hxy ▸ seen y)
  have hreq : Fintype.card D ≤ (requestEdges F cl (!h) k).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective req req_inj
  apply Function.Embedding.nonempty_of_card_le
  rcases isEmpty_or_nonempty D with hD | ⟨⟨x⟩⟩
  · change Fintype.card D ≤ _
    simp
  · have hn : ¬ k.IsDiag := by
      intro hd
      have hk : (W x.val.1).jump x.val.2 = k := congrArg Prod.snd x.property
      rw [← hk] at hd
      have he := congrArg Fin.val ((W x.val.1).inj (Sym2.mk_isDiag_iff.mp hd))
      simp at he
    simpa only [Fintype.card_coe] using (le_min hpaths hreq).trans (hcap h k hn)

/-- Embeddings on the separate fibers combine into a global injection provided that
membership in a supply determines its key. -/
private theorem combine_fibers {I T E : Type*} (key : I → T) (S : T → Finset E)
    (emb : ∀ t, Nonempty ({i // key i = t} ↪ ↥(S t)))
    (uniq : ∀ {t t' e}, e ∈ S t → e ∈ S t' → t = t') :
    ∃ f : I → E, (∀ i, f i ∈ S (key i)) ∧ Function.Injective f := by
  classical
  let pick (t : T) := Classical.choice (emb t)
  let f (i : I) : E := (pick (key i) ⟨i, rfl⟩).val
  have hf (t : T) (x : {i // key i = t}) : f x.val = (pick t x).val := by
    rcases x with ⟨i, rfl⟩
    rfl
  have hmem (i : I) : f i ∈ S (key i) := (pick (key i) ⟨i, rfl⟩).property
  refine ⟨f, hmem, ?_⟩
  intro i j hij
  have h : key i = key j := uniq (hmem i) (hij ▸ hmem j)
  let x : {a // key a = key j} := ⟨i, h⟩
  let y : {a // key a = key j} := ⟨j, rfl⟩
  have hval : (pick (key j) x).val = (pick (key j) y).val :=
    (hf _ x).symm.trans (hij.trans (hf _ y))
  exact congrArg Subtype.val ((pick (key j)).injective (Subtype.ext hval))

/-- Orient the endpoints of a supplied unordered edge along its requested jump. -/
private theorem orient_bridge {G : SimpleGraph V} {cl : V → K} {col : V → Cell}
    {h : Bool} {X Y : K} {e : Sym2 V}
    (he : ∃ a b, e = s(a, b) ∧ G.Adj a b ∧ Sym2.map cl e = s(X, Y) ∧
      (col a).1 = h ∧ (col b).1 = h ∧ (col a).2 ≠ (col b).2) :
    ∃ b : Bridge G cl col h X Y, b.edge = e := by
  obtain ⟨a, b, rfl, hab, hk, ha, hb, hd⟩ := he
  rcases Sym2.eq_iff.mp hk with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact ⟨⟨a, b, hab, hx, hy, ha, hb, hd⟩, rfl⟩
  · exact ⟨⟨b, a, hab.symm, hx, hy, hb, ha, hd.symm⟩, Sym2.eq_swap⟩

/-- Choose simple cluster words for all the paths and allocate a different opposite-half
bridge to every jump. A supply need only cover the smaller of the number of paths and
the number of authenticating request edges. -/
theorem allocate_bridges [Fintype V] [Fintype K] (G : SimpleGraph V) (cl : V → K)
    (col : V → Cell) {n : ℕ} (F : MonoFamily G col n) (Supply : Bool → Sym2 K → Finset (Sym2 V))
    (hs : ∀ h k e, e ∈ Supply h k → ∃ a b, e = s(a, b) ∧ G.Adj a b ∧ Sym2.map cl e = k ∧
      (col a).1 = h ∧ (col b).1 = h ∧ (col a).2 ≠ (col b).2)
    (hcap : ∀ h (k : Sym2 K), ¬ k.IsDiag → min n (requestEdges F cl (!h) k).card ≤ (Supply h k).card) :
    ∃ (W : ∀ i, ClusterWord cl (F.p i).src (F.p i).dst)
      (B : ∀ i (j : Fin (W i).len), Bridge G cl col (!(col (F.p i).src).1)
        ((W i).word j.castSucc) ((W i).word j.succ)),
      (∀ i j, (B i j).edge ∈ Supply (!(col (F.p i).src).1) ((W i).jump j)) ∧
        Function.Injective (fun ij : (Σ i, Fin (W i).len) ↦ (B ij.1 ij.2).edge) := by
  classical
  choose W auth using fun i : Fin n ↦ authentic_word cl (F.p i).walk
  have uniq {t t' : Bool × Sym2 K} {e : Sym2 V} (he : e ∈ Supply t.1 t.2)
      (he' : e ∈ Supply t'.1 t'.2) : t = t' := by
    obtain ⟨a, b, hab, _, hk, ha, _, _⟩ := hs _ _ _ he
    obtain ⟨c, d, hcd, _, hk', hc, hd, _⟩ := hs _ _ _ he'
    refine Prod.ext ?_ (hk.symm.trans hk')
    rcases Sym2.eq_iff.mp (hab.symm.trans hcd) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ha.symm.trans hc
    · exact ha.symm.trans hd
  obtain ⟨f, hf, hf_inj⟩ := combine_fibers (useKey F W) (fun t ↦ Supply t.1 t.2)
    (demand_embedding F cl W auth Supply hcap) uniq
  have orient (i : Fin n) (j : Fin (W i).len) :
      ∃ b : Bridge G cl col (!(col (F.p i).src).1) ((W i).word j.castSucc) ((W i).word j.succ),
        b.edge = f ⟨i, j⟩ := orient_bridge (hs _ _ _ (hf ⟨i, j⟩))
  choose B hB using orient
  refine ⟨W, B, ?_, ?_⟩
  · intro i j
    rw [hB]
    exact hf ⟨i, j⟩
  · intro x y he
    exact hf_inj ((hB x.1 x.2).symm.trans (he.trans (hB y.1 y.2)))

end Erdos184
