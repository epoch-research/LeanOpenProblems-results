import Submission.LowerHost

namespace T571.Lower

open T571.Alg SimpleGraph Finset

/-- Choose distinct packet indices and distinct scalar entries in one vertex of each.
If the greedy procedure gets stuck at `k`, all remaining representatives are
vertices over the same `k`-element alphabet. -/
private theorem greedy_entries {a b B t : ℕ} {K : Type} (hab : a ≤ b)
    (ht : B + 2 * B ^ b < t) (v : Fin t ↪ Vertex a b K) :
    ∃ (J : Fin B ↪ Fin t) (y : Fin B ↪ K), ∀ i, y i ∈ entries (v (J i)) := by
  classical
  have fresh {k : ℕ} (hk : k < B) (J : Fin k ↪ Fin t) (y : Fin k ↪ K) :
      ∃ i ∉ Set.range J, ∃ z ∈ entries (v i), z ∉ Set.range y := by
    by_contra! stop
    let P := univ.map J
    let A := univ.map y
    have hlift (i : ↥(Pᶜ : Finset (Fin t))) : ∃ w : Vertex a b A, mapVertex Subtype.val w = v i := by
      apply lift_vertex A
      have hi : (i : Fin t) ∉ Set.range J := by
        rintro ⟨j, hj⟩
        exact (mem_compl.mp i.property) (mem_map.mpr ⟨j, mem_univ _, hj⟩)
      intro z hz
      simpa [A, Set.mem_range] using stop i hi z hz
    choose w hw using hlift
    have hw' : Function.Injective w := by
      intro i j h
      exact Subtype.ext (v.injective ((hw i).symm.trans ((congrArg (mapVertex Subtype.val) h).trans (hw j))))
    have hle := Fintype.card_le_of_injective w hw'
    rw [card_vertex hab] at hle
    have hrem : t-k ≤ 2 * k ^ b := by
      simpa only [Fintype.card_coe, Finset.card_compl, A, P, Finset.card_map,
        Finset.card_univ, Fintype.card_fin] using hle
    have hpow : k^b ≤ B^b := Nat.pow_le_pow_left hk.le b
    omega
  have pick (k : ℕ) : k ≤ B → ∃ (J : Fin k ↪ Fin t) (y : Fin k ↪ K),
      ∀ i, y i ∈ entries (v (J i)) := by
    induction k with
    | zero => exact fun _ ↦ ⟨.ofIsEmpty, .ofIsEmpty, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨J,y,h⟩ := ih (by omega)
      obtain ⟨i,hi,z,hz,hz'⟩ := fresh (by omega) J y
      refine ⟨Fin.Embedding.cons J hi, Fin.Embedding.cons y hz', ?_⟩
      intro j
      refine Fin.cases ?_ (fun s ↦ ?_) j
      · simpa using hz
      · simpa using h s
  exact pick B le_rfl

/-- Enumerate the union of the disjoint edge sets of the selected packets. -/
private theorem enumerate_edges {E : Type} {t T b : ℕ} (L : Fin t → Finset E)
    (hc : ∀ i, (L i).card = b) (hd : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (J : Fin T ↪ Fin t) : ∃ p : Fin (b*T) ↪ E, ∀ e, ∃ i, p e ∈ L (J i) := by
  classical
  let F := univ.biUnion (fun i ↦ L (J i))
  have hF : F.card = b*T := by
    dsimp only [F]
    rw [card_biUnion]
    · simp [hc, Nat.mul_comm]
    · intro i _ j _ hij
      exact hd (J.injective.ne hij)
  let e : F ≃ Fin (b*T) := Fintype.equivFinOfCardEq (by simpa using hF)
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _), fun k ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (e.symm k).property
  exact ⟨i, hi⟩

open scoped Classical in
/-- A large disjoint packing in a copy would realize precisely the scalar lists
excluded by `NoLists`. Only the unordered graph copy, not its coloring, is used. -/
theorem free_host_of_packets {a b r B t : ℕ} {D : Diagram} {K : Type}
    {f : Inputs a b K → Fin a → K} (hn : NoLists a b r B f)
    (ha : 0 < a) (hab : a ≤ b) (ht : B + 2*B^b < t) (hs : D.Simple)
    (R : Finset D.V) (S : Fin t → Finset D.V) (L : Fin t → Finset D.E)
    (hR : R.card ≤ r) (hS : ∀ i, (S i).card = a) (hL : ∀ i, (L i).card = b)
    (hdS : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdL : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (hend : ∀ i, ∀ e ∈ L i, D.src e ∈ R ∪ S i ∧ D.dst e ∈ R ∪ S i) :
    D.graph.Free (host f) := by
  classical
  rintro ⟨g⟩
  obtain ⟨u, hu⟩ := label_copy hs g
  have hrep (i : Fin t) : (S i).Nonempty := card_pos.mp (ha.trans_eq (hS i).symm)
  choose v hv using hrep
  have vinj : Function.Injective v := by
    intro i j he
    by_contra h
    exact disjoint_left.mp (hdS h) (hv i) (he ▸ hv j)
  obtain ⟨J,y,hy⟩ := greedy_entries hab ht ((⟨v, vinj⟩ : Fin t ↪ D.V).trans g.toEmbedding)
  let data (Z : Finset D.V) := Z.biUnion (fun w ↦ entries (g w))
  have hcard (Z : Finset D.V) : (data Z).card ≤ Z.card * b :=
    card_biUnion_le_card_mul _ _ _ (fun w _ ↦ card_entries hab (g w))
  have hsub {Z : Finset D.V} {w : D.V} (hw : w ∈ Z) : entries (g w) ⊆ data Z :=
    fun _ hz ↦ mem_biUnion.mpr ⟨w, hw, hz⟩
  apply hn
  refine ⟨y, data R, fun k ↦ data (S (J k)), (hcard R).trans (Nat.mul_le_mul_right b hR),
    fun k ↦ (hcard _).trans_eq (congrArg (· * b) (hS _)), fun k ↦ hsub (hv _) (hy k), ?_⟩
  intro I
  obtain ⟨p,hp⟩ := enumerate_edges L hL hdL (I.trans J)
  let U : Set K := (data R : Set K) ∪ ⋃ i, (data (S (J (I i))) : Set K)
  have hU {i : Fin (r*b+1)} {w : D.V} (hw : w ∈ R ∪ S (J (I i))) :
      (entries (g w) : Set K) ⊆ U := by
    rcases mem_union.mp hw with h | h
    · exact fun _ hz ↦ Or.inl (hsub h hz)
    · exact fun _ hz ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, hsub h hz⟩)
  have hem (e : Fin (b*(r*b+1))) : (∀ j, u (p e) j ∈ U) ∧ ∀ i, f (u (p e)) i ∈ U := by
    obtain ⟨i, hi⟩ := hp e
    obtain ⟨hsrc, hdst⟩ := hend _ _ hi
    exact keyedEdge_entries f _ (hu _) (hU (i := i) hsrc) (hU (i := i) hdst)
  exact ⟨p.trans u, fun e ↦ (hem e).1, fun e ↦ (hem e).2⟩

end T571.Lower
