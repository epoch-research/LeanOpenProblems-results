import FormalConjecturesUtil
open SimpleGraph Equiv Equiv.Perm
open scoped Classical
namespace Erdos184
variable {V E : Type*} {G : SimpleGraph V} {σ : Perm E} {tail : E → V}
def orbitPiece (I : Set E) (hI : Set.MapsTo σ I I)
    (hA : ∀ i, G.Adj (tail i) (tail (σ i))) : G.Subgraph where
  verts := tail '' I
  Adj x y := ∃ i ∈ I, s(tail i, tail (σ i)) = s(x, y)
  adj_sub := by
    rintro x y ⟨i, hi, he⟩
    simpa only [← G.mem_edgeSet, ← he] using hA i
  edge_vert := by
    rintro x y ⟨i, hi, he⟩
    rcases Sym2.eq_iff.mp he with h | h
    · exact ⟨i, hi, h.1⟩
    · exact ⟨σ i, hI hi, h.2⟩
  symm := ⟨fun _ _ ⟨i, hi, he⟩ ↦ ⟨i, hi, he.trans Sym2.eq_swap⟩⟩
@[simp] lemma orbitPiece_edgeSet (I : Set E) (hI : Set.MapsTo σ I I)
    (hA : ∀ i, G.Adj (tail i) (tail (σ i))) :
    (orbitPiece I hI hA).edgeSet = (fun i => s(tail i, tail (σ i))) '' I := by
  ext e; induction e using Sym2.ind; rfl
lemma orbitPiece_connected [Finite E] {I : Set E} (hI : σ.IsCycleOn I) (hn : I.Nonempty)
    (hA : ∀ i, G.Adj (tail i) (tail (σ i))) : (orbitPiece I hI.1.mapsTo hA).coe.Connected := by
  let K := orbitPiece I hI.1.mapsTo hA
  let u (i : E) (hi : i ∈ I) : K.verts := ⟨tail i, ⟨i, hi, rfl⟩⟩
  have inst : Nonempty K.verts := ⟨u hn.some hn.some_mem⟩
  change K.coe.Connected
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨i, hi, hix⟩ := x.2
  obtain ⟨j, hj, hjy⟩ := y.2
  have hx : x = u i hi := Subtype.ext hix.symm
  have hy : y = u j hj := Subtype.ext hjy.symm
  rw [hx, hy]
  have step (w : E) (hw : w ∈ I) : K.coe.Adj (u w hw) (u (σ w) (hI.1.mapsTo hw)) :=
    ⟨w, hw, rfl⟩
  have hm (n : ℕ) : (σ ^ n) i ∈ I := by
    induction n with
    | zero => simpa using hi
    | succ n ih => simpa [pow_succ', mul_apply] using hI.1.mapsTo ih
  have reach (n : ℕ) : K.coe.Reachable (u i hi) (u ((σ ^ n) i) (hm n)) := by
    induction n with
    | zero => exact Reachable.rfl
    | succ n ih =>
      simpa only [pow_succ', mul_apply] using ih.trans (step ((σ ^ n) i) (hm n)).reachable
  obtain ⟨n, hnj⟩ := (hI.2 hi hj).exists_nat_pow_eq
  exact (show u j hj = u ((σ ^ n) i) (hm n) from Subtype.ext (congrArg tail hnj.symm)) ▸ reach n
lemma orbitPiece_two_regular [Fintype V] {I : Set E} (hI : σ.IsCycleOn I)
    (hA : ∀ i, G.Adj (tail i) (tail (σ i))) (hinj : I.InjOn tail)
    (hnb : ∀ i, tail i ≠ tail (σ (σ i))) :
    (orbitPiece I hI.1.mapsTo hA).coe.IsRegularOfDegree 2 := by
  classical
  let K := orbitPiece I hI.1.mapsTo hA
  intro x
  change K.coe.degree x = 2
  obtain ⟨i, hi, hx⟩ := x.2
  have hp : σ.symm i ∈ I := hI.apply_mem_iff.mp (by simpa using hi)
  have hne : tail (σ i) ≠ tail (σ.symm i) := by simpa using (hnb (σ.symm i)).symm
  have hnbr : K.neighborSet (tail i) = {tail (σ i), tail (σ.symm i)} := by
    ext z
    change (∃ j ∈ I, s(tail j, tail (σ j)) = s(tail i, z)) ↔ _
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, he⟩
      rcases Sym2.eq_iff.mp he with h | h
      · rw [hinj hj hi h.1] at h
        exact .inl h.2.symm
      · have hji := hinj (hI.1.mapsTo hj) hi h.2
        rw [← hji, σ.symm_apply_apply]
        exact .inr h.1.symm
    · rintro (rfl | rfl)
      · exact ⟨i, hi, rfl⟩
      · exact ⟨σ.symm i, hp, by rw [σ.apply_symm_apply]; exact Sym2.eq_swap⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard, ← hx, hnbr,
    Set.ncard_pair hne]
theorem orbit_nonbacktracking (edge : E ≃ G.edgeSet)
    (hE : ∀ i, (edge i).1 = s(tail i, tail (σ i))) (i : E) : tail i ≠ tail (σ (σ i)) := by
  intro h
  have hfix : i = σ i := edge.injective <| Subtype.ext <| by
    rw [hE, hE, ← h]; exact Sym2.eq_swap
  have hadj : G.Adj (tail i) (tail (σ i)) := G.mem_edgeSet.mp ((hE i) ▸ (edge i).prop)
  exact hadj.ne (congrArg tail hfix)
theorem decomposition_of_simple_orbits [Fintype V] [Fintype E] [DecidableEq E]
    (edge : E ≃ G.edgeSet) (hE : ∀ i, (edge i).1 = s(tail i, tail (σ i)))
    (hsimple : ∀ i j, σ.SameCycle i j → tail i = tail j → i = j) :
    ∃ D : Finset G.Subgraph,
      (∀ S ∈ D, S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∧ IsDecomposition G D ∧
        D.card ≤ σ.cycleFactorsFinset.card := by
  classical
  have hA (i : E) : G.Adj (tail i) (tail (σ i)) :=
    G.mem_edgeSet.mp ((hE i) ▸ (edge i).prop)
  have hnb := orbit_nonbacktracking edge hE
  let I (c : σ.cycleFactorsFinset) : Set E := c.val.support
  let hI (c : σ.cycleFactorsFinset) : σ.IsCycleOn (I c) := isCycleOn_support_of_mem_cycleFactorsFinset c.prop
  let S (c : σ.cycleFactorsFinset) : G.Subgraph := orbitPiece (I c) (hI c).1.mapsTo hA
  let D := Finset.univ.image S
  have heq (c : σ.cycleFactorsFinset) : (S c).edgeSet = (fun i ↦ (edge i).1) '' I c := by
    dsimp only [S]; rw [orbitPiece_edgeSet]; simp only [hE]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
    have hn : (I c).Nonempty := (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    refine ⟨orbitPiece_connected (hI c) hn hA, orbitPiece_two_regular (hI c) hA ?_ hnb⟩
    intro i hi j hj hij
    exact hsimple i j ((hI c).2 hi hj) hij
  · intro X hX Y hY hne
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hY
    change Disjoint (S c).edgeSet (S d).edgeSet
    rw [heq, heq, Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
    have hij : j = i := edge.injective (Subtype.ext he)
    subst j
    exact hne <| congrArg S <| Subtype.ext <|
      (cycle_is_cycleOf (a := i) hi c.prop).trans (cycle_is_cycleOf hj d.prop).symm
  · ext e; constructor
    · rintro he
      obtain ⟨K, -, hk⟩ := Set.mem_iUnion₂.mp he
      exact K.edgeSet_subset hk
    · intro he
      obtain ⟨i, hi⟩ := edge.surjective ⟨e, he⟩
      have him : i ∈ σ.support := mem_support.mpr fun h ↦ (hA i).ne (congrArg tail h.symm)
      let c : σ.cycleFactorsFinset := ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr him⟩
      refine Set.mem_iUnion₂.mpr ⟨S c, Finset.mem_image_of_mem S (Finset.mem_univ c), ?_⟩
      rw [heq]
      exact ⟨i, mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl, him⟩, congrArg Subtype.val hi⟩
  · exact Finset.card_image_le.trans_eq (by simp)
end Erdos184
