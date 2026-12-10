import Submission.E713.CleanWedges

/-! # Edge-disjoint packings of oriented nine-arm fans

The edge support is the actual center and three edges per arm. In particular,
at any vertex the packed copies using that vertex inject into its neighbors.
-/
namespace E713.Pack.Clean
open SimpleGraph Finset Fan
open scoped Classical

/-- Choose a maximal disjoint family of nonempty footprints. Every candidate
(including each selected one) then meets a selected footprint. -/
theorem maximal_disjoint {ι α : Type*} (L : Finset ι) (f : ι → Finset α)
    (hne : ∀ i ∈ L, (f i).Nonempty) :
    ∃ S ⊆ L, (S : Set ι).PairwiseDisjoint f ∧
      ∀ i ∈ L, ∃ j ∈ S, ¬ Disjoint (f i) (f j) := by
  let packs := L.powerset.filter fun s : Finset ι => (s : Set ι).PairwiseDisjoint f
  have hem : ∅ ∈ packs := by simp [packs]
  obtain ⟨S,hS,top⟩ := exists_max_image packs card ⟨_,hem⟩
  obtain ⟨hsub,hd⟩ := mem_filter.mp hS
  refine ⟨S,mem_powerset.mp hsub,hd,?_⟩
  intro i hi; by_contra! h
  have hn : i ∉ S := by
    intro hS'; obtain ⟨a,ha⟩ := hne i hi
    exact disjoint_left.mp (h i hS') ha ha
  have hnew : insert i S ∈ packs := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hsub)),?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]; exact ⟨hd,fun j hj _ => h j hj⟩
  have hh := top _ hnew
  rw [card_insert_of_notMem hn] at hh; omega

/-- An oriented copy: `a` is the end at which this copy is marked. -/
structure Blocker {V : Type*} (G : SimpleGraph V) where
  a : V
  c : V
  fan : FanAt G 9 a c

variable {V : Type*} {G : SimpleGraph V}

noncomputable instance [Fintype V] : Fintype (Blocker G) :=
  Fintype.ofInjective (fun f : Blocker G => (f.a,f.c,(f.fan.inner : Fin 9 × Bool → V))) (by
    rintro ⟨a,c,⟨e,j,hj,t⟩⟩ ⟨a',c',⟨e',j',hj',t'⟩⟩ he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    obtain rfl := DFunLike.coe_injective he
    rfl)

namespace Blocker
variable (f : Blocker G)

noncomputable def armEdges (i : Fin 9) : Finset (Sym2 V) :=
  {s(f.a, f.fan.inner (i,false)), s(f.fan.inner (i,false), f.fan.inner (i,true)),
    s(f.fan.inner (i,true), f.c)}

noncomputable def edges : Finset (Sym2 V) := insert s(f.a,f.c) (univ.biUnion f.armEdges)

theorem center_mem : s(f.a,f.c) ∈ f.edges := mem_insert_self ..

theorem edges_card : f.edges.card ≤ 28 := by
  have h : (univ.biUnion f.armEdges).card ≤ ∑ _ : Fin 9, 3 :=
    card_biUnion_le.trans (sum_le_sum fun i _ => (card_le_three : (f.armEdges i).card ≤ 3))
  exact (card_insert_le ..).trans (by simpa using Nat.succ_le_succ h)

theorem edges_sub [Fintype V] : f.edges ⊆ G.edgeFinset := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact mem_edgeFinset.mpr f.fan.adj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  rcases mem_insert.mp hi with rfl|hi
  · exact mem_edgeFinset.mpr (f.fan.path i).1
  rcases mem_insert.mp hi with rfl|hi
  · exact mem_edgeFinset.mpr (f.fan.path i).2.1
  obtain rfl := mem_singleton.mp hi
  exact mem_edgeFinset.mpr (f.fan.path i).2.2

theorem incident [Fintype V] {z : V} (hz : z ∈ vertices G f.fan) :
    ∃ y ∈ N G z, s(z,y) ∈ f.edges := by
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨_,(G.mem_neighborFinset ..).mpr f.fan.adj,f.center_mem⟩
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨_,(G.mem_neighborFinset ..).mpr f.fan.adj.symm,Sym2.eq_swap ▸ f.center_mem⟩
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp hz
  have middle : s(f.fan.inner (i,false),f.fan.inner (i,true)) ∈ f.edges :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_insert_self ..)⟩)
  cases b
  · exact ⟨_,(G.mem_neighborFinset ..).mpr (f.fan.path i).2.1,middle⟩
  · exact ⟨_,(G.mem_neighborFinset ..).mpr (f.fan.path i).2.1.symm,Sym2.eq_swap ▸ middle⟩

/-- Lift a selected copy without changing its vertices or edges. -/
def lift {H : SimpleGraph V} (h : G ≤ H) : Blocker H :=
  ⟨f.a,f.c,⟨h f.fan.adj,f.fan.inner,f.fan.fresh,fun i =>
    ⟨h (f.fan.path i).1,h (f.fan.path i).2.1,h (f.fan.path i).2.2⟩⟩⟩

end Blocker

private def reverseFan {s : ℕ} {x a : V} (F : FanAt G s x a) : FanAt G s a x where
  adj := F.adj.symm
  inner := ((Function.Embedding.refl (Fin s)).prodMap ⟨Bool.not, Bool.not_injective⟩).trans F.inner
  fresh p := (F.fresh (p.1,!p.2)).symm
  path i := ⟨(F.path i).2.2.symm,(F.path i).2.1.symm,(F.path i).1.symm⟩

variable [Fintype V]

/-- Edge-disjointness pays for every copy containing `z`, not just those
having `z` on the center edge. -/
theorem packed_load {P : Finset (Blocker G)}
    (sep : (P : Set (Blocker G)).PairwiseDisjoint Blocker.edges) (z : V) :
    (P.filter fun f => z ∈ vertices G f.fan).card ≤ G.degree z := by
  let S := P.filter fun f => z ∈ vertices G f.fan
  have ex (i : S) : ∃ y : N G z, s(z,(y : V)) ∈ i.val.edges := by
    obtain ⟨y,hy,he⟩ := i.val.incident (mem_filter.mp i.property).2
    exact ⟨⟨y,hy⟩,he⟩
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card_of_injective (f := fun i : S => (ex i).choose)
  intro i j he
  by_contra hn
  have ne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
  apply disjoint_left.mp (sep (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 ne) (ex i).choose_spec
  change (ex i).choose = (ex j).choose at he
  rw [he]; exact (ex j).choose_spec

/-- Take a maximal edge-disjoint family at the marks and delete its edge
union. The original marked set is used for the fan-freeness conclusion. -/
theorem packing (G : SimpleGraph V) (A : Finset V) :
    ∃ P : Finset (Blocker G), (P : Set (Blocker G)).PairwiseDisjoint Blocker.edges ∧
      (∀ f ∈ P, f.a ∈ A) ∧ ∃ B : SimpleGraph V, B ≤ G ∧ FreeOn B A 9 ∧
        G.edgeFinset.card - B.edgeFinset.card ≤ 28 * P.card := by
  let L := univ.filter fun f : Blocker G => f.a ∈ A
  obtain ⟨P,sub,hd,hmax⟩ := maximal_disjoint L Blocker.edges (fun f _ => ⟨_,f.center_mem⟩)
  let used := P.biUnion Blocker.edges
  let B := G.deleteEdges used
  have hBG : B ≤ G := G.deleteEdges_le _
  refine ⟨P,hd,fun f hf => (mem_filter.mp (sub hf)).2,B,hBG,?_,?_⟩
  · have noFan {a c : V} (ha : a ∈ A) (F : FanAt B 9 a c) : False := by
      let f : Blocker B := ⟨a,c,F⟩
      let g := f.lift hBG
      obtain ⟨d,hd,hit⟩ := hmax g (mem_filter.mpr ⟨mem_univ _,ha⟩)
      apply hit; refine disjoint_left.mpr ?_
      intro e heg hed
      have he := f.edges_sub (show e ∈ f.edges from heg)
      simp only [B, edgeFinset_deleteEdges] at he
      exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨d,hd,hed⟩)
    intro x a h
    exact ⟨fun F => h.elim (fun hx => noFan hx F) (fun ha => noFan ha (reverseFan F))⟩
  · simp only [B, edgeFinset_deleteEdges]
    have h := card_le_card_sdiff_add_card (s := G.edgeFinset) (t := used)
    have hu : used.card ≤ 28 * P.card := card_biUnion_le.trans (by
      simpa [mul_comm] using sum_le_sum (s := P) (fun f _ => f.edges_card))
    omega

end E713.Pack.Clean
