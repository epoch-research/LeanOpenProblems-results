import Submission.RoundReliable

/-! # Purification of the layout into disjoint four-classes

Broadcast a rejection to its entire chunk. The surviving proposals now
agree at *every* point of overlap. Broadcasting once more, across reversed
flags, suffices to certify full blocks, rather than merely double stars.
-/
namespace E713.Round
open Finset SimpleGraph Capture Normalize Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (L : Layout G)

def spread (S : Finset (V × V)) : Finset (V × V) :=
  S.biUnion fun a => ({a.1} : Finset V) ×ˢ L.chunk a.1 a.2

lemma mem_spread {S : Finset (V × V)} {u v : V} :
    (u,v) ∈ spread L S ↔ ∃ w, (u,w) ∈ S ∧ v ∈ L.chunk u w := by
  simp only [spread,mem_biUnion,Prod.exists,mem_product,mem_singleton]
  grind

lemma spread_sub (S : Finset (V × V)) : spread L S ⊆ arcs G := by
  rintro ⟨u,v⟩ h; obtain ⟨w,_,hv⟩ := (mem_spread L).mp h
  exact mem_arcs.mpr (memN.mp (L.sub u w hv))

lemma spread_card {S : Finset (V × V)} (sub : S ⊆ arcs G) : (spread L S).card ≤ S.card*8 := by
  apply card_biUnion_le_card_mul; intro a ha
  rw [card_product,card_singleton,one_mul]
  have := L.bound _ _ (mem_arcs.mp (sub ha)); omega

def taint := spread L (rejected L)

def unsafeFlags := taint L ∪ spread L ((taint L).image Prod.swap)

lemma unsafe_card : (unsafeFlags L).card ≤ 72 * (rejected L).card := by
  have a := spread_card L (filter_subset _ _ : rejected L ⊆ arcs G)
  have sub : (taint L).image Prod.swap ⊆ arcs G := by
    intro p hp; obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_arcs.mpr (mem_arcs.mp (spread_sub L _ hd)).symm
  have b := spread_card L sub
  have c : ((taint L).image Prod.swap).card ≤ (taint L).card := card_image_le
  change (taint L).card ≤ (rejected L).card*8 at a
  exact (card_union_le ..).trans (by omega)

/-- A chunk escapes the first purge only if *all* its members have a
reliable flag with this same chunk. -/
lemma all_reliable {u v w : V} (uv : G.Adj u v) (ok : (u,v) ∉ taint L) (hw : w ∈ L.chunk u v) :
    Reliable L u w := by
  by_contra bad
  have h : (u,w) ∈ rejected L := mem_filter.mpr ⟨mem_arcs.mpr (memN.mp (L.sub _ _ hw)),bad⟩
  exact ok ((mem_spread L).mpr ⟨w,h,(L.same u v w hw).symm ▸ L.self u v uv⟩)

def blocks : Finset (Finset V) := ((arcs G) \ taint L).image fun a => L.chunk a.1 a.2

lemma in_blocks {u v : V} (uv : G.Adj u v) (ok : (u,v) ∉ taint L) : L.chunk u v ∈ blocks L :=
  mem_image_of_mem (fun a : V × V => L.chunk a.1 a.2) (a := (u,v)) (mem_sdiff.mpr ⟨mem_arcs.mpr uv,ok⟩)

lemma blocks_four {C : Finset V} (h : C ∈ blocks L) : C.card = 4 := by
  obtain ⟨⟨u,v⟩,ha,rfl⟩ := mem_image.mp h
  obtain ⟨e,ok⟩ := mem_sdiff.mp ha
  have uv := mem_arcs.mp e
  exact (all_reliable L uv ok (L.self u v uv)).2.1

lemma block_witness {C : Finset V} (h : C ∈ blocks L) {v : V} (hv : v ∈ C) :
    ∃ u, Reliable L u v ∧ L.chunk u v = C := by
  obtain ⟨⟨u,w⟩,ha,rfl⟩ := mem_image.mp h
  obtain ⟨e,ok⟩ := mem_sdiff.mp ha
  exact ⟨u,all_reliable L (mem_arcs.mp e) ok hv,L.same _ _ _ hv⟩

lemma blocks_agree {A B : Finset V} (ha : A ∈ blocks L) (hb : B ∈ blocks L) {v : V}
    (av : v ∈ A) (bv : v ∈ B) : A = B := by
  obtain ⟨u,hu,rfl⟩ := block_witness L ha av
  obtain ⟨t,ht,rfl⟩ := block_witness L hb bv
  exact unique_chunk hu ht

/-- Every uncharged arc lies in a *full* block. In particular a within-class
arc cannot pass the test, since the host has no loops. -/
theorem full_block {u v : V} (uv : G.Adj u v) (ok : (u,v) ∉ unsafeFlags L) :
    ∃ A ∈ blocks L, ∃ C ∈ blocks L, u ∈ A ∧ v ∈ C ∧ ∀ x ∈ A, ∀ y ∈ C, G.Adj x y := by
  have c : L.chunk u v ∈ blocks L := in_blocks L uv (fun h => ok (mem_union_left _ h))
  have back {w : V} (hw : w ∈ L.chunk u v) : L.chunk w u ∈ blocks L := by
    apply in_blocks L (memN.mp (L.sub u v hw)).symm
    intro bad
    have hwu : (u,w) ∈ (taint L).image Prod.swap := mem_image_of_mem Prod.swap (a := (w,u)) bad
    exact ok (mem_union_right _ ((mem_spread L).mpr ⟨w,hwu,(L.same u v w hw).symm ▸ L.self u v uv⟩))
  have a := back (L.self u v uv)
  refine ⟨_,a,_,c,L.self v u uv.symm,L.self u v uv,?_⟩
  intro x hx y hy
  have yu := (memN.mp (L.sub u v hy)).symm
  have eq := blocks_agree L a (back hy) (L.self v u uv.symm) (L.self y u yu)
  exact (memN.mp (L.sub y u (eq ▸ hx))).symm

/-- Index the disjoint classes and their four seats. The map of the blow-up
is only required to preserve edges, not nonedges. -/
theorem packing : ∃ (m : ℕ) (B : SimpleGraph (Fin m)) (f : (Fin m × Fin 4) ↪ V),
    (∀ ⦃a b⦄, (blow B).Adj a b → G.Adj (f a) (f b)) ∧
    arcs G ⊆ unsafeFlags L ∪ (arcs (blow B)).image (Prod.map f f) := by
  let m := (blocks L).card
  let e : Fin m ≃ ↥(blocks L) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let C (i : Fin m) := (e i).val
  have memC (i) : C i ∈ blocks L := (e i).property
  let seat (i : Fin m) : Fin 4 ≃ ↥(C i) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (blocks_four L (memC i)))).symm
  let f : (Fin m × Fin 4) ↪ V := {
    toFun := fun a => (seat a.1 a.2).val
    inj' := by
      rintro ⟨i,k⟩ ⟨j,l⟩ eq
      change (seat i k).val = (seat j l).val at eq
      have same := blocks_agree L (memC i) (memC j) (seat i k).property (eq ▸ (seat j l).property)
      have ij : i = j := e.injective (Subtype.ext same)
      subst j; exact Prod.ext rfl ((seat i).injective (Subtype.ext eq)) }
  have seated (i) (x : V) (hx : x ∈ C i) : ∃ k : Fin 4, f (i,k) = x := by
    obtain ⟨k,hk⟩ := (seat i).surjective ⟨x,hx⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  let B : SimpleGraph (Fin m) := {
    Adj i j := ∀ x ∈ C i, ∀ y ∈ C j, G.Adj x y
    symm := ⟨fun _ _ h x hx y hy => (h y hy x hx).symm⟩
    loopless := ⟨fun i h => (h _ (seat i 0).property _ (seat i 0).property).ne rfl⟩ }
  refine ⟨m,B,f,fun {a b} h => h _ (seat a.1 a.2).property _ (seat b.1 b.2).property,?_⟩
  rintro ⟨u,v⟩ ha
  by_cases bad : (u,v) ∈ unsafeFlags L
  · exact mem_union_left _ bad
  obtain ⟨A,hA,C',hC,hu,hv,full⟩ := full_block L (mem_arcs.mp ha) bad
  obtain ⟨i,hi⟩ := e.surjective ⟨A,hA⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨C',hC⟩
  have ei : C i = A := congrArg Subtype.val hi
  have ej : C j = C' := congrArg Subtype.val hj
  obtain ⟨k,hk⟩ := seated i u (ei.symm ▸ hu)
  obtain ⟨l,hl⟩ := seated j v (ej.symm ▸ hv)
  have adj : (blow B).Adj (i,k) (j,l) := fun x hx y hy => full x (ei ▸ hx) y (ej ▸ hy)
  exact mem_union_right _ (mem_image.mpr ⟨((i,k),(j,l)),mem_arcs.mpr adj,Prod.ext hk hl⟩)

end
end E713.Round
