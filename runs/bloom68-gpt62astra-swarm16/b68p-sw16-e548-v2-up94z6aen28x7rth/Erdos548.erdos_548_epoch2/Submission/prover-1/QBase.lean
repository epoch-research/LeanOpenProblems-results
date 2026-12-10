import Submission.QueueDefs

/-! # Initial marked queues for an edge
An ordered host edge and an ordering of the vertices other than the edge's first
endpoint determine the images and the two fresh lists in an initial configuration:
cut the ordering at its second endpoint. -/

namespace Queue548

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Starting data for a marked edge: place the dart, then permute all vertices
other than the dart's tail, with the head serving as a marker. -/
noncomputable def Seed := Σ d : G.Dart, ↥(((Finset.univ.erase d.fst).toList.permutations).toFinset)

noncomputable instance [DecidableRel G.Adj] : Fintype (Seed G) := by
  unfold Seed
  infer_instance

namespace Seed

variable {G}

noncomputable def dart (s : Seed G) : G.Dart := s.1
noncomputable def markerList (s : Seed G) : List V := s.2.val

theorem perm_markerList (s : Seed G) : s.markerList.Perm ((Finset.univ.erase s.dart.fst).toList) :=
  List.mem_permutations.mp (List.mem_toFinset.mp s.2.property)

theorem mem_markerList (s : Seed G) (x : V) : x ∈ s.markerList ↔ x ≠ s.dart.fst := by
  rw [s.perm_markerList.mem_iff, Finset.mem_toList]
  simp

noncomputable def U (s : Seed G) : List V :=
  s.markerList.take (s.markerList.idxOf s.dart.snd)

noncomputable def Z (s : Seed G) : List V :=
  s.markerList.drop (s.markerList.idxOf s.dart.snd + 1)

theorem join (s : Seed G) : s.U ++ s.dart.snd :: s.Z = s.markerList := by
  let i := s.markerList.idxOf s.dart.snd
  have hi : i < s.markerList.length := List.idxOf_lt_length_iff.mpr <|
    (s.mem_markerList _).mpr s.dart.adj.ne.symm
  have hd := List.drop_eq_getElem_cons hi
  rw [List.getElem_idxOf hi] at hd
  change s.markerList.take i ++ s.dart.snd :: s.markerList.drop (i + 1) = _
  rw [←hd, List.take_append_drop]

theorem inventory (s : Seed G) :
    (s.dart.fst :: s.dart.snd :: (s.U ++ s.Z)).Perm Finset.univ.toList := by
  have p : (s.dart.snd :: (s.U ++ s.Z)).Perm s.markerList := by
    rw [← s.join]
    exact List.perm_middle.symm
  apply ((p.cons s.dart.fst).trans ?_)
  apply (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr
  · intro v
    simp only [List.mem_cons, mem_markerList, Finset.mem_toList, Finset.mem_univ, iff_true]
    tauto
  · apply List.nodup_cons.mpr
    exact ⟨fun h => ((s.mem_markerList _).mp h) rfl,
      s.perm_markerList.nodup_iff.mpr (Finset.nodup_toList _)⟩

theorem ext {s t : Seed G} (hd : s.dart = t.dart) (hu : s.U = t.U) (hz : s.Z = t.Z) : s = t := by
  have h : s.markerList = t.markerList := by rw [← s.join, ← t.join, hd, hu, hz]
  rcases s with ⟨d, L⟩
  rcases t with ⟨d', L'⟩
  change d = d' at hd
  subst d'
  exact congrArg (Sigma.mk d) (Subtype.ext h)

end Seed

theorem card_seed [DecidableRel G.Adj] :
    Nat.card (Seed G) = 2 * G.edgeSet.ncard * (Fintype.card V - 1).factorial := by
  rw [Nat.card_eq_fintype_card]
  unfold Seed
  rw [Fintype.card_sigma]
  have h (d : G.Dart) : Fintype.card ↥(((Finset.univ.erase d.fst).toList.permutations).toFinset) =
      (Fintype.card V - 1).factorial := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList _)),
      List.length_permutations, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G.dart_card_eq_twice_card_edges,
    ←Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset]
  rfl

section Initial

variable {A : Type*} [Fintype A] (T : SimpleGraph A)

/-- On two tree vertices, the marked-edge arrangements have at least the initial
count of `2 |E(G)| (|V| − 1)!` seeds. -/
theorem base_count [Finite (Arr T G)] (hA : Fintype.card A = 2) :
    2 * G.edgeSet.ncard * (Fintype.card V - 1).factorial ≤ Nat.card (Arr T G) := by
  classical
  obtain ⟨r, t, hrt, hall⟩ := Finset.card_eq_two.mp (by simpa using hA :
      (Finset.univ : Finset A).card = 2)
  have hr (p : A) : p = r ∨ p = t := by simpa [hall] using Finset.mem_univ p
  let f (s : Seed G) (p : A) : V := if p = r then s.dart.fst else s.dart.snd
  have hfr (s : Seed G) : f s r = s.dart.fst := by simp [f]
  have hft (s : Seed G) : f s t = s.dart.snd := by simp [f, hrt.symm]
  let emb (s : Seed G) : T.Copy G := ⟨⟨f s, by
      intro i j hij
      rcases hr i with e|e <;> rcases hr j with e'|e' <;> rw [e,e'] at hij ⊢
      · exact (hij.ne rfl).elim
      · simpa [hfr,hft] using s.dart.adj
      · simpa [hfr,hft] using s.dart.adj.symm
      · exact (hij.ne rfl).elim⟩, by
      intro i j hij
      change f s i = f s j at hij
      rcases hr i with e|e <;> rcases hr j with e'|e' <;> rw [e,e'] at hij ⊢
      · rw [hfr,hft] at hij; exact (s.dart.adj.ne hij).elim
      · rw [hft,hfr] at hij; exact (s.dart.adj.ne hij.symm).elim⟩
  let build (s : Seed G) : Arr T G := {
    f := emb s
    skip := fun _ _ => []
    U := s.U
    Z := s.Z
    notAdj := by simp
    inv := by
      have h := Multiset.coe_eq_coe.mpr s.inventory
      change ((∑ p, ({f s p} : Multiset V)) + (∑ p : A, ∑ _ : Fin (slots T p), (↑([] : List V) : Multiset V)) + ↑s.U + ↑s.Z) = _
      rw [hall, Finset.sum_pair hrt]
      simp only [hfr, hft]
      simpa [←Multiset.cons_coe, ←Multiset.singleton_add, add_assoc] using h
  }
  rw [←card_seed G]
  refine Nat.card_le_card_of_injective build fun s u hsu => ?_
  apply Seed.ext ?_ (congrArg Arr.U hsu) (congrArg Arr.Z hsu)
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · have h := congrArg (fun a : Arr T G => a.f r) hsu
    change f s r = f u r at h
    simpa only [hfr] using h
  · have h := congrArg (fun a : Arr T G => a.f t) hsu
    change f s t = f u t at h
    simpa only [hft] using h

end Initial

end Queue548
