import Submission.ESSbase

/-! # Density bound from the scan injection -/
namespace ESS
variable {V : Type*}

private noncomputable local instance orderWordFintype [DecidableEq V] (s : List V) :
    Fintype (OrderWord s) :=
  Fintype.ofFinset s.permutations.toFinset (fun l ↦ by
    change l ∈ s.permutations.toFinset ↔ l.Perm s
    simp [List.mem_permutations])

private lemma card_order_word [DecidableEq V] (s : List V) (hs : s.Nodup) :
    Fintype.card (OrderWord s) = s.length.factorial := by
  calc
    _ = s.permutations.toFinset.card := Fintype.card_ofFinset _ _
    _ = s.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations _ hs)
    _ = s.length.factorial := List.length_permutations _

private def dartOrderToPair [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (Σ d : G.Dart, OrderWord ((Finset.univ : Finset V).toList.erase d.fst)) →
      RootNeighbor G (Finset.univ : Finset V).toList := by
  rintro ⟨d,t,ht⟩
  refine ⟨(d.fst :: t, d.snd), (ht.cons d.fst).trans (List.perm_cons_erase (by simp)).symm,
    d.fst, t, rfl, ht.mem_iff.mpr ?_, d.adj⟩
  simp [List.mem_erase_of_ne d.adj.ne.symm]

private lemma dartOrderToPair_inj [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Function.Injective (dartOrderToPair G) := by
  rintro ⟨d,w⟩ ⟨d',w'⟩ h
  have he : (d.fst :: w.val, d.snd) = (d'.fst :: w'.val, d'.snd) :=
    congrArg Subtype.val h
  have he₁ := List.cons.inj (congrArg Prod.fst he)
  have he₂ := congrArg Prod.snd he
  have hd : d = d' := d.ext d' (Prod.ext he₁.1 he₂)
  subst d'
  congr 1
  exact Subtype.ext he₁.2

lemma density_from_injection [Fintype V] [DecidableEq V] (G : SimpleGraph V) (j : ℕ)
    (hh : Nonempty (RootNeighbor G Finset.univ.toList ↪ Fin j × OrderWord (Finset.univ : Finset V).toList)) :
    2 * G.edgeSet.ncard ≤ j * Fintype.card V := by
  classical
  obtain ⟨inj⟩ := hh
  let s := (Finset.univ : Finset V).toList
  have hs : s.Nodup := Finset.nodup_toList _
  have hx (x : V) : x ∈ s := by simp [s]
  have hcard := Fintype.card_le_of_injective (inj ∘ dartOrderToPair G)
    (inj.injective.comp (dartOrderToPair_inj G))
  change Fintype.card (Σ d : G.Dart, OrderWord (s.erase d.fst)) ≤
    Fintype.card (Fin j × OrderWord s) at hcard
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    card_order_word s hs] at hcard
  have he (d : G.Dart) : Fintype.card (OrderWord (s.erase d.fst)) =
      (Fintype.card V - 1).factorial := by
    rw [card_order_word _ (hs.erase _), List.length_erase_of_mem (hx _)]
    simp [s]
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
  have hlen : s.length = Fintype.card V := by simp [s]
  rw [hlen] at hcard
  cases hc : Fintype.card V with
  | zero =>
    have h0 : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero (by
      simpa [hc] using G.card_edgeFinset_le_card_choose_two)
    have hz : G.edgeSet.ncard = 0 := by
      simpa [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using h0
    simp [hz]
  | succ m =>
    rw [hc] at hcard
    simp only [Nat.add_one_sub_one, Nat.factorial_succ] at hcard
    rw [← Nat.mul_assoc] at hcard
    have h := Nat.le_of_mul_le_mul_right hcard (Nat.factorial_pos m)
    simpa [G.dart_card_eq_twice_card_edges, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using h

end ESS
