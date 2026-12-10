import FormalConjecturesUtil

/-!
# Parity trimming for a bipartite edge set

If the complement of a largest even-fiber subset has more edges than there are vertices, two
of its subsets have the same vector of fiber parities. Their nonempty symmetric difference
can be added to the even-fiber subset, contradicting maximality.
-/

namespace Erdos184.Bip

open scoped symmDiff

variable {A : Type*} {B : Type*}

/-- Every left fiber and every right fiber of the edge set has even cardinality. -/
def fiberEven [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) : Prop :=
  (∀ a : A, Even (E.filter (fun e => e.1 = a)).card) ∧
  (∀ b : B, Even (E.filter (fun e => e.2 = b)).card)

/-- Equal parities on a fiber imply even parity on that fiber of the symmetric difference. -/
private theorem even_filter_symmDiff {α : Type*} [DecidableEq α] (X Y : Finset α)
    (p : α → Prop) [DecidablePred p] (h : (X.filter p).card % 2 = (Y.filter p).card % 2) :
    Even ((X ∆ Y).filter p).card := by
  have hf : (X ∆ Y).filter p = X.filter p ∆ Y.filter p := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hf, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.even_iff]
  have hx := Finset.card_sdiff_add_card_inter (X.filter p) (Y.filter p)
  have hy := Finset.card_sdiff_add_card_inter (Y.filter p) (X.filter p)
  rw [Finset.inter_comm (Y.filter p) (X.filter p)] at hy
  omega

/-- More edges than vertices force a nonempty subset with even fibers. -/
private theorem exists_nonempty_fiberEven [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : Finset (A × B)) (h : Fintype.card A + Fintype.card B < R.card) :
    ∃ T ⊆ R, T.Nonempty ∧ fiberEven T := by
  classical
  let bit (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt n (by decide)⟩
  let parity (X : Finset (A × B)) : A ⊕ B → Fin 2 :=
    Sum.elim (fun a => bit (X.filter (fun e => e.1 = a)).card)
      (fun b => bit (X.filter (fun e => e.2 = b)).card)
  have hc : (Finset.univ : Finset (A ⊕ B → Fin 2)).card < R.powerset.card := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum,
      Finset.card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) h
  obtain ⟨X, hX, Y, hY, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := parity) (fun _ _ => Finset.mem_univ _)
  refine ⟨X ∆ Y, Finset.symmDiff_subset_union.trans (Finset.union_subset
    (Finset.mem_powerset.mp hX) (Finset.mem_powerset.mp hY)), Finset.symmDiff_nonempty.mpr hne,
    ?_, ?_⟩
  · intro a
    exact even_filter_symmDiff X Y _ (congrArg Fin.val (congrFun heq (.inl a)))
  · intro b
    exact even_filter_symmDiff X Y _ (congrArg Fin.val (congrFun heq (.inr b)))

private theorem fiberEven_union [DecidableEq A] [DecidableEq B] {S T : Finset (A × B)}
    (hd : Disjoint S T) (hS : fiberEven S) (hT : fiberEven T) : fiberEven (S ∪ T) := by
  have hadd (p : A × B → Prop) [DecidablePred p] :
      ((S ∪ T).filter p).card = (S.filter p).card + (T.filter p).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  simp only [fiberEven, hadd]
  exact ⟨fun a => (hS.1 a).add (hT.1 a), fun b => (hS.2 b).add (hT.2 b)⟩

/-- Deleting at most `Fintype.card A + Fintype.card B` edges leaves all fibers even. -/
theorem parity_trim [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) :
    ∃ S ⊆ E, fiberEven S ∧ (E \ S).card ≤ Fintype.card A + Fintype.card B := by
  classical
  let candidates := E.powerset.filter fiberEven
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, fiberEven]⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  obtain ⟨hSE, hSeven⟩ : S ⊆ E ∧ fiberEven S := by
    simpa only [candidates, Finset.mem_filter, Finset.mem_powerset] using hS
  refine ⟨S, hSE, hSeven, ?_⟩
  by_contra! hbig
  obtain ⟨T, hT, hTne, hTeven⟩ := exists_nonempty_fiberEven (E \ S) hbig
  have hd : Disjoint S T := Finset.disjoint_sdiff.mono_right hT
  have hU : S ∪ T ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.union_subset hSE (hT.trans Finset.sdiff_subset)),
      fiberEven_union hd hSeven hTeven⟩
  have hle := hmax _ hU
  rw [Finset.card_union_of_disjoint hd] at hle
  have hpos := hTne.card_pos
  omega

end Erdos184.Bip
