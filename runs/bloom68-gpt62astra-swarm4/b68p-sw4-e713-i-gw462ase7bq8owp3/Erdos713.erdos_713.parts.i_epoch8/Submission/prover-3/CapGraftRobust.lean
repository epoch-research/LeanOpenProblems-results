import Submission.CapGraftGreedy

/-! Greedy grafting in the robust tail. No screening or separation of halos is needed:
only distinct root and star labels, the star incidences, and robust ties. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Graft entire pieces greedily after one fixed part. The forbidden set and the
number of slots about to be filled sum to at most the total number of slots. -/
theorem choose_robust_pieces {A I V : Type*} {S D : I → Type*} [Fintype A] [Fintype I]
    [∀ i, Fintype (S i)] (base : A ↪ V) (lab : ∀ i, D i → (S i ↪ V))
    (step : ∀ i (F : Finset V), F.card + Fintype.card (S i) ≤ Fintype.card (A ⊕ Sigma S) →
      ∃ d : D i, ∀ j, lab i d j ∉ F) :
    ∃ f : ∀ i, D i, Function.Injective (Sum.elim base (fun p : Sigma S => lab p.1 (f p.1) p.2)) := by
  classical
  have budget (U : Finset I) (i : I) (hi : i ∉ U) :
      (Fintype.card A + ∑ k ∈ U, Fintype.card (S k)) + Fintype.card (S i) ≤ Fintype.card (A ⊕ Sigma S) := by
    have h := sum_le_univ_sum_of_nonneg (s:=insert i U) (fun k => Nat.zero_le (Fintype.card (S k)))
    rw [sum_insert hi] at h
    rw [Fintype.card_sum,Fintype.card_sigma]; omega
  have h₀ (i) : (∅ : Finset V).card + Fintype.card (S i) ≤ Fintype.card (A ⊕ Sigma S) := by
    have h := budget ∅ i (notMem_empty _); simp only [sum_empty,card_empty,add_zero,zero_add] at h ⊢; omega
  choose init _ using fun i => step i ∅ (h₀ i)
  have aux (U : Finset I) : ∃ f : ∀ i, D i,
      (∀ i ∈ U, ∀ u a, base a ≠ lab i (f i) u) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ u v, lab i (f i) u ≠ lab j (f j) v) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨init,by simp,by simp⟩
    | @insert i U hi ih =>
      obtain ⟨g,hbase,hcross⟩ := ih
      let slots (k : I) := univ.image (lab k (g k))
      let F := univ.image base ∪ U.biUnion slots
      have hU : (U.biUnion slots).card ≤ ∑ k ∈ U, Fintype.card (S k) :=
        card_biUnion_le.trans (sum_le_sum (fun k _ => card_image_le.trans_eq card_univ))
      have hF : F.card ≤ Fintype.card A + ∑ k ∈ U, Fintype.card (S k) :=
        (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans_eq card_univ) hU)
      obtain ⟨d,hd⟩ := step i F ((Nat.add_le_add_right hF _).trans (budget U i hi))
      have freshB (u) (a) : base a ≠ lab i d u := fun eq => hd u (mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,eq⟩))
      have fresh (j) (hj : j ∈ U) (v) (u) : lab j (g j) v ≠ lab i d u := fun eq =>
        hd u (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨v,mem_univ _,eq⟩⟩))
      refine ⟨Function.update g i d,?_,?_⟩
      · intro j hj u a; by_cases he : j = i
        · subst j; simpa using freshB u a
        · simpa [Function.update_of_ne he] using hbase j ((mem_insert.mp hj).resolve_left he) u a
      · intro j hj k hk hjk u v; by_cases hj' : j = i <;> by_cases hk' : k = i
        · exact (hjk (hj'.trans hk'.symm)).elim
        · subst j; simpa [Function.update_of_ne hk'] using (Ne.symm (fresh k ((mem_insert.mp hk).resolve_left hk') v u))
        · subst k; simpa [Function.update_of_ne hj'] using fresh j ((mem_insert.mp hj).resolve_left hj') u v
        · simpa [Function.update_of_ne hj',Function.update_of_ne hk'] using
            hcross j ((mem_insert.mp hj).resolve_left hj') k ((mem_insert.mp hk).resolve_left hk') hjk u v
  obtain ⟨f,hb,hc⟩ := aux univ
  let frame : Sigma S ↪ V := ⟨fun p => lab p.1 (f p.1) p.2, by
    rintro ⟨i,u⟩ ⟨j,v⟩ (eq : lab i (f i) u = lab j (f j) v)
    by_cases he : i = j
    · subst j; exact congrArg (Sigma.mk i) ((lab i (f i)).injective eq)
    · exact (hc i (mem_univ _) j (mem_univ _) he u v eq).elim⟩
  exact ⟨f,(joinLabels base frame (fun a p => hb _ (mem_univ _) _ a)).injective⟩

abbrev CrossSlots (k : Pair ⊕ Tie) := Slot (.cross k)

private def robustLayout : Place ≃ ((Pos ⊕ Fin 6) ⊕ Sigma CrossSlots) where
  toFun
    | ⟨.points,p⟩ => .inl (.inl p)
    | ⟨.stars,j⟩ => .inl (.inr j)
    | ⟨.cross k,u⟩ => .inr ⟨k,u⟩
  invFun
    | .inl (.inl p) => ⟨.points,p⟩
    | .inl (.inr j) => ⟨.stars,j⟩
    | .inr ⟨k,u⟩ => ⟨.cross k,u⟩
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro ((p|j)|⟨k,u⟩) <;> rfl

variable {n : ℕ} {G : Graph n}

/-- A canonical even-to-odd tie can avoid any list of at most the template order. -/
def RobustPair (G : Graph n) (x y : Fin n) : Prop :=
  ∀ F : Finset (Fin n), F.card ≤ graftSize → ∃ w : Local G x y, ∀ i, w.label i ∉ F

/-- Greedy robust-tail assembler. In particular neither `badAdj` nor any disjointness
of the root-pair pools is needed for this result. -/
theorem nonempty_copy_of_robust (pos : Pos ↪ Fin n) (star : Fin 6 ↪ Fin n)
    (hsep : ∀ j p, star j ≠ pos p)
    (hs : ∀ (j : Fin 6) (p : Fin 7), p ∈ block ⟨j.val,by omega⟩ → G.Adj (pos (starPos j p)) (star j))
    (hb : ∀ z : Pair, graftSize ≤ (pool G (pos (fstPos z)) (pos (sndPos z))).card)
    (hr : ∀ e, RobustPair G (pos (tieKey e).1.val) (pos (tieKey e).2.val)) : Nonempty (H.Copy G) := by
  classical
  let base := joinLabels pos star (fun p j => (hsep j p).symm)
  let D : Pair ⊕ Tie → Type
    | .inl z => Fin (mult z) ↪ crossPool (G:=G) pos (.inl z)
    | .inr e => Local G (pos (tieKey e).1.val) (pos (tieKey e).2.val)
  let lab : ∀ k, D k → (CrossSlots k ↪ Fin n)
    | .inl _, b => b.trans (Function.Embedding.subtype _)
    | .inr _, w => w.label
  have hcard := (Fintype.card_congr robustLayout).symm.trans card_place
  have step (k) (F : Finset (Fin n)) (hF : F.card + Fintype.card (CrossSlots k) ≤ Fintype.card ((Pos ⊕ Fin 6) ⊕ Sigma CrossSlots)) :
      ∃ d : D k, ∀ i, lab k d i ∉ F := by
    rw [hcard] at hF
    rcases k with z|e
    · let P := crossPool (G:=G) pos (.inl z)
      have h : F.card + mult z ≤ P.card := by
        change F.card + Fintype.card (Fin (mult z)) ≤ graftSize at hF
        rw [Fintype.card_fin] at hF; exact hF.trans (hb z)
      let b := takeMembers (P \ F) (mult z) (by have hh := card_le_card_sdiff_add_card (s:=P) (t:=F); omega)
      let d : D (.inl z) := ⟨fun j => ⟨(b j).val,(mem_sdiff.mp (b j).property).1⟩,
        fun _ _ eq => b.injective (Subtype.ext (congrArg (fun x : P => x.val) eq))⟩
      exact ⟨d, fun i => (mem_sdiff.mp (b i).property).2⟩
    · exact hr e F (Nat.le_trans (Nat.le_add_right ..) hF)
  obtain ⟨f,hf⟩ := choose_robust_pieces base lab step
  let bch : Bunches G pos := fun z => f (.inl z)
  let w : TieLocals G pos := fun e => f (.inr e)
  let fn := Sum.elim base (fun p : Sigma CrossSlots => lab p.1 (f p.1) p.2)
  have he (p : Place) : graftMap pos star bch w p = fn (robustLayout p) := by
    obtain ⟨b,j⟩ := p; rcases b with _|_|(z|e) <;> rfl
  exact ⟨copyOfGraft pos star hs bch w (fun i j eq => robustLayout.injective
    (hf ((he i).symm.trans (eq.trans (he j)))))⟩

def copyOfRobust (pos : Pos ↪ Fin n) (star : Fin 6 ↪ Fin n) (hsep : ∀ j p, star j ≠ pos p)
    (hs : ∀ (j : Fin 6) (p : Fin 7), p ∈ block ⟨j.val,by omega⟩ → G.Adj (pos (starPos j p)) (star j))
    (hb : ∀ z : Pair, graftSize ≤ (pool G (pos (fstPos z)) (pos (sndPos z))).card)
    (hr : ∀ e, RobustPair G (pos (tieKey e).1.val) (pos (tieKey e).2.val)) : H.Copy G :=
  Classical.choice (nonempty_copy_of_robust pos star hsep hs hb hr)

end
end Cap713.Sample
