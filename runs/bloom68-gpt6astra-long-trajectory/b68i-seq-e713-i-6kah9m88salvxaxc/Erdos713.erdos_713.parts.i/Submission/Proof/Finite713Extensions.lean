import Submission.Proof.Finite713Gadgets

/-! Ordinary blow-ups and generic finite parent-tree certificates. -/
namespace Finite713
universe u v
variable {α : Type u} {β : Type v}

/-- Ordinary independent-clone blow-up, with no fixed shore or type restrictions. -/
def blowup (G : SimpleGraph β) (n : ℕ) : SimpleGraph (β × Fin n) where
  Adj a b := G.Adj a.1 b.1
  symm.symm := by intro a b h; exact h.symm
  loopless.irrefl := by intro a h; exact G.irrefl h

/-- The projection of an ordinary source copy has the required whole-fiber bound. -/
def copyProjection {F : SimpleGraph α} {G : SimpleGraph β} {n : ℕ}
    (e : SimpleGraph.Copy F (blowup G n)) : F →g G where
  toFun x := (e x).1
  map_rel' h := e.toHom.map_adj h

theorem copyProjection_fiber_bound [Finite α] {F : SimpleGraph α} {G : SimpleGraph β} {n : ℕ}
    (e : SimpleGraph.Copy F (blowup G n)) :
    ∀ z, Nat.card {x // copyProjection e x = z} ≤ n := by
  apply fiber_card_le_of_clone_injective (copyProjection e) (fun x => (e x).2)
  intro a b h
  exact e.injective h

/-- Parent-before-child certificates give connectedness without searching walks. -/
theorem connected_of_decreasing_parent {n : ℕ} (T : SimpleGraph (Fin (n+1)))
    (parent : Fin (n+1) → Fin (n+1))
    (hlt : ∀ v, v ≠ 0 → (parent v).val < v.val)
    (hedge : ∀ v, v ≠ 0 → T.Adj v (parent v)) : T.Connected := by
  have hr : ∀ k : ℕ, ∀ v : Fin (n+1), v.val = k → T.Reachable v 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hz : v = 0
      · subst v
        exact SimpleGraph.Reachable.refl _
      · have hp := ih (parent v).val (by simpa only [← hv] using hlt v hz) (parent v) rfl
        exact (hedge v hz).reachable.trans hp
  exact ⟨fun a b => (hr a.val a rfl).trans (hr b.val b rfl).symm⟩

/-- An oriented edge either stays in the zero-rank core or is a parent edge. -/
def ParentEdge (rank : α → ℕ) (parent : α → α) (a b : α) : Prop :=
  (rank a = 0 ∧ rank b = 0) ∨
  (rank b < rank a ∧ parent a = b) ∨ (rank a < rank b ∧ parent b = a)

instance [DecidableEq α] (r : α → ℕ) (p : α → α) (a b : α) : Decidable (ParentEdge r p a b) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)))

theorem ParentEdge.symm {r : α → ℕ} {p : α → α} {a b : α}
    (h : ParentEdge r p a b) : ParentEdge r p b a := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem edgeGraph_unique_lower_neighbor {es : List (α × α)} (rank : α → ℕ) (parent : α → α)
    (hc : ∀ e ∈ es, ParentEdge rank parent e.1 e.2) :
    ∀ v, 0 < rank v → ∀ w, (edgeGraph es).Adj v w → rank w ≤ rank v → w = parent v := by
  intro v hv w he hw
  have hp : ParentEdge rank parent v w := by
    rcases he.2 with h | h
    · exact hc (v,w) h
    · exact (hc (w,v) h).symm
  rcases hp with ⟨hv0, _⟩ | ⟨_, hpar⟩ | ⟨hlt, _⟩
  · omega
  · exact hpar.symm
  · omega

/-- Attaching parent-ranked pendant trees cannot create a new ordinary C4. -/
theorem oppositeDiagonal_of_parent_core (G : SimpleGraph α) (rank : α → ℕ) (parent : α → α)
    (hcore : ∀ a b c d, rank a = 0 → rank b = 0 → rank c = 0 → rank d = 0 →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (hpar : ∀ v, 0 < rank v → ∀ w, G.Adj v w → rank w ≤ rank v → w = parent v) :
    OppositeDiagonal G := by
  have hm : ∀ a b c d, rank b ≤ rank a → rank c ≤ rank a → rank d ≤ rank a →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d := by
    intro a b c d hb hc hd hab hbc hcd hda
    by_cases ha : rank a = 0
    · apply hcore a b c d ha (by omega) (by omega) (by omega) hab hbc hcd hda
    · exact Or.inr ((hpar a (Nat.pos_of_ne_zero ha) b hab hb).trans
        (hpar a (Nat.pos_of_ne_zero ha) d hda.symm hd).symm)
  intro a b c d hab hbc hcd hda
  have hh : (rank b ≤ rank a ∧ rank c ≤ rank a ∧ rank d ≤ rank a) ∨
      (rank c ≤ rank b ∧ rank d ≤ rank b ∧ rank a ≤ rank b) ∨
      (rank d ≤ rank c ∧ rank a ≤ rank c ∧ rank b ≤ rank c) ∨
      (rank a ≤ rank d ∧ rank b ≤ rank d ∧ rank c ≤ rank d) := by omega
  rcases hh with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact hm a b c d h1 h2 h3 hab hbc hcd hda
  · rcases hm b c d a h1 h2 h3 hbc hcd hda hab with h | h
    · exact Or.inr h
    · exact Or.inl h.symm
  · rcases hm c d a b h1 h2 h3 hcd hda hab hbc with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rcases hm d a b c h1 h2 h3 hda hab hbc hcd with h | h
    · exact Or.inr h.symm
    · exact Or.inl h

/-- A finite common-neighbor table provides a compact C4-freeness certificate. -/
theorem oppositeDiagonal_of_common_neighbor (G : SimpleGraph α) (common : α → α → α)
    (h : ∀ a c, a ≠ c → ∀ b, G.Adj a b → G.Adj c b → b = common a c) :
    OppositeDiagonal G := by
  intro a b c d hab hbc hcd hda
  by_cases hac : a = c
  · exact Or.inl hac
  · exact Or.inr ((h a c hac b hab hbc.symm).trans (h a c hac d hda.symm hcd).symm)

/-- Exact finite fiber cardinality from a checked, duplicate-free list. -/
theorem fiber_card_eq_list_length [DecidableEq α] (f : α → β) (z : β)
    (xs : List α) (hnd : xs.Nodup) (hm : ∀ x, x ∈ xs ↔ f x = z) :
    Nat.card {x // f x = z} = xs.length := by
  have hs : {x | f x = z} = (↑xs.toFinset : Set α) := by
    ext x
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset] using (hm x).symm
  change Nat.card ({x | f x = z} : Set α) = xs.length
  rw [hs, Finset.coe_sort_coe, Nat.card_eq_finsetCard, List.toFinset_card_of_nodup hnd]

/-- Three explicitly distinct preimages imply a lower bound of three. -/
theorem fiber_card_ge_three [Finite α] (f : α → β) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he1 : f a = f b) (he2 : f a = f c) : 3 ≤ Nat.card {x // f x = f a} := by
  let k : Fin 3 → {x // f x = f a} := fun i =>
    ⟨![a,b,c] i, by fin_cases i <;> simp_all⟩
  have hk : Function.Injective k := by
    intro i j he
    have hv := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp_all [k]
  simpa using Nat.card_le_card_of_injective k hk

/-- Even one middle lock forbids a capacity-two map. -/
theorem lock_forbids_capacity2 [Finite α] {F : SimpleGraph α} {G : SimpleGraph β}
    (hG : OppositeDiagonal G) (f : F →g G)
    (h2 : ∀ z, Nat.card {x // f x = z} ≤ 2) (s : Fin 9 → α)
    (hs : LockCertificate F s) : False := by
  have hc : Capacity3 f := capacity3_of_fiber_card f (fun z => (h2 z).trans (by decide))
  obtain ⟨i,j,h1i,h1j,hij,hei,hej⟩ := lock_middle_saturated hG f hc s hs
  have h3 := fiber_card_ge_three f (s 1) (s i) (s j)
    (fun h => h1i (hs.1 h)) (fun h => h1j (hs.1 h)) (fun h => hij (hs.1 h)) hei hej
  have hb := h2 (f (s 1))
  omega

end Finite713
