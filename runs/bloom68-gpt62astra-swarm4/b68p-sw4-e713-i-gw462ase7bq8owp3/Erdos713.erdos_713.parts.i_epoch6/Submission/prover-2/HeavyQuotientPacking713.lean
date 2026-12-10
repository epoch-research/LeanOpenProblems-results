import Submission.HeavyQuotientFlags713
import Submission.HeavyQuotientPages713

/-! Produce a single globally injective physical labeling. Clones in an
endpoint class avoid every bounded seed, and private partners in the two
private classes are matched individually to the corresponding clones. -/
namespace HeavyTag713.QuotientLift
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

/-- Pack both sides in disjoint cells. The budget is per cell, not per book
multiplied by the total number of books. -/
theorem pack [Nonempty V] (G : SimpleGraph V) (R : SimpleGraph Site) (P : Site → Finset V)
    (n t : ℕ) (hsize : ∀ a, n+250+250*t < (goodPool G R P t a).card)
    (sep : ∀ {a b : Site} {x : V}, x ∈ P a → x ∈ P b → a = b)
    (hsp : ∀ d : SideId, R.Adj (.inl d) (.inl d.swap))
    (hpool : ∀ d : SideId, R.Adj (.inl d) (.inr d)) : Nonempty (Packed G R n) := by
  classical
  let U := goodPool G R P t
  obtain ⟨seed,hseed,se⟩ := chooseSeeds G R P t seedHome (by
    intro a; have h := hsize (seedHome a); simp only [card_seed]; omega)
  let S := univ.image seed
  have hS : S.card ≤ 250 := card_image_le.trans (by simp)
  let ep (d : SideId) := seed (.inl d)
  have eU (d : SideId) : ep d ∈ U (.inl d) := hseed (.inl d)
  have eGood (d : SideId) (j : Site) (h : R.Adj (.inl d) j) :
      (missRow G (P j) (ep d)).card ≤ t := (goodPool_spec (eU d)).2 j h
  have cap (j : Site) : S.card + n + 2*t < (U j).card := by have := hsize j; dsimp only [U]; omega
  /- A clone stays in the endpoint class but joins the *opposite* endpoint. -/
  have mkClone (d : SideId) : ∃ c : Fin n ↪ V, ∀ i,
      c i ∈ U (.inl d) ∧ c i ∉ S ∧ G.Adj (ep d.swap) (c i) := by
    obtain ⟨c,hc⟩ := choosePool (d := t) S (U (.inl d))
      (fun _ : Fin n => missRow G (P (.inl d)) (ep d.swap))
      (fun _ => eGood _ _ (hsp d).symm) (by have := cap (.inl d); omega)
    exact ⟨c,fun i => ⟨(hc i).1,(hc i).2.1,adj_of_notMem_missRow (goodPool_spec (hc i).1).1 (hc i).2.2⟩⟩
  choose c hc using mkClone
  /- The private partner must join its own endpoint AND this particular clone. -/
  have mkPrivate (d : SideId) : ∃ p : Fin n ↪ V, ∀ i,
      p i ∈ U (.inr d) ∧ p i ∉ S ∧ G.Adj (ep d) (p i) ∧ G.Adj (c d i) (p i) := by
    let B (i : Fin n) := missRow G (P (.inr d)) (ep d) ∪ missRow G (P (.inr d)) (c d i)
    obtain ⟨p,hp⟩ := choosePool (d := 2*t) S (U (.inr d)) B (by
      intro i
      have le₂ := Nat.add_le_add (eGood d _ (hpool d)) ((goodPool_spec (hc d i).1).2 _ (hpool d))
      exact (card_union_le ..).trans (by simpa only [two_mul] using le₂)) (cap _)
    refine ⟨p,fun i => ⟨(hp i).1,(hp i).2.1,?_,?_⟩⟩
    · exact adj_of_notMem_missRow (goodPool_spec (hp i).1).1 (fun h => (hp i).2.2 (mem_union_left _ h))
    · exact adj_of_notMem_missRow (goodPool_spec (hp i).1).1 (fun h => (hp i).2.2 (mem_union_right _ h))
  choose p hp using mkPrivate
  let page : Site → Fin n ↪ V := Sum.elim c p
  have place (a : Site) (i : Fin n) : page a i ∈ P a := by
    cases a with
    | inl d => exact (goodPool_spec (hc d i).1).1
    | inr d => exact (goodPool_spec (hp d i).1).1
  have avoid (a : Site) (i : Fin n) : page a i ∉ S := by
    cases a with
    | inl d => exact (hc d i).2.1
    | inr d => exact (hp d i).2.1
  let f := Sum.elim seed (fun z : Site × Fin n => page z.1 z.2)
  have hi : Function.Injective f := seed.injective.sumElim (by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    change page a i = page b j at h
    obtain rfl : a = b := sep (h ▸ place a i) (place b j)
    exact Prod.ext rfl ((page a).injective h)) (by
    rintro a ⟨b,j⟩ h
    exact avoid b j (h ▸ mem_image_of_mem seed (mem_univ a)))
  exact ⟨⟨⟨f,hi⟩,se,fun d i => (hc d i).2.2,fun d i => (hp d i).2.2.1,fun d i => (hp d i).2.2.2⟩⟩

end HeavyTag713.QuotientLift
