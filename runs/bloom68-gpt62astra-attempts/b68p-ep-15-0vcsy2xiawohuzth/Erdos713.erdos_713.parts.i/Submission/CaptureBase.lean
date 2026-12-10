import Submission.Counterbase

/-! # Finite packing tools for the private-book capture tests -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I J V W : Type*}

/-- Pack independent rows in an ordinary (not role-partitioned) label space. -/
theorem pack [Fintype I] [Fintype J] [Nonempty V] (F : Finset V) (B : ℕ)
    (budget : F.card + Fintype.card I * Fintype.card J ≤ B)
    (P : I → (J → V) → Prop)
    (step : ∀ i (T : Finset V), T.card ≤ B → ∃ f, Injective f ∧ (∀ j, f j ∉ T) ∧ P i f) :
    ∃ f : I → J → V, Injective (uncurry f) ∧ (∀ i j, f i j ∉ F) ∧ ∀ i, P i (f i) := by
  classical
  have partialPack (s : Finset I) : ∃ f : I → J → V,
      Set.InjOn (uncurry f) (↑(s ×ˢ (univ : Finset J)) : Set (I × J)) ∧
      ∀ i ∈ s, (∀ j, f i j ∉ F) ∧ P i (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => Classical.arbitrary V, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,hp⟩ := ih
      let used := (s ×ˢ (univ : Finset J)).image (uncurry f)
      have hu {k} (hk : k ∈ s) (j : J) : f k j ∈ used := mem_image_of_mem _ (a := (k,j)) (by simp [hk])
      have bd : (F ∪ used).card ≤ B := calc
        _ ≤ F.card + (s ×ˢ (univ : Finset J)).card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
        _ ≤ _ := by rw [card_product, card_univ]; exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ s.card_le_univ) _).trans budget
      obtain ⟨g,hg,hnew,hP⟩ := step i _ bd
      have sep (j : J) {k} (hk : k ∈ s) (l : J) : g j ≠ f k l := fun e => hnew j (mem_union_right _ (e ▸ hu hk l))
      let u := update f i g
      refine ⟨u, ?_, ?_⟩
      · rintro ⟨k,j⟩ hk ⟨l,t⟩ hl e
        simp only [coe_product, Set.mem_prod, mem_coe, mem_insert, mem_univ, and_true] at hk hl
        change u k j = u l t at e
        rcases hk with rfl | hk <;> rcases hl with rfl | hl
        · simpa [u] using hg (by simpa [u] using e)
        · have ne : l ≠ k := fun h => hi (h ▸ hl)
          exact (sep j hl t (by simpa [u,ne] using e)).elim
        · have ne : k ≠ l := fun h => hi (h ▸ hk)
          exact (sep t hk j (by simpa [u,ne] using e.symm)).elim
        · have nk : k ≠ i := fun h => hi (h ▸ hk)
          have nl : l ≠ i := fun h => hi (h ▸ hl)
          exact hf (by simp [hk]) (by simp [hl]) (by simpa [u,nk,nl] using e)
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · simp only [u, update_self]; exact ⟨fun j h => hnew j (mem_union_left _ h), hP⟩
        · simpa [u, show k ≠ i from fun e => hi (e ▸ hk)] using hp k hk
  obtain ⟨f,hf,hp⟩ := partialPack univ
  exact ⟨f, fun _ _ => hf (by simp) (by simp), fun i => (hp i (mem_univ _)).1, fun i => (hp i (mem_univ _)).2⟩

lemma freshLabels [Fintype I] [Nonempty V] (F : Finset V) (S : I → Finset V)
    (h : ∀ i, F.card + Fintype.card I < (S i).card) :
    ∃ f : I → V, Injective f ∧ ∀ i, f i ∈ S i ∧ f i ∉ F := by
  obtain ⟨g,hg,hF,hS⟩ := pack (J := Unit) F _ (le_refl _) (fun i g => g () ∈ S i) (by
    intro i T hT
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_lt (by simpa using h i))
    exact ⟨fun _ => x, fun _ _ _ => Subsingleton.elim .., fun _ => hn, hx⟩)
  exact ⟨fun i => g i (), fun i k e => congrArg Prod.fst (hg (a₁ := (i,())) (a₂ := (k,())) e), fun i => ⟨hS i,hF i ()⟩⟩

/-- Count a union of lists without any disjointness assumption. -/
lemma coverCount (s : Finset V) (t : Finset I) (L : I → Finset V) (M : ℕ)
    (cover : ∀ x ∈ s, ∃ i ∈ t, x ∈ L i) (bound : ∀ i ∈ t, (L i).card ≤ M) : s.card ≤ t.card*M := by
  calc _ ≤ (t.biUnion L).card := card_le_card fun x hx => mem_biUnion.mpr (cover x hx)
       _ ≤ _ := card_biUnion_le.trans ((sum_le_sum bound).trans_eq (by simp))

abbrev N [Fintype V] (G : SimpleGraph V) (v : V) := G.neighborFinset v
abbrev common [Fintype V] (G : SimpleGraph V) (x y : V) := N G x ∩ N G y
@[simp] lemma memN [Fintype V] {G : SimpleGraph V} {x y : V} : y ∈ N G x ↔ G.Adj x y := G.mem_neighborFinset ..
@[simp] lemma memCommon [Fintype V] {G : SimpleGraph V} {x y t : V} :
    t ∈ common G x y ↔ G.Adj x t ∧ G.Adj y t := by simp [common]
lemma common_card [Fintype V] (G : SimpleGraph V) (x y : V) : (common G x y).card = cg G x y := rfl

/-- A transversal formulation of a usable pin edge. The endpoints may themselves be forbidden. -/
def Flexible (G : SimpleGraph V) (x y : V) : Prop := ∀ T : Finset V, T.card ≤ 1000 →
  ∃ a ∉ T, ∃ b ∉ T, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y
lemma Flexible.symm {G : SimpleGraph V} {x y : V} (h : Flexible G x y) : Flexible G y x := by
  intro T ht; obtain ⟨a,ha,b,hb,h1,h2,h3⟩ := h T ht
  exact ⟨b,hb,a,ha,h3.symm,h2.symm,h1.symm⟩

/-- Rich edges as disjoint simple square detours in the ambient graph. -/
def Rich (G : SimpleGraph V) (x y : V) : Prop := ∃ S : Finset (V × V),
  4 * Fintype.card HV < S.card ∧ (∀ e ∈ S, G.Adj x e.1 ∧ G.Adj e.1 e.2 ∧ G.Adj e.2 y ∧
    e.1 ≠ y ∧ e.2 ≠ x) ∧ ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint ({e.1,e.2} : Finset V) {f.1,f.2}

lemma four_size : 4 * Fintype.card HV = 2940 := by
  rw [Fintype.card_prod, ← Fintype.card_congr Tag.proxyTypeEquiv]; simp [GroupId,Pt,Ln]

lemma Rich.flexible {G : SimpleGraph V} {x y : V} (h : Rich G x y) : Flexible G x y := by
  obtain ⟨S,hs,edges,sep⟩ := h
  rw [four_size] at hs
  intro T hT
  by_contra! bad
  have hit (e) (he : e ∈ S) : e.1 ∈ T ∨ e.2 ∈ T := by
    by_contra! hh
    obtain ⟨h1,h2,h3,_⟩ := edges e he
    exact bad e.1 hh.1 e.2 hh.2 h1 h2 h3
  let f (e : V × V) := if e.1 ∈ T then e.1 else e.2
  have inside (e : V × V) : f e ∈ ({e.1,e.2} : Finset V) := by dsimp [f]; split <;> simp
  have le : S.card ≤ T.card := card_le_card_of_injOn f (fun e he => by
    dsimp [f]; split <;> grind) (fun e he d hd eq => by
      by_contra ne; exact disjoint_left.mp (sep e he d hd ne) (inside e) (eq ▸ inside d))
  omega

/-- Enough for pins: every *used witness* has many choices for the spine, whose pages
live in `G`. This also permits a one-round low-degree deletion when proving capture. -/
structure PinReady (Γ G : SimpleGraph V) : Prop where
  sub : Γ ≤ G
  spine : ∀ v, (∃ u, Γ.Adj v u) → ∀ T : Finset V, T.card ≤ 1000 →
    ∃ z ∉ T, G.Adj v z ∧ Flexible G v z

lemma pinReady_of_rich [Fintype V] {Γ G : SimpleGraph V} (sub : Γ ≤ G)
    (rich : ∀ ⦃x y⦄, Γ.Adj x y → Rich G x y)
    (deg : ∀ x, (∃ y, Γ.Adj x y) → 4 * Fintype.card HV < (N Γ x).card) : PinReady Γ G := by
  refine ⟨sub, fun x hx T hT => ?_⟩
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := N Γ x) (by have := deg x hx; rw [four_size] at this; omega)
  exact ⟨z,hn,sub (memN.mp hz),(rich (memN.mp hz)).flexible⟩

end
end E713.Capture
