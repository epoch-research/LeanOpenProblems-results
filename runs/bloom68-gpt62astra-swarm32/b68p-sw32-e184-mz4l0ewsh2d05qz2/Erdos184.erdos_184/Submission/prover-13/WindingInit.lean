import FormalConjecturesUtil

/-! Bounded-descent directed transition systems for even simple graphs. -/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

/-- In a bijection between two sets of pairs, we can mark an element of each pair
so that the bijection respects the mark. This is the degree-two case of Hall's theorem. -/
private lemma pair_transversal {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X × Bool ≃ Y × Bool) :
    ∃ (c : X → Bool) (l r : X ≃ Y),
      (∀ x, (p (x, c x)).1 = l x) ∧ (∀ x, (p (x, !(c x))).1 = r x) := by
  classical
  let N : X → Finset Y := fun x => univ.image fun b => (p (x,b)).1
  have hs (s : Finset X) : s.card ≤ (s.biUnion N).card := by
    have hin : (s ×ˢ univ).map p.toEmbedding ⊆ s.biUnion N ×ˢ (univ : Finset Bool) := by
      intro q hq
      obtain ⟨⟨x,b⟩, hxb, rfl⟩ := mem_map.mp hq
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x, (mem_product.mp hxb).1,
        mem_image.mpr ⟨b, mem_univ _, rfl⟩⟩, mem_univ _⟩
    have h := card_le_card hin
    simpa using h
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hs
  have heq : Fintype.card X = Fintype.card Y := by
    simpa using Fintype.card_congr p
  let l : X ≃ Y := Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, heq⟩
  have hsel (x : X) : ∃ b, (p (x,b)).1 = l x := by
    obtain ⟨b, _, h⟩ := mem_image.mp (hmem x)
    exact ⟨b,h⟩
  choose c hc using hsel
  let g := fun x => (p (x, !(c x))).1
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := l.surjective y
    let b := (p (x,c x)).2
    have hx' : p (x,c x) = (y,b) := Prod.ext ((hc x).trans hx) rfl
    obtain ⟨⟨z,t⟩, hz⟩ := p.surjective (y,!b)
    have hneq : t ≠ c z := by
      rintro rfl
      have he : z = x := l.injective <| (hc z).symm.trans <| (congrArg Prod.fst hz).trans hx.symm
      subst z
      simpa [hx'] using congrArg Prod.snd hz
    have ht : (!(c z)) = t := by cases t <;> cases hcz : c z <;> simp_all
    exact ⟨z, by simpa [g,ht] using congrArg Prod.fst hz⟩
  let r : X ≃ Y := Equiv.ofBijective g <| (Fintype.bijective_iff_surjective_and_card g).2 ⟨hsurj,heq⟩
  exact ⟨c,l,r,hc,fun _ => rfl⟩

private lemma sorted_pairs {A : Type*} [Fintype A] (k : ℕ) (num : Fintype.card A = k*2)
    (rank : A → ℕ) (hr : Function.Injective rank) :
    ∃ e : Fin k × Bool ≃ A, ∀ (i j : Fin k), i < j → ∀ b c : Bool,
      rank (e (i,b)) < rank (e (j,c)) := by
  classical
  let _ : LinearOrder A := LinearOrder.lift' rank hr
  let f := Fintype.orderIsoFinOfCardEq A num
  let g : Fin k × Bool ≃ Fin (k*2) := ((Equiv.refl (Fin k)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  refine ⟨g.trans f.toEquiv, fun i j hij b c => ?_⟩
  apply f.strictMono
  have hb := (finTwoEquiv.symm b).isLt
  have hc := (finTwoEquiv.symm c).isLt
  change (finTwoEquiv.symm b).val + 2*i.val < (finTwoEquiv.symm c).val + 2*j.val
  change i.val < j.val at hij
  omega

private lemma dart_pairs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ g : G.Dart ≃ G.edgeSet × Bool, ∀ d, ((g d).1 : Sym2 V) = d.edge := by
  classical
  let ed : G.Dart → G.edgeSet := fun d => ⟨d.edge,d.edge_mem⟩
  have hc (e : G.edgeSet) : Fintype.card {d // ed d = e} = 2 := by
    simpa only [Fintype.card_subtype, Subtype.ext_iff, ed] using G.dart_edge_fiber_card e e.property
  let b (e : G.edgeSet) := (Fintype.equivFinOfCardEq (hc e)).trans finTwoEquiv
  let g := (Equiv.sigmaFiberEquiv ed).symm.trans <| (Equiv.sigmaCongrRight b).trans
    (Equiv.sigmaEquivProd G.edgeSet Bool)
  exact ⟨g,fun _ => rfl⟩

private lemma rotate_bad_unique {n : ℕ} {i j : Fin n}
    (hi : ¬ i < finRotate _ i) (hj : ¬ j < finRotate _ j) : i = j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    simp only [lt_finRotate_iff_ne_last, not_not] at hi hj
    exact hi.trans hj.symm

/-- Direct the edges and permute them into closed trails. At most one turn at each vertex
can drop down in the given (arbitrary, vertex-specific) ranking of its neighbors. -/
lemma winding_init_local {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : ∀ v, Even (G.degree v)) (rank : V → V → ℕ)
    (hr : ∀ v : V, Function.Injective (rank v)) :
    ∃ (a b : G.edgeSet → V) (σ : Equiv.Perm G.edgeSet),
      (∀ e : G.edgeSet, s(a e, b e) = e.1) ∧
      (∀ e, b e = a (σ e)) ∧
      (∀ v : V, (univ.filter (fun e : G.edgeSet => b e = v ∧ rank v (b (σ e)) ≤ rank v (a e))).card ≤ 1) := by
  classical
  let k : V → ℕ := fun v => G.degree v / 2
  have hk (v : V) : Fintype.card (G.neighborSet v) = k v * 2 := by
    obtain ⟨_, h⟩ := hE v
    rw [G.card_neighborSet_eq_degree]
    dsimp [k]
    omega
  have hh (v : V) := sorted_pairs (k v) (hk v) (fun i : G.neighborSet v => rank v i.val)
    ((hr v).comp Subtype.val_injective)
  choose near hnear using hh
  let X := (v : V) × Fin (k v)
  let lift : ((v : V) × G.neighborSet v) ≃ G.Dart :=
    { toFun := fun ⟨v,w⟩ => G.dartOfNeighborSet v w
      invFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩ }
  let D : X × Bool ≃ G.Dart := (Equiv.sigmaProdDistrib (Fin ∘ k) Bool).trans
    <| (Equiv.sigmaCongrRight near).trans lift
  have Dfst (x : X) (j : Bool) : (D (x,j)).fst = x.1 := rfl
  have Dsnd (x : X) (j : Bool) : (D (x,j)).snd = (near x.1 (x.2,j)).val := rfl
  obtain ⟨g,hg⟩ := dart_pairs G
  obtain ⟨c,l,r,hcl,hcr⟩ := pair_transversal (D.trans g)
  let O (e : G.edgeSet) := D (l.symm e, c (l.symm e))
  let I (e : G.edgeSet) := D (r.symm e, !(c (r.symm e)))
  have hO (e : G.edgeSet) : (O e).edge = e.1 := by
    rw [← hg]; exact congrArg Subtype.val ((hcl _).trans (l.apply_symm_apply e))
  have hI (e : G.edgeSet) : (I e).edge = e.1 := by
    rw [← hg]; exact congrArg Subtype.val ((hcr _).trans (r.apply_symm_apply e))
  have rev (e : G.edgeSet) : I e = (O e).symm := by
    rcases (dart_edge_eq_iff (I e) (O e)).1 ((hI e).trans (hO e).symm) with h|h
    · have h' := D.injective h
      rcases Prod.mk.inj h' with ⟨hx, hy⟩
      simp only [hx, Bool.not_eq_self] at hy
    · exact h
  let rotate : X ≃ X := Equiv.sigmaCongrRight fun v => finRotate (k v)
  let σ := (r.symm.trans rotate).trans l
  let a (e : G.edgeSet) := (O e).fst
  let b (e : G.edgeSet) := (O e).snd
  have hb (e : G.edgeSet) : b e = (r.symm e).1 := by
    have h : (I e).fst = (r.symm e).1 := rfl
    rw [rev] at h
    exact h
  have ha (e : G.edgeSet) : a e = (near (r.symm e).1 ((r.symm e).2, !(c (r.symm e)))).val := by
    change (O e).fst = (I e).snd
    rw [rev]
    rfl
  have hcon (e : G.edgeSet) : b e = a (σ e) := by
    rw [hb]; simp only [a,O,Dfst,σ,Equiv.trans_apply,l.symm_apply_apply]; rfl
  refine ⟨a,b,σ,hO,hcon,?_⟩
  let S := univ.filter (fun e : G.edgeSet => rank (b e) (b (σ e)) ≤ rank (b e) (a e))
  have hBad (e : G.edgeSet) (he : e ∈ S) : ¬(r.symm e).2 < finRotate _ (r.symm e).2 := by
    intro hlt
    have ht := hnear (r.symm e).1 _ _ hlt (!(c (r.symm e))) (c (rotate (r.symm e)))
    have hle := (mem_filter.1 he).2
    rw [hb e,ha e] at hle
    have hnext : l.symm (σ e) = rotate (r.symm e) := l.symm_apply_apply _
    change rank (r.symm e).1 (D (l.symm (σ e), c (l.symm (σ e)))).snd ≤ _ at hle
    rw [hnext, Dsnd] at hle
    exact ht.not_ge hle
  have uniq {x y : X} (h : x.1 = y.1) (h₁ : ¬ x.2 < finRotate _ x.2)
      (h₂ : ¬ y.2 < finRotate _ y.2) : x = y := by
    rcases x with ⟨v,i⟩
    rcases y with ⟨w,j⟩
    cases h
    cases rotate_bad_unique h₁ h₂
    rfl
  intro v
  apply card_le_one.mpr
  intro e he e' he'
  obtain ⟨hev,hle⟩ := (mem_filter.mp he).2
  obtain ⟨hev',hle'⟩ := (mem_filter.mp he').2
  apply r.symm.injective
  apply uniq ((hb e).symm.trans (hev.trans (hev'.symm.trans (hb e'))))
  · apply hBad e
    exact mem_filter.mpr ⟨mem_univ _,hev ▸ hle⟩
  · apply hBad e'
    exact mem_filter.mpr ⟨mem_univ _,hev' ▸ hle'⟩

/-- Global descent count form of `winding_init_local`. -/
lemma winding_init {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : ∀ v, Even (G.degree v)) (rank : V → V → ℕ)
    (hr : ∀ v : V, Function.Injective (rank v)) :
    ∃ (a b : G.edgeSet → V) (σ : Equiv.Perm G.edgeSet),
      (∀ e : G.edgeSet, s(a e, b e) = e.1) ∧
      (∀ e, b e = a (σ e)) ∧
      (univ.filter (fun e : G.edgeSet => rank (b e) (b (σ e)) ≤ rank (b e) (a e))).card ≤
        Fintype.card V := by
  classical
  obtain ⟨a,b,σ,hed,hcon,hlocal⟩ := winding_init_local G hE rank hr
  refine ⟨a,b,σ,hed,hcon,?_⟩
  rw [← card_univ]
  apply card_le_card_of_injOn b (fun _ _ => mem_univ _)
  intro e he e' he' h
  apply card_le_one.mp (hlocal (b e))
  · exact mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2⟩
  · exact mem_filter.mpr ⟨mem_univ _,h.symm, h ▸ (mem_filter.mp he').2⟩

end Erdos184Aux
