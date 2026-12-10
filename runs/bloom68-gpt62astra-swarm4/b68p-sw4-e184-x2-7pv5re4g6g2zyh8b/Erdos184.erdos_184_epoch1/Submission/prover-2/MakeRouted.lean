import Submission.PeelDefs

/-! # Routing the visits of a family of copy chains

Group the slots by their cluster. The first entry and last exit of a chain are charged
against the interior paths' endpoint load; every other terminal is charged against an
incident copy edge in the cluster's reservoirs.
-/

namespace Erdos184Aux

open Finset SimpleGraph

namespace RoutedConstruction

private abbrev hits {ι V : Type*} [Fintype ι] [DecidableEq V] (f : ι → V) (v : V) : Finset ι :=
  univ.filter (fun i ↦ f i = v)

/-- Bound a set of distinct slots by two families whose images cover those slots. -/
private theorem card_le_two_images {α β γ σ : Type*} {u : Finset α} {b : Finset β} {c : Finset γ}
    (key : α → σ) (hk : Function.Injective key) (f : β → σ) (g : γ → σ)
    (cover : ∀ x ∈ u, (∃ i ∈ b, f i = key x) ∨ ∃ j ∈ c, g j = key x) :
    u.card ≤ b.card + c.card := by
  classical
  calc
    u.card ≤ (b.image f ∪ c.image g).card :=
      card_le_card_of_injOn key (fun x hx ↦ mem_union.mpr
        ((cover x hx).imp mem_image.mpr mem_image.mpr)) hk.injOn
    _ ≤ (b.image f).card + (c.image g).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {bad : Finset (Sym2 V)}

section Slots

variable {A : Finset V} {P : InteriorPaths G A bad} {t : ℕ} {C : Fin t → Finset V}
    {F : Fin t → Fin t → Finset (Sym2 V)} (B : CopyChains P C F)

private abbrev Slot := Σ i, Fin (B.n i + 1)
private abbrev Fiber (c : Fin t) := {s : Slot B // B.cluster s.1 s.2 = c}

/-- A given chain visits the cluster at most once. -/
private theorem fiber_card_le (c : Fin t) : Fintype.card (Fiber B c) ≤ P.k := by
  have hinj : Function.Injective (fun s : Fiber B c ↦ s.val.1) := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ he
    change i = i' at he
    subst i'
    exact Subtype.ext (congrArg (Sigma.mk i) (B.cluster_inj i (h.trans h'.symm)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

end Slots

variable [DecidableRel G.Adj] {S U : Finset V} {q : ℕ} (D : Ready G S U q)
    {P : InteriorPaths G D.A bad} (B : CopyChains P D.C D.F)

private theorem fiber_budget (hSU : S ⊆ U) (hq : 32 ≤ q) (hm : U.card ≤ q ^ 101) (c : Fin D.t) :
    Fintype.card (Fiber B c) ≤ q ^ 102 := calc
  _ ≤ P.k := fiber_card_le B c
  _ ≤ 2 * D.A.card := P.card_le
  _ ≤ 2 * U.card := Nat.mul_le_mul_left _ (card_le_card (D.subset_S.trans hSU))
  _ ≤ q * q ^ 101 := Nat.mul_le_mul (by omega) hm
  _ = _ := (pow_succ' q 101).symm

/-- Count arrivals and departures separately. On either side a nonboundary terminal at
`v` identifies a jump whose edge contains `v`; jump edges are globally injective. -/
private theorem fiber_load (hq : 32 ≤ q) (c : Fin D.t) (v : V) :
    (hits (fun s : Fiber B c ↦ B.entry s.val.1 s.val.2) v).card +
      (hits (fun s : Fiber B c ↦ B.exitV s.val.1 s.val.2) v).card ≤ q ^ 45 := by
  classical
  let Jump := Σ i, Fin (B.n i)
  let edge (r : Jump) := s(B.exitV r.1 r.2.castSucc, B.entry r.1 r.2.succ)
  let row (d : Fin D.t) := (D.F c d).filter (v ∈ ·)
  let E := univ.biUnion row
  let J := univ.filter (fun r : Jump ↦ edge r ∈ E)
  have hJ : J.card ≤ q ^ 44 := calc
    J.card ≤ E.card := card_le_card_of_injOn edge (fun _ hr ↦ (mem_filter.mp hr).2) B.copy_inj.injOn
    _ ≤ D.t * q ^ 40 := by
      simpa only [card_univ, Fintype.card_fin] using
        card_biUnion_le_card_mul univ row (q ^ 40) (fun d _ ↦ D.caps.degree_le c d v)
    _ ≤ q ^ 4 * q ^ 40 := Nat.mul_le_mul_right _ D.t_le
    _ = q ^ 44 := (pow_add q 4 40).symm
  have charge {i : Fin P.k} {j : Fin (B.n i)}
      (hc : B.cluster i j.castSucc = c ∨ B.cluster i j.succ = c)
      (hv : v ∈ edge ⟨i, j⟩) : (⟨i, j⟩ : Jump) ∈ J := by
    refine mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ?_⟩
    have hm := (mem_inter.mp (B.copy_mem i j)).1
    rcases hc with h | h
    · exact ⟨_, mem_univ _, mem_filter.mpr ⟨h ▸ hm, hv⟩⟩
    · rw [D.caps.symm] at hm
      exact ⟨_, mem_univ _, mem_filter.mpr ⟨h ▸ hm, hv⟩⟩
  have ent : (hits (fun s : Fiber B c ↦ B.entry s.val.1 s.val.2) v).card ≤
      (hits P.src v).card + J.card := by
    refine card_le_two_images (σ := Slot B) Subtype.val Subtype.val_injective
      (fun i ↦ ⟨i, 0⟩) (fun r ↦ ⟨r.1, r.2.succ⟩) ?_
    rintro ⟨⟨i, j⟩, hc⟩ h
    have he : B.entry i j = v := (mem_filter.mp h).2
    clear h
    cases j using Fin.cases with
    | zero => exact Or.inl ⟨i, mem_filter.mpr ⟨mem_univ _, (B.first i).symm.trans he⟩, rfl⟩
    | succ j => exact Or.inr ⟨⟨i, j⟩, charge (Or.inr hc)
        (by rw [← he]; exact Sym2.mem_mk_right ..), rfl⟩
  have ex : (hits (fun s : Fiber B c ↦ B.exitV s.val.1 s.val.2) v).card ≤
      (hits P.dst v).card + J.card := by
    refine card_le_two_images (σ := Slot B) Subtype.val Subtype.val_injective
      (fun i ↦ ⟨i, Fin.last (B.n i)⟩) (fun r ↦ ⟨r.1, r.2.castSucc⟩) ?_
    rintro ⟨⟨i, j⟩, hc⟩ h
    have he : B.exitV i j = v := (mem_filter.mp h).2
    clear h
    cases j using Fin.lastCases with
    | last => exact Or.inl ⟨i, mem_filter.mpr ⟨mem_univ _, (B.last i).symm.trans he⟩, rfl⟩
    | cast j => exact Or.inr ⟨⟨i, j⟩, charge (Or.inl hc)
        (by rw [← he]; exact Sym2.mem_mk_left ..), rfl⟩
  have hp : (hits P.src v).card + (hits P.dst v).card ≤ 5 := P.load v
  have hq44 : q ≤ q ^ 44 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 1 ≤ 44)
  calc
    _ ≤ 3 * q ^ 44 := by omega
    _ ≤ q * q ^ 44 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' q 44).symm

private def Good {x y : V} (A C : Finset V) (p : G.Walk x y) : Prop :=
  p.IsPath ∧ (∀ v ∈ p.support, v ∈ C) ∧
    (∀ v ∈ p.support, v = x ∨ v = y ∨ v ∉ A) ∧ s(x, y) ∉ p.edgeSet

private def Linking {ι : Type*} (G : SimpleGraph V) (A C : Finset V) (x y : ι → V) : Prop :=
  ∃ w : ∀ i, G.Walk (x i) (y i), (∀ i, Good A C (w i)) ∧
    Pairwise fun i j ↦ Disjoint (w i).edgeSet (w j).edgeSet

omit [Fintype V] [DecidableRel G.Adj] in
/-- Reindex a finite family of requests by `Fin` for the router, then pull the walks
and their pairwise disjointness back along the same equivalence. -/
private theorem route_finite {ι : Type*} [Fintype ι] {A C : Finset V} (router : Links G q A C)
    (x y : ι → V) (hk : Fintype.card ι ≤ q ^ 102) (hm : ∀ i, x i ∈ C ∧ y i ∈ C)
    (hl : ∀ v, (hits x v).card + (hits y v).card ≤ q ^ 45) : Linking G A C x y := by
  classical
  let e := Fintype.equivFin ι
  have count (f : ι → V) (v : V) : (hits (f ∘ e.symm) v).card = (hits f v).card :=
    card_equiv e.symm (fun _ ↦ by simp [hits])
  obtain ⟨w, hw, hd⟩ := router _ hk (x ∘ e.symm) (y ∘ e.symm) (fun i ↦ hm (e.symm i)) (fun v ↦ by
    change (hits (x ∘ e.symm) v).card + (hits (y ∘ e.symm) v).card ≤ _
    rw [count, count]; exact hl v)
  have pull : Linking G A C ((x ∘ e.symm) ∘ e) ((y ∘ e.symm) ∘ e) :=
    ⟨fun i ↦ w (e i), fun i ↦ hw (e i), fun _ _ hij ↦ hd (e.injective.ne hij)⟩
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using pull

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Walks supported in disjoint parts cannot share an edge: its first endpoint
would have to lie in both parts. -/
private theorem disjoint_of_parts {x y x' y' : V} {p : G.Walk x y} {p' : G.Walk x' y'}
    {C C' : Finset V} (hd : Disjoint C C') (h : ∀ v ∈ p.support, v ∈ C)
    (h' : ∀ v ∈ p'.support, v ∈ C') : Disjoint p.edgeSet p'.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he he'
  induction e using Sym2.ind with
  | h a b =>
    exact Finset.disjoint_left.mp hd (h a (p.fst_mem_support_of_mem_edges he))
      (h' a (p'.fst_mem_support_of_mem_edges he'))

end RoutedConstruction

open RoutedConstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S U : Finset V} {q : ℕ} {bad : Finset (Sym2 V)}

/-- Route every slot of the given copy chains. Only the upper size bound on `U` is
needed at this stage; the lower bound is part of the peeling scale. -/
theorem exists_routed (D : Ready G S U q) (hSU : S ⊆ U) (hq : 32 ≤ q)
    (_hm₀ : q ^ 100 ≤ U.card) (hm₁ : U.card ≤ q ^ 101)
    (P : InteriorPaths G D.A bad) (B : CopyChains P D.C D.F) : Nonempty (Routed B) := by
  classical
  let cls (s : Slot B) := B.cluster s.1 s.2
  let x (s : Slot B) := B.entry s.1 s.2
  let y (s : Slot B) := B.exitV s.1 s.2
  have family (c : Fin D.t) : Linking G D.A (D.C c)
      (fun s : Fiber B c ↦ x s.val) (fun s ↦ y s.val) := by
    apply route_finite (D.router c) _ _ (fiber_budget D B hSU hq hm₁ c) _ (fiber_load D B hq c)
    intro s
    simpa only [s.property] using B.inPart s.val.1 s.val.2
  let w (c : Fin D.t) := (family c).choose
  let p (s : Slot B) : G.Walk (x s) (y s) := w (cls s) ⟨s, rfl⟩
  have hp (s : Slot B) : Good D.A (D.C (cls s)) (p s) := (family _).choose_spec.1 ⟨s, rfl⟩
  have local_eq (s : Slot B) {c : Fin D.t} (hc : cls s = c) : p s = w c ⟨s, hc⟩ := by
    subst c; rfl
  refine ⟨{
    link := fun i j ↦ p ⟨i, j⟩
    simple := fun i j ↦ (hp ⟨i, j⟩).1
    supp := fun i j ↦ (hp ⟨i, j⟩).2.1
    outside := fun i j ↦ (hp ⟨i, j⟩).2.2.1
    indirect := fun i j ↦ (hp ⟨i, j⟩).2.2.2
    disjoint := ?_ }⟩
  intro a b hab
  change Disjoint (p a).edgeSet (p b).edgeSet
  by_cases hc : cls a = cls b
  · rw [local_eq a hc, local_eq b rfl]
    exact (family (cls b)).choose_spec.2 (fun h ↦ hab (congrArg Subtype.val h))
  · exact disjoint_of_parts (D.part_disj hc) (hp a).2.1 (hp b).2.1

end Erdos184Aux
