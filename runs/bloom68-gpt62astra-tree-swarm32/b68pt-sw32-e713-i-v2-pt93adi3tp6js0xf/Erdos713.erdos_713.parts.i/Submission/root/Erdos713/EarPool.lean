import Submission.Erdos713.MatchPack

/-! # Selecting private ear indices on book anchors

An ear pool is an injection from index / internal side to the host. Erasing
all ears whose internal vertices occur in a finite core costs at most the
size of the core. Two pools on a pair of testers may overlap arbitrarily;
`select_pair` packs demands of `s` ears per tester starting from `2*s+1`
surviving ears on each. All outputs are indices into the original pools,
so adjacency proofs for a pool apply unchanged.
-/

open Finset
namespace E713.EarPool
variable {V : Type*} {q : ℕ}

abbrev Pool (V : Type*) (q : ℕ) := (Fin q × Bool) ↪ V

/-- Surviving indices after deleting every ear meeting a forbidden set. -/
noncomputable def live (f : Pool V q) (C : Finset V) : Finset (Fin q) :=
  ((C.preimage f f.injective.injOn).image Prod.fst)ᶜ

theorem notMem_core (f : Pool V q) (C : Finset V) {i : Fin q} (hi : i ∈ live f C)
    (b : Bool) : f (i,b) ∉ C := by
  intro h
  exact (mem_compl.mp hi) (mem_image.mpr ⟨(i,b), mem_preimage.mpr h, rfl⟩)

theorem le_card_live (f : Pool V q) (C : Finset V) : q - C.card ≤ (live f C).card := by
  classical
  have h1 : (C.preimage f f.injective.injOn).card ≤ C.card := by
    rw [card_preimage]; exact card_filter_le ..
  have h2 : ((C.preimage f f.injective.injOn).image Prod.fst).card ≤ C.card :=
    card_image_le.trans h1
  simp only [live,card_compl,Fintype.card_fin]; omega

/-- Select a prescribed number of core-disjoint ears in one pool. -/
theorem select_one (f : Pool V q) (C : Finset V) (s : ℕ) (hs : s + C.card ≤ q) :
    ∃ u : Fin s ↪ Fin q, ∀ i b, f (u i,b) ∉ C := by
  have hl := le_card_live f C
  have h : s ≤ (live f C).card := by omega
  exact ⟨((live f C).orderEmbOfCardLe h).toEmbedding,fun i b ↦
    notMem_core f C ((live f C).orderEmbOfCardLe_mem h i) b⟩

noncomputable def ends [DecidableEq V] (f : Pool V q) (i : Fin q) : Finset V :=
  univ.image (fun b : Bool ↦ f (i,b))

lemma mem_ends [DecidableEq V] (f : Pool V q) (i : Fin q) (b : Bool) : f (i,b) ∈ ends f i :=
  mem_image_of_mem _ (mem_univ b)

lemma ends_card [DecidableEq V] (f : Pool V q) (i : Fin q) : (ends f i).card ≤ 2 := by
  calc
    _ ≤ (univ : Finset Bool).card := card_image_le
    _ = _ := by decide

lemma ends_disjoint [DecidableEq V] (f : Pool V q) {i j : Fin q} (hij : i ≠ j) :
    Disjoint (ends f i) (ends f j) := by
  apply disjoint_left.mpr; intro x hx hy
  obtain ⟨a, _, ha⟩ := mem_image.mp hx
  obtain ⟨b, _, hb⟩ := mem_image.mp hy
  exact hij (congrArg Prod.fst (f.injective (ha.trans hb.symm)))

/-- Simultaneously select ears on two testers. They avoid the core, and no
internal vertex is used on both testers. -/
theorem select_pair (A B : Pool V q) (C : Finset V) (s : ℕ) (hs : 2*s+1 + C.card ≤ q) :
    ∃ u v : Fin s ↪ Fin q, (∀ i b, A (u i,b) ∉ C) ∧ (∀ i b, B (v i,b) ∉ C) ∧
      ∀ i j a b, A (u i,a) ≠ B (v j,b) := by
  classical
  have ha := le_card_live A C
  have hb := le_card_live B C
  obtain ⟨X, hX, Y, hY, hXc, hYc, hdiff⟩ := E713.MatchPack.two_matchings (ends A) (ends B)
    (live A C) (live B C) (fun i _ ↦ ends_card A i) (fun j _ ↦ ends_card B j)
    (fun _ _ _ _ h ↦ ends_disjoint A h) (fun _ _ _ _ h ↦ ends_disjoint B h) s (by omega) (by omega)
  let u := (X.orderEmbOfFin hXc).toEmbedding
  let v := (Y.orderEmbOfFin hYc).toEmbedding
  have hu (i) : u i ∈ X := X.orderEmbOfFin_mem hXc i
  have hv (j) : v j ∈ Y := Y.orderEmbOfFin_mem hYc j
  refine ⟨u,v, fun i b ↦ notMem_core A C (hX (hu i)) b, fun j b ↦ notMem_core B C (hY (hv j)) b, ?_⟩
  intro i j a b he
  exact disjoint_left.mp (hdiff (u i) (hu i) (v j) (hv j)) (mem_ends A _ a) (he ▸ mem_ends B _ b)

/-- Distinct record groups do not collide when every chosen vertex belongs
to the finite vertex record named by its group. -/
theorem group_eq_of_records {B D : Type*} {q : B → ℕ} (raw : (b : B) → Pool V (q b))
    (group : B → D) (record : D → Finset V) (hdis : (Set.univ : Set D).PairwiseDisjoint record)
    (hrec : ∀ b x, raw b x ∈ record (group b)) (b c : B) (x y) (he : raw b x = raw c y) :
    group b = group c := by
  by_contra h
  exact disjoint_left.mp (hdis (Set.mem_univ _) (Set.mem_univ _) h) (hrec b x) (he ▸ hrec c y)

/-- Combine index selections whose only possible conflicts are within a
group, and for which the surviving indices within each group were packed.
The ambient pool width may vary with the book. -/
theorem injective_grouped {B D : Type*} {q len : B → ℕ} (raw : (b : B) → Pool V (q b))
    (pick : (b : B) → Fin (len b) ↪ Fin (q b)) (group : B → D)
    (hgroup : ∀ b c x y, raw b x = raw c y → group b = group c)
    (hwithin : ∀ b c, group b = group c → b ≠ c → ∀ i j a z,
      raw b (pick b i,a) ≠ raw c (pick c j,z)) :
    Function.Injective (fun p : (Σ b, Fin (len b) × Bool) ↦ raw p.1 (pick p.1 p.2.1,p.2.2)) := by
  rintro ⟨b,i,a⟩ ⟨c,j,z⟩ he
  change raw b (pick b i,a) = raw c (pick c j,z) at he
  have hbc : b = c := by
    by_contra h
    exact hwithin b c (hgroup b c _ _ he) h i j a z he
  subst c
  obtain ⟨hh,hz⟩ := Prod.mk.inj (raw b |>.injective he)
  obtain rfl := (pick b).injective hh
  obtain rfl := hz
  rfl

end E713.EarPool
