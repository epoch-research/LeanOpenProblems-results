import FormalConjecturesUtil

/-! Rooted graph powers (copies on a common set of roots with disjoint interiors). -/

open Function SimpleGraph

namespace Erdos571.Rooted

variable {R I J J' : Type*}

/-- Include the template vertices in petal `j`. -/
def petal (j : J) : R ⊕ I ↪ R ⊕ J × I :=
  (Function.Embedding.refl R).sumMap ⟨fun i => (j, i), fun _ _ h => congrArg Prod.snd h⟩

@[simp] lemma petal_inl (j : J) (r : R) : petal (I := I) j (.inl r) = .inl r := rfl
@[simp] lemma petal_inr (j : J) (i : I) : petal (R := R) j (.inr i) = .inr (j, i) := rfl

/-- A graph consisting of `J` copies of `T`, with their roots identified. -/
def power (T : SimpleGraph (R ⊕ I)) (J : Type*) : SimpleGraph (R ⊕ J × I) :=
  ⨆ j : J, T.map (petal j)

theorem power_adj {T : SimpleGraph (R ⊕ I)} {u v : R ⊕ J × I} :
    (power T J).Adj u v ↔ ∃ j x y, T.Adj x y ∧ petal j x = u ∧ petal j y = v := by
  simp only [power, iSup_adj, map_adj]

/-- Each petal is an isomorphic copy of the template. -/
def petalCopy (T : SimpleGraph (R ⊕ I)) (j : J) : T.Copy (power T J) :=
  ⟨⟨petal j, fun {x y} h => power_adj.mpr ⟨j, x, y, h, rfl, rfl⟩⟩, (petal j).injective⟩

@[simp] lemma petalCopy_apply (T : SimpleGraph (R ⊕ I)) (j : J) (x : R ⊕ I) :
    petalCopy T j x = petal j x := rfl

/-- Reindex the petals, allowing them to be identified. -/
def powerMap (f : J → J') : R ⊕ J × I → R ⊕ J' × I := Sum.map id (Prod.map f id)

@[simp] lemma powerMap_inl (f : J → J') (r : R) : powerMap (I := I) f (.inl r) = .inl r := rfl
@[simp] lemma powerMap_inr (f : J → J') (j : J) (i : I) :
    powerMap (R := R) f (.inr (j, i)) = .inr (f j, i) := rfl
@[simp] lemma powerMap_petal (f : J → J') (j : J) (x : R ⊕ I) :
    powerMap f (petal j x) = petal (f j) x := by cases x <;> rfl

/-- Petal reindexing is always a graph homomorphism. -/
def powerMapHom (T : SimpleGraph (R ⊕ I)) (f : J → J') : power T J →g power T J' := by
  refine ⟨powerMap f, ?_⟩
  rintro u v h
  rcases power_adj.mp h with ⟨j, x, y, hxy, rfl, rfl⟩
  rw [powerMap_petal, powerMap_petal]
  exact power_adj.mpr ⟨f j, x, y, hxy, rfl, rfl⟩

@[simp] lemma powerMapHom_apply (T : SimpleGraph (R ⊕ I)) (f : J → J') (u : R ⊕ J × I) :
    powerMapHom T f u = powerMap f u := rfl

/-- Injective reindexing also gives an injective graph homomorphism. -/
def powerMapCopy (T : SimpleGraph (R ⊕ I)) (f : J ↪ J') : (power T J).Copy (power T J') where
  toHom := powerMapHom T f
  injective' := ((Function.Embedding.refl R).sumMap (f.prodMap (Function.Embedding.refl I))).injective

@[simp] lemma powerMapCopy_apply (T : SimpleGraph (R ⊕ I)) (f : J ↪ J') (u : R ⊕ J × I) :
    powerMapCopy T f u = powerMap f u := rfl

/-- Forget all petal indices. -/
def fold : R ⊕ J × I → R ⊕ I := Sum.map id Prod.snd

@[simp] lemma fold_petal (j : J) (x : R ⊕ I) : fold (petal j x) = x := by cases x <;> rfl

/-- The folding map sends each edge back to its underlying edge in the template. -/
def foldHom (T : SimpleGraph (R ⊕ I)) (J : Type*) : power T J →g T := by
  refine ⟨fold, ?_⟩
  intro u v h
  obtain ⟨j,x,y,hxy,rfl,rfl⟩ := power_adj.mp h
  simpa using hxy

theorem isBipartite_power {T : SimpleGraph (R ⊕ I)} (hT : T.IsBipartite) (J : Type*) :
    (power T J).IsBipartite := SimpleGraph.Colorable.of_hom (foldHom T J) hT

/-- No petal edge can be shared by another petal if the root set contains no edge. -/
private lemma edge_has_inr {T : SimpleGraph (R ⊕ I)}
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) (e : T.edgeSet) :
    ∃ i : I, (.inr i : R ⊕ I) ∈ e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    cases x with
    | inr i => exact ⟨i, Sym2.mem_mk_left _ _⟩
    | inl r =>
      cases y with
      | inr i => exact ⟨i, Sym2.mem_mk_right _ _⟩
      | inl r' => exact (hR r r' he).elim

/-- Distinct petal/edge pairs give distinct edges of the power. -/
def powerEdges (T : SimpleGraph (R ⊕ I)) (J : Type*)
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) : J × T.edgeSet ↪ (power T J).edgeSet where
  toFun p := (petalCopy T p.1).mapEdgeSet p.2
  inj' := by
    rintro ⟨j,e⟩ ⟨k,d⟩ h
    obtain ⟨i, hi⟩ := edge_has_inr hR e
    have hm : (e.val.map (petal j)) = d.val.map (petal k) := congrArg Subtype.val h
    have hv : (.inr (j, i) : R ⊕ J × I) ∈ e.val.map (petal j) :=
      Sym2.mem_map.mpr ⟨.inr i, hi, rfl⟩
    rw [hm, Sym2.mem_map] at hv
    obtain ⟨x, -, hx⟩ := hv
    have hkj : k = j := by
      cases x with
      | inl r => contradiction
      | inr i' => exact congrArg Prod.fst (Sum.inr.inj hx)
    subst k
    have hd := (petal j : R ⊕ I ↪ R ⊕ J × I).sym2Map.injective hm
    exact congrArg (fun e' : T.edgeSet => (j,e')) (Subtype.ext hd)

@[simp] lemma powerEdges_val (T : SimpleGraph (R ⊕ I)) (J : Type*)
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) (j : J) (e : T.edgeSet) :
    ((powerEdges T J hR (j, e)).val) = e.val.map (petal j) := rfl

/-- The power induces a bijection from petal/edge pairs onto its edge set. -/
noncomputable def powerEdgesEquiv (T : SimpleGraph (R ⊕ I)) (J : Type*)
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) : J × T.edgeSet ≃ (power T J).edgeSet :=
  Equiv.ofBijective (powerEdges T J hR) ⟨(powerEdges T J hR).injective, by
    intro e
    have he := e.property
    simp only [power, edgeSet_iSup, edgeSet_map, Set.mem_iUnion, Set.mem_image] at he
    obtain ⟨j,d,hd,hde⟩ := he
    exact ⟨(j, ⟨d,hd⟩), Subtype.ext hde⟩⟩

lemma card_edgeSet_power (T : SimpleGraph (R ⊕ I)) (J : Type*)
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) [Fintype J] [Fintype T.edgeSet]
    [Fintype (power T J).edgeSet] :
    Fintype.card (power T J).edgeSet = Fintype.card J * Fintype.card T.edgeSet := by
  rw [← Fintype.card_congr (powerEdgesEquiv T J hR), Fintype.card_prod]

end Erdos571.Rooted
