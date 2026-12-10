import Submission.ShortTemplate

/-!
# Realizing the powered short template

A route on the old power realizes a copy of the new power: branches and poles
have their own slots, and every wire is indexed by its petal, old edge, and
interior position. The fold makes the orientation of every petal chain agree
with the orientation in the route.
-/

namespace Erdos571.ShortTemplate
open SimpleGraph

variable {r a L t : ℕ} {T : SimpleGraph (Vtx r a)} {side : Vtx r a → Bool}

/-- The order chosen by `rlLeft` and `rlRight` still represents the given edge. -/
private theorem oriented_pair {U : Type*} (H : SimpleGraph U) (c : U → Bool) (e : H.edgeSet) :
    s(rlLeft H c e, rlRight H c e) = e.val := by
  have h : s(e.val.out.1, e.val.out.2) = e.val := e.val.out_eq
  by_cases hb : c e.val.out.1 = true
  · simpa only [rlLeft, rlRight, if_pos hb] using Sym2.eq_swap.trans h
  · simpa only [rlLeft, rlRight, if_neg hb] using h

private theorem oriented_colors {U : Type*} {H : SimpleGraph U} {c : U → Bool}
    (hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) (e : H.edgeSet) :
    c (rlLeft H c e) = false ∧ c (rlRight H c e) = true := by
  have h : H.Adj e.val.out.1 e.val.out.2 := by
    change s(e.val.out.1, e.val.out.2) ∈ H.edgeSet
    rw [show s(e.val.out.1, e.val.out.2) = e.val from e.val.out_eq]
    exact e.property
  have hne := hc h
  cases hl : c e.val.out.1 <;> cases hr : c e.val.out.2 <;> simp_all [rlLeft, rlRight]

/-- It suffices to check a symmetric relation on the two ends of each label. -/
private theorem of_labels {P : Raw T L → Raw T L → Prop} (hsym : ∀ {x y}, P x y → P y x)
    (h : ∀ k : Label T L, P (ends T L side k).1 (ends T L side k).2)
    {x y : Raw T L} (hxy : (graph T L side).Adj x y) : P x y := by
  obtain ⟨⟨k, hk⟩, _⟩ := hxy
  rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h k
  · exact hsym (h k)

section Power

local notation "pSide" => (fun x => side (rootedPowerFold T t x))

/-- The unordered endpoint pair commutes with inclusion. The color of the
left endpoint rules out the swapped order. -/
private theorem oriented_petal (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (i : Fin t) (e : T.edgeSet) :
    rlLeft (rootedPower T t) pSide ((petalInclCopy T i).mapEdgeSet e) =
      petalIncl r a i (rlLeft T side e) ∧
    rlRight (rootedPower T t) pSide ((petalInclCopy T i).mapEdgeSet e) =
      petalIncl r a i (rlRight T side e) := by
  let f := petalIncl r a i
  let e' := (petalInclCopy T i).mapEdgeSet e
  have hp : s(rlLeft (rootedPower T t) pSide e', rlRight (rootedPower T t) pSide e') =
      s(f (rlLeft T side e), f (rlRight T side e)) := calc
    _ = e'.val := oriented_pair _ _ _
    _ = Sym2.map f e.val := rfl
    _ = _ := by rw [← oriented_pair T side e]; rfl
  rcases Sym2.eq_iff.mp hp with h | ⟨hl, _⟩
  · exact h
  · have hc : ∀ ⦃u v⦄, (rootedPower T t).Adj u v → pSide u ≠ pSide v :=
      fun ⦃_ _⦄ h => hside ((rootedPowerFold T t).map_adj h)
    have hfalse := (oriented_colors hc e').1
    rw [hl] at hfalse
    simp only [f, rootedPowerFold_petalIncl, (oriented_colors hside e).2] at hfalse
    contradiction

/-- Slots used by the three disjoint embeddings of a route. -/
private abbrev Slots (T : SimpleGraph (Vtx r a)) (L t : ℕ) :=
  PetalV r a t ⊕ Bool ⊕ ((rootedPower T t).edgeSet × Fin (L-1))

/-- Normalize the root and private coordinates without changing petal indices. -/
private noncomputable def powerNorm (T : SimpleGraph (Vtx r a)) (L t : ℕ) :
    (Root r ⊕ (Fin t × Priv T L)) ≃ PetalV (r+2) (newA T L) t :=
  Equiv.sumCongr (rootEq r) ((Equiv.refl _).prodCongr (privEq T L))

variable (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y))

/-- The powered raw coordinates rearrange bijectively into route slots. In
particular, distinct petals never use the same interior of a route edge. -/
private noncomputable def slotsEquiv : (Root r ⊕ (Fin t × Priv T L)) ≃ Slots T L t := calc
  _ ≃ Root r ⊕ ((Fin t × Fin a) ⊕ Fin t × (T.edgeSet × Fin (L-1))) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _)
  _ ≃ PetalV r a t ⊕ Bool ⊕ (Fin t × (T.edgeSet × Fin (L-1))) :=
    Equiv.sumSumSumComm _ _ _ _
  _ ≃ _ := Equiv.sumCongr (Equiv.refl _) <| Equiv.sumCongr (Equiv.refl _) <|
    (Equiv.prodAssoc _ _ _).symm.trans ((rootedPower_edgeEquiv T t hroot).prodCongr (Equiv.refl _))

variable {V : Type*} {G : SimpleGraph V}
variable (route : RLRoute (rootedPower T t) (fun x => side (rootedPowerFold T t x)) L G)

private def realizeSlots : Slots T L t ↪ V where
  toFun := Sum.elim route.branch (Sum.elim route.pole route.wire)
  inj' := route.branch.injective.sumElim (route.pole.injective.sumElim route.wire.injective route.pw)
    (by rintro u (b | w); exacts [route.bp u b, route.bw u w])

private noncomputable def powerEmbedding : PetalV (r+2) (newA T L) t ↪ V :=
  ((powerNorm T L t).symm.trans (slotsEquiv hroot)).toEmbedding.trans (realizeSlots route)

/-- Embed a single raw petal, tagging its private coordinates by `i`. -/
private noncomputable def petalImage (i : Fin t) : Raw T L ↪ V :=
  let incl : Raw T L ↪ Root r ⊕ (Fin t × Priv T L) :=
    (Function.Embedding.refl _).sumMap (.sectR i _)
  (incl.trans (slotsEquiv hroot).toEmbedding).trans (realizeSlots route)

private theorem powerEmbedding_petal (i : Fin t) (x : Raw T L) :
    powerEmbedding hroot route (petalIncl (r+2) (newA T L) i (normEq T L x)) =
      petalImage hroot route i x := by
  have h : powerNorm T L t (Sum.map id (fun v => (i, v)) x) =
      petalIncl (r+2) (newA T L) i (normEq T L x) := by cases x <;> rfl
  rw [← h]
  change realizeSlots route (slotsEquiv hroot ((powerNorm T L t).symm (powerNorm T L t _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem petalImage_old (i : Fin t) (v : Vtx r a) :
    petalImage hroot route i (old v) = route.branch (petalIncl r a i v) := by
  cases v <;> rfl

private theorem petalImage_chain (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hL : 0 < L) (i : Fin t) (e : T.edgeSet) (j : Fin (L+1)) :
    petalImage hroot route i (chain T L side e j) =
      route.chain ((petalInclCopy T i).mapEdgeSet e) j := by
  obtain ⟨hl, hr⟩ := oriented_petal hside i e
  by_cases hz : j.val = 0
  · have hj : j = 0 := Fin.ext hz
    rw [hj, chain_zero, petalImage_old, route.left, hl]
  by_cases he : j.val = L
  · have hj : j = Fin.last L := Fin.ext he
    rw [hj, chain_last T L side hL, petalImage_old, route.right, hr]
  · let k : Fin (L-1) := ⟨j.val-1, by omega⟩
    have hj : j = ⟨k.val+1, by have := k.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hj, chain_middle, route.middle]
    rfl

private theorem petalImage_adj (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hL : 0 < L) (i : Fin t) {x y : Raw T L} (hxy : (graph T L side).Adj x y) :
    G.Adj (petalImage hroot route i x) (petalImage hroot route i y) := by
  apply of_labels (P := fun u v => G.Adj (petalImage hroot route i u) (petalImage hroot route i v))
    (fun h => h.symm) _ hxy
  rintro (⟨e, j⟩ | v)
  · simp only [ends, petalImage_chain hroot route hside hL]
    exact route.step _ _
  · exact route.spoke (.inr (i, v))

/-- A route for the old power contains a copy of the entire powered short
extension. This also works for `t = 0` and for chains with no wires (`L = 1`). -/
noncomputable def rootedPowerCopy (T : SimpleGraph (Vtx r a)) (L : ℕ) (side : Vtx r a → Bool)
    (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y)) (hL : 0 < L)
    (route : RLRoute (rootedPower T t) (fun x => side (rootedPowerFold T t x)) L G) :
    (rootedPower (normGraph T L side) t).Copy G where
  toHom :=
    { toFun := powerEmbedding hroot route
      map_rel' := by
        intro x y hxy
        obtain ⟨i, u, v, huv, rfl, rfl⟩ := (rootedPower_adj _).1 hxy
        obtain ⟨x, y, hraw, rfl, rfl⟩ :=
          (SimpleGraph.map_adj (normEq T L).toEmbedding (graph T L side) _ _).1 huv
        change G.Adj (powerEmbedding hroot route (petalIncl _ _ i (normEq T L x)))
          (powerEmbedding hroot route (petalIncl _ _ i (normEq T L y)))
        rw [powerEmbedding_petal, powerEmbedding_petal]
        exact petalImage_adj hroot route hside hL i hraw }
  injective' := (powerEmbedding hroot route).injective

end Power

section Coloring

variable (T : SimpleGraph (Vtx r a)) (L : ℕ) (side : Vtx r a → Bool)

/-- A nonempty even-length subdivision makes both old endpoints false. If
there are no edges there are no wires either, so retain the old colors: this
exception is necessary for private surjectivity in that case. -/
private noncomputable def oldShade (b : Bool) : Bool := by
  classical
  exact if Nonempty T.edgeSet ∧ L.bodd = false then false else b

private noncomputable def rawSide : Raw T L → Bool
  | .inl (.inl x) => oldShade T L (side (.inl x))
  | .inl (.inr b) => !(oldShade T L b)
  | .inr (.inl v) => oldShade T L (side (.inr v))
  | .inr (.inr (_, k)) => (k.val + 1).bodd

private theorem rawSide_old (v : Vtx r a) :
    rawSide T L side (old v) = oldShade T L (side v) := by cases v <;> rfl

private theorem rawSide_chain (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (e : T.edgeSet) (j : Fin (L+1)) : rawSide T L side (chain T L side e j) = j.val.bodd := by
  have hE : Nonempty T.edgeSet := ⟨e⟩
  obtain ⟨hl, hr⟩ := oriented_colors hside e
  unfold chain
  split
  · rename_i hj
    simp [rawSide_old, oldShade, hl, hj]
  · split
    · rename_i hj
      cases hp : L.bodd <;> simp [rawSide_old, oldShade, hr, hj, hp, hE]
    · change (j.val - 1 + 1).bodd = j.val.bodd
      congr 1
      omega

/-- The coloring of the short template. On each old edge it alternates from
false at the left end. Each pole is opposite in color to its old neighbors. -/
noncomputable def liftedSide : Vtx (r+2) (newA T L) → Bool :=
  fun x => rawSide T L side ((normEq T L).symm x)

private theorem liftedSide_normEq (u : Raw T L) :
    liftedSide T L side (normEq T L u) = rawSide T L side u := by
  simp only [liftedSide, Equiv.symm_apply_apply]

/-- On a template with an edge, keep the old colors precisely for odd `L`. -/
theorem liftedSide_old_of_edge (hE : Nonempty T.edgeSet) (v : Vtx r a) :
    liftedSide T L side (normEq T L (old v)) = (side v && L.bodd) := by
  rw [liftedSide_normEq, rawSide_old]
  cases hp : L.bodd <;> simp [oldShade, hp, hE]

/-- Interior `k` is `k+1` steps from the false end. -/
@[simp] theorem liftedSide_wire (e : T.edgeSet) (k : Fin (L-1)) :
    liftedSide T L side (normEq T L (wire e k)) = (k.val + 1).bodd :=
  liftedSide_normEq T L side _

/-- The pole of a private vertex has the opposite color. -/
theorem liftedSide_spoke (v : Fin a) :
    liftedSide T L side (normEq T L (pole (side (.inr v)))) =
      !(liftedSide T L side (normEq T L (old (.inr v)))) := by
  simp only [liftedSide_normEq]
  rfl

/-- The normalized graph is properly colored by `liftedSide`. -/
theorem liftedSide_proper (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    ⦃u v⦄ (huv : (normGraph T L side).Adj u v) : liftedSide T L side u ≠ liftedSide T L side v := by
  obtain ⟨x, y, hxy, rfl, rfl⟩ :=
    (SimpleGraph.map_adj (normEq T L).toEmbedding (graph T L side) _ _).1 huv
  simp only [Equiv.toEmbedding_apply, liftedSide_normEq]
  apply of_labels (P := fun x y => rawSide T L side x ≠ rawSide T L side y) Ne.symm _ hxy
  rintro (⟨e, j⟩ | w)
  · simp only [ends, rawSide_chain T L side hside, Fin.val_castSucc, Fin.val_succ]
    exact (Nat.bodd_succ j.val).symm ▸ (Bool.not_ne_self j.val.bodd).symm
  · exact Bool.not_ne_self _

/-- Private colors persist for odd `L` (and for an edgeless template). For a
positive even `L` and an old edge, the first wire supplies a true private. -/
theorem liftedSide_private_surjective (hL : 0 < L)
    (hpriv : Function.Surjective (fun v : Fin a => side (.inr v))) :
    Function.Surjective (fun v : Fin (newA T L) => liftedSide T L side (.inr v)) := by
  classical
  intro b
  obtain ⟨v, hv⟩ := hpriv b
  have hold : liftedSide T L side (.inr (privEq T L (.inl v))) = oldShade T L (side (.inr v)) :=
    liftedSide_normEq T L side (old (.inr v))
  by_cases hc : Nonempty T.edgeSet ∧ L.bodd = false
  · cases b with
    | false => exact ⟨_, hold.trans (by simp [oldShade, hc])⟩
    | true =>
      obtain ⟨⟨e⟩, hp⟩ := hc
      have h₂ : 1 < L := by
        by_contra! h
        have h₁ : L = 1 := by omega
        simp [h₁] at hp
      let k : Fin (L-1) := ⟨0, by omega⟩
      refine ⟨privEq T L (.inr (e, k)), ?_⟩
      change liftedSide T L side (normEq T L (wire e k)) = true
      exact (liftedSide_wire T L side e k).trans Nat.bodd_one
  · exact ⟨_, hold.trans (by simpa only [oldShade, if_neg hc] using hv)⟩

end Coloring

end Erdos571.ShortTemplate
