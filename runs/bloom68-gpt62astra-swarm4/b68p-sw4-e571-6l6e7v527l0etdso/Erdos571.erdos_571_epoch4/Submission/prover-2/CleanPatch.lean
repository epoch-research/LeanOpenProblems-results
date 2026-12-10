import Submission.RootedLower

/-!
# Clean patches under tagged subdivision

`Stretch G H k` exhibits the old vertices of `G`, a chain of length `k + 1`
for each old edge, and the tag edges inside an arbitrary graph `H`.
`CleanPatch.stretch` transports patches along this data. Only the old *petal*
vertices contribute tag edges; the tags themselves become common roots.
-/

namespace Erdos571
open Function SimpleGraph

/-- A patchwork whose petal vertices have distinct labels even across patches. -/
structure CleanPatch {V : Type} (G : SimpleGraph V) (P : Type) (a b r : ℕ)
    extends Generic.Patchwork G P a b r where
  petal_global : Injective (fun z : P × Fin a => petal z.1 z.2)

/-- A tagged subdivision inside `H`. Each oriented old edge has a simple path of
length `k + 1`. Different unordered edges have disjoint interiors; for reverse
orientations one may simply take reverse paths. No condition is imposed on the
other adjacencies of `H` or on the selector `χ`. -/
structure Stretch {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) where
  old : V ↪ W
  tag : Bool → W
  χ : V → Bool
  tag_adj : ∀ v, H.Adj (tag (χ v)) (old v)
  tag_ne_old : ∀ t v, tag t ≠ old v
  path : ∀ {v w}, G.Adj v w → Fin (k + 2) ↪ W
  path_zero : ∀ {v w} (h : G.Adj v w), path h 0 = old v
  path_last : ∀ {v w} (h : G.Adj v w), path h (Fin.last (k + 1)) = old w
  path_adj : ∀ {v w} (h : G.Adj v w) (i : Fin (k + 1)), H.Adj (path h i.castSucc) (path h i.succ)
  mid_ne_old : ∀ {v w} (h : G.Adj v w) (i : Fin k) u, path h i.succ.castSucc ≠ old u
  mid_ne_tag : ∀ {v w} (h : G.Adj v w) (i : Fin k) t, path h i.succ.castSucc ≠ tag t
  mid_edge : ∀ {v w v' w'} (h : G.Adj v w) (h' : G.Adj v' w') (i j : Fin k),
    path h i.succ.castSucc = path h' j.succ.castSucc → s(v,w) = s(v',w')

variable {V W P : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b r k : ℕ}

/-- Case split on a position along a chain: first, interior, or last. -/
private theorem posCases {C : Fin (k + 2) → Prop} (first : C 0)
    (mid : ∀ i : Fin k, C i.succ.castSucc) (last : C (Fin.last (k + 1))) : ∀ j, C j :=
  Fin.lastCases last (Fin.cases first mid)

namespace Stretch
variable (S : Stretch G H k) {v w v' w' : V}

private def stepEdge (h : G.Adj v w) (i : Fin (k + 1)) :=
  s(S.path h i.castSucc, S.path h i.succ)

private def tagEdge (v : V) := s(S.tag (S.χ v), S.old v)

private theorem path_ne_tag (h : G.Adj v w) (t : Bool) : ∀ j, S.path h j ≠ S.tag t :=
  posCases (by rw [S.path_zero]; exact (S.tag_ne_old _ _).symm) (fun i => S.mid_ne_tag h i t)
    (by rw [S.path_last]; exact (S.tag_ne_old _ _).symm)

private theorem source_of_mid_eq (h : G.Adj v w) (h' : G.Adj v' w') (i : Fin k) :
    ∀ j, S.path h i.succ.castSucc = S.path h' j → s(v,w) = s(v',w') :=
  posCases (fun e => (S.mid_ne_old h i v' (e.trans (S.path_zero h'))).elim)
    (fun j => S.mid_edge h h' i j)
    (fun e => (S.mid_ne_old h i w' (e.trans (S.path_last h'))).elim)

/-- A subedge determines its old unordered edge, including in the unsubdivided case. -/
private theorem source_of_step_eq (h : G.Adj v w) (h' : G.Adj v' w') (i j : Fin (k + 1))
    (he : S.stepEdge h i = S.stepEdge h' j) : s(v,w) = s(v',w') := by
  cases k with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    change s(S.path h 0, S.path h (Fin.last 1)) = s(S.path h' 0, S.path h' (Fin.last 1)) at he
    rw [S.path_zero, S.path_last, S.path_zero, S.path_last] at he
    exact S.old.sym2Map.injective he
  | succ k =>
    have recover (t : Fin (k + 1)) (hm : S.path h t.succ.castSucc ∈ S.stepEdge h' j) :
        s(v,w) = s(v',w') := by
      rcases Sym2.mem_iff.mp hm with eq | eq <;> exact S.source_of_mid_eq h h' t _ eq
    cases i using Fin.cases with
    | zero =>
      apply recover 0
      rw [← he]
      exact Sym2.mem_mk_right _ _
    | succ i =>
      apply recover i
      rw [← he]
      exact Sym2.mem_mk_left _ _

private theorem stepEdge_inj (h : G.Adj v w) : Injective (S.stepEdge h) := by
  intro i j he
  have hij : s(i.castSucc,i.succ) = s(j.castSucc,j.succ) := (S.path h).sym2Map.injective he
  rcases Sym2.eq_iff.mp hij with ⟨hl, _⟩ | ⟨hl, hr⟩
  · exact Fin.castSucc_injective _ hl
  · have h₁ := congrArg Fin.val hl
    have h₂ := congrArg Fin.val hr
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

private theorem stepEdge_ne_tagEdge (h : G.Adj v w) (i : Fin (k + 1)) (u : V) :
    S.stepEdge h i ≠ S.tagEdge u := by
  intro he
  rcases Sym2.eq_iff.mp he with e | e
  · exact S.path_ne_tag h _ _ e.1
  · exact S.path_ne_tag h _ _ e.2

private theorem tagEdge_inj : Injective S.tagEdge := by
  intro u v he
  rcases Sym2.eq_iff.mp he with e | e
  · exact S.old.injective e.2
  · exact (S.tag_ne_old _ _ e.1).elim

end Stretch

namespace CleanPatch
open Set

/-- Package structured enumerations as `Fin`-indexed patchwork data. The endpoint
labels can be chosen independently for each edge: only their vertex values matter. -/
private noncomputable def ofEdgeList {R A B : Type} (ρ : R ≃ Fin r) (α : A ≃ Fin a) (β : B ≃ Fin b)
    (roots : R → V) (petals : P → A → V) (hp : Injective petals)
    (hg : Injective (fun z : P × A => petals z.1 z.2)) (ends : P × B → V × V)
    (hadj : ∀ z, G.Adj (ends z).1 (ends z).2)
    (hinj : Injective fun z => s((ends z).1, (ends z).2))
    (cover : ∀ z, (ends z).1 ∈ range (Sum.elim roots (petals z.1)) ∧
      (ends z).2 ∈ range (Sum.elim roots (petals z.1))) : CleanPatch G P a b r := by
  let e := (Equiv.refl P).prodCongr β.symm
  let eval (p : P) := Sum.elim (roots ∘ ρ.symm) (petals p ∘ α.symm)
  have liftLabel {p : P} {v : V} (hv : v ∈ range (Sum.elim roots (petals p))) :
      v ∈ range (eval p) := by
    obtain ⟨i | j, h⟩ := hv
    · exact ⟨.inl (ρ i), by simpa [eval] using h⟩
    · exact ⟨.inr (α j), by simpa [eval] using h⟩
  have left (z : P × Fin b) : ∃ i, eval z.1 i = (ends (e z)).1 := liftLabel (cover (e z)).1
  have right (z : P × Fin b) : ∃ i, eval z.1 i = (ends (e z)).2 := liftLabel (cover (e z)).2
  refine {
    root := roots ∘ ρ.symm, petal := fun p => petals p ∘ α.symm
    petal_inj := ?_, petal_global := hg.comp ((Equiv.refl P).prodCongr α.symm).injective
    fst := fun z => (left z).choose, snd := fun z => (right z).choose
    edge := ?_, edge_inj := ?_ }
  · intro p q h
    apply hp
    funext i
    simpa using congrFun h (α i)
  · intro z
    change G.Adj (eval z.1 _) (eval z.1 _)
    rw [(left z).choose_spec, (right z).choose_spec]
    exact hadj (e z)
  · intro z z' h
    apply e.injective
    apply hinj
    change s(eval z.1 _, eval z.1 _) = s(eval z'.1 _, eval z'.1 _) at h
    simpa only [(left z).choose_spec, (right z).choose_spec, (left z').choose_spec,
      (right z').choose_spec] using h

private abbrev RootIx (r : ℕ) := Fin r ⊕ Bool
private abbrev PetalIx (a b k : ℕ) := Fin a ⊕ (Fin k × Fin b)
private abbrev EdgeIx (a b k : ℕ) := (Fin (k + 1) × Fin b) ⊕ Fin a

variable (T : CleanPatch G P a b r) (S : Stretch G H k)

private def roots : RootIx r → W := Sum.elim (S.old ∘ T.root) S.tag

private def petals (p : P) : PetalIx a b k → W :=
  Sum.elim (S.old ∘ T.petal p) (fun (i, e) => S.path (T.edge (p,e)) i.succ.castSucc)

private theorem petals_inj : Injective (petals T S) := by
  intro p q h
  apply T.petal_inj
  funext i
  exact S.old.injective (congrFun h (.inl i))

private theorem petals_global : Injective (fun z : P × PetalIx a b k => petals T S z.1 z.2) := by
  rintro ⟨p, l⟩ ⟨q, m⟩ h
  rcases l with i | ⟨t,e⟩ <;> rcases m with j | ⟨u,f⟩
  · have hz : (p,i) = (q,j) := T.petal_global (S.old.injective h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    rfl
  · exact (S.mid_ne_old (T.edge (q,f)) u (T.petal p i) h.symm).elim
  · exact (S.mid_ne_old (T.edge (p,e)) t (T.petal q j) h).elim
  · have hz : (p,e) = (q,f) := T.edge_inj (S.mid_edge (T.edge (p,e)) (T.edge (q,f)) t u h)
    obtain ⟨hp, he⟩ := Prod.mk.inj hz
    subst q; subst f
    have htu : t = u := Fin.succ_injective _ (Fin.castSucc_injective _ ((S.path (T.edge (p,e))).injective h))
    subst u; rfl

private def ends : P × EdgeIx a b k → W × W
  | (p, .inl (i,e)) => (S.path (T.edge (p,e)) i.castSucc, S.path (T.edge (p,e)) i.succ)
  | (p, .inr j) => (S.tag (S.χ (T.petal p j)), S.old (T.petal p j))

private theorem ends_inj : Injective (fun z => s((ends T S z).1, (ends T S z).2)) := by
  rintro ⟨p, l⟩ ⟨q, m⟩ h
  rcases l with ⟨i,e⟩ | i <;> rcases m with ⟨j,f⟩ | j
  · have hz : (p,e) = (q,f) :=
      T.edge_inj (S.source_of_step_eq (T.edge (p,e)) (T.edge (q,f)) i j h)
    obtain ⟨hp, he⟩ := Prod.mk.inj hz
    subst q; subst f
    have hij : i = j := S.stepEdge_inj (T.edge (p,e)) h
    subst j; rfl
  · exact (S.stepEdge_ne_tagEdge (T.edge (p,e)) i (T.petal q j) h).elim
  · exact (S.stepEdge_ne_tagEdge (T.edge (q,f)) j (T.petal p i) h.symm).elim
  · have hz : (p,i) = (q,j) := T.petal_global (S.tagEdge_inj h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    rfl

private theorem path_covered (z : P × Fin b) : ∀ j,
    S.path (T.edge z) j ∈ range (Sum.elim (roots T S) (petals T S z.1)) := by
  have hold (l : Fin r ⊕ Fin a) :
      S.old (Sum.elim T.root (T.petal z.1) l) ∈ range (Sum.elim (roots T S) (petals T S z.1)) := by
    cases l with
    | inl i => exact ⟨.inl (.inl i), rfl⟩
    | inr i => exact ⟨.inr (.inl i), rfl⟩
  exact posCases (by rw [S.path_zero]; exact hold (T.fst z)) (fun i => ⟨.inr (.inr (i,z.2)), rfl⟩)
    (by rw [S.path_last]; exact hold (T.snd z))

/-- Transport a clean patchwork: keep the old petal vertices, add all its edge
interiors, and use every chain step and one tag edge per old petal vertex. -/
noncomputable def stretch : CleanPatch H P (a + k * b) ((k + 1) * b + a) (r + 2) := by
  let ρ : RootIx r ≃ Fin (r + 2) := Fintype.equivFinOfCardEq (by simp [RootIx])
  let α : PetalIx a b k ≃ Fin (a + k * b) := Fintype.equivFinOfCardEq (by simp [PetalIx])
  let β : EdgeIx a b k ≃ Fin ((k + 1) * b + a) := Fintype.equivFinOfCardEq (by simp [EdgeIx])
  refine ofEdgeList ρ α β (roots T S) (petals T S) (petals_inj T S) (petals_global T S)
    (ends T S) ?_ (ends_inj T S) ?_
  · rintro ⟨p, ⟨i,e⟩ | j⟩
    · exact S.path_adj (T.edge (p,e)) i
    · exact S.tag_adj (T.petal p j)
  · rintro ⟨p, ⟨i,e⟩ | j⟩
    · exact ⟨path_covered T S (p,e) i.castSucc, path_covered T S (p,e) i.succ⟩
    · exact ⟨⟨.inl (.inr (S.χ (T.petal p j))), rfl⟩, ⟨.inr (.inl j), rfl⟩⟩

end CleanPatch
end Erdos571
