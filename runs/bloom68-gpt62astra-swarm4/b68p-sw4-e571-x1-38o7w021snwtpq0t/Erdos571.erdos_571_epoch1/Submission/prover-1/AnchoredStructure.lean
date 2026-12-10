import Submission.Anchored
import Submission.AllRatPatterns

/-!
# Structure and coloring of the anchored subdivision

Shadow edges lift to walks along their chains. To color a chain of odd length, keep the
shadow coloring; for even length start every shadow vertex at `false`. In either case the
color alternates along the chain, and each tooth has the opposite color to its parent.
-/

namespace Erdos571.Pattern

open SimpleGraph

variable {R U E : Type*}

/-- Forget the copy index, retaining the original vertex. -/
def forgetCopy {L : Type*} : R ⊕ (L × U) → R ⊕ U := Sum.map id Prod.snd

@[simp] theorem forgetCopy_atCopy {L : Type*} (l : L) (v : R ⊕ U) :
    forgetCopy (atCopy l v) = v := by cases v <;> rfl

/-- Simplicity is exactly uniqueness of the unordered endpoint pair. -/
theorem simpleEdges_iff_pair (J : Pattern R U E) : J.SimpleEdges ↔
    ∀ e f j, J.endpt e false = J.endpt f j → J.endpt e true = J.endpt f (!j) → e = f := by
  classical
  constructor
  · intro hs e f j h₀ h₁
    by_contra hef
    let o (x : E) := if x = f then j else false
    apply hef (hs o ?_)
    funext b
    cases j <;> cases b <;> simpa [flip, o, hef] using (by first | exact h₀ | exact h₁)
  · intro h o e f hef
    have h₀ := congrFun hef false
    have h₁ := congrFun hef true
    cases he : o e <;> cases hf : o f <;> simp [flip, he, hf] at h₀ h₁ <;>
      first | exact h e f false h₀ h₁ | exact h e f true h₀ h₁
            | exact h e f false h₁ h₀ | exact h e f true h₁ h₀

@[simp] theorem shadowVertex_inj (m : ℕ) (v w : R ⊕ U) :
    shadowVertex m E v = shadowVertex m E w ↔ v = w := by
  cases v <;> cases w <;> simp [shadowVertex]

@[simp] private theorem shadowVertex_ne_inner (m : ℕ) (v : R ⊕ U) (e : E) (i : Fin m) :
    shadowVertex m E v ≠ .inr (.inr (e, i)) := by cases v <;> simp [shadowVertex]

@[simp] private theorem inner_ne_shadowVertex (m : ℕ) (e : E) (i : Fin m) (v : R ⊕ U) :
    Sum.inr (.inr (e, i)) ≠ shadowVertex m E v := (shadowVertex_ne_inner m v e i).symm

private theorem position_cases {m : ℕ} (i : Fin (m+2)) :
    i = 0 ∨ i = Fin.last (m+1) ∨ ∃ k : Fin m, i = k.castSucc.succ := by
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact Or.inr (Or.inl (Fin.succ_last _))
    | cast k => exact Or.inr (Or.inr ⟨k, rfl⟩)

/-- The interior positions are private to their chain; its two ends are distinct by `NoLoops`. -/
theorem chainVertex_injective (J : Pattern R U E) (h : J.NoLoops) (m : ℕ) (e : E) :
    Function.Injective (J.chainVertex m e) := by
  intro i k hik
  rcases position_cases i with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases position_cases k with rfl | rfl | ⟨k, rfl⟩ <;>
    simp_all [h e, (h e).symm]

private theorem chainVertex_inner_label (J : Pattern R U E) (m : ℕ) (e f : E)
    (i : Fin (m+2)) (k : Fin m) (h : J.chainVertex m e i = .inr (.inr (f,k))) : e = f := by
  rcases position_cases i with rfl | rfl | ⟨i, rfl⟩ <;> simp_all

private theorem chainVertex_ne_tooth (J : Pattern R U E) (m : ℕ) (e : E)
    (i : Fin (m+2)) (u : U) : J.chainVertex m e i ≠ .inl (.inr u) := by
  rcases position_cases i with rfl | rfl | ⟨i, rfl⟩
  · cases h : J.endpt e false <;> simp [h, shadowVertex]
  · cases h : J.endpt e true <;> simp [h, shadowVertex]
  · simp

theorem anchored_noLoops (J : Pattern R U E) (hnl : J.NoLoops) (m : ℕ) :
    (J.anchored m).NoLoops := by
  rintro (u | ⟨e,i⟩)
  · exact Sum.inl_ne_inr
  · exact (J.chainVertex_injective hnl m e).ne Fin.castSucc_lt_succ.ne

/-- When `m > 0`, every chain segment has a subdivision vertex as an endpoint. -/
theorem anchored_exists_inner (J : Pattern R U E) {m : ℕ} (hm : 0 < m) (e : E)
    (i : Fin (m+1)) : ∃ (b : Bool) (k : Fin m),
      (J.anchored m).endpt (.inr (e,i)) b = .inr (.inr (e,k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  cases i using Fin.cases with
  | zero => exact ⟨true, 0, J.chainVertex_inner (m+1) e 0⟩
  | succ k => exact ⟨false, k, J.chainVertex_inner (m+1) e k⟩

theorem anchored_hasInternalEnd (J : Pattern R U E) {m : ℕ} (hm : 0 < m) :
    (J.anchored m).HasInternalEnd := by
  rintro (u | ⟨e,i⟩)
  · exact ⟨true, .inl u, rfl⟩
  · obtain ⟨b,k,h⟩ := J.anchored_exists_inner hm e i
    exact ⟨b, .inr (e,k), h⟩

private theorem anchored_zero_segment (J : Pattern R U E) (e : E) (b : Bool) :
    (J.anchored 0).endpt (.inr (e, 0)) b = shadowVertex 0 E (J.endpt e b) := by
  cases b
  · exact J.chainVertex_zero 0 e
  · exact J.chainVertex_last 0 e

theorem anchored_simpleEdges (J : Pattern R U E) (hnl : J.NoLoops) (hse : J.SimpleEdges)
    (m : ℕ) : (J.anchored m).SimpleEdges := by
  apply (simpleEdges_iff_pair _).mpr
  rintro (u | ⟨e,i⟩) (v | ⟨f,k⟩) j h₀ h₁
  · cases j <;> simp_all [anchored]
  · exact False.elim (J.chainVertex_ne_tooth m f _ u h₀.symm)
  · cases j
    · exact False.elim (J.chainVertex_ne_tooth m e i.castSucc v h₀)
    · exact False.elim (J.chainVertex_ne_tooth m e i.succ v h₁)
  · cases m with
    | zero =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp only [anchored_zero_segment, shadowVertex_inj] at h₀ h₁
      rw [(simpleEdges_iff_pair _).mp hse e f j h₀ h₁]
    | succ m =>
      obtain ⟨b,p,hp⟩ := J.anchored_exists_inner (Nat.succ_pos m) e i
      have hf : e = f := by
        cases b
        · exact (J.chainVertex_inner_label _ f e _ p (h₀.symm.trans hp)).symm
        · exact (J.chainVertex_inner_label _ f e _ p (h₁.symm.trans hp)).symm
      subst f
      have hi := J.chainVertex_injective hnl (m+1) e
      cases j
      · rw [Fin.castSucc_injective _ (hi h₀)]
      · have h := congrArg Fin.val (hi (a₁ := i.castSucc) (a₂ := k.succ) h₀)
        have h' := congrArg Fin.val (hi (a₁ := i.succ) (a₂ := k.castSucc) h₁)
        simp only [Fin.val_castSucc, Fin.val_succ] at h h'
        omega

/-- Every position on a chain is reachable from its initial shadow vertex, in any copy. -/
theorem anchored_reachable_chainVertex (J : Pattern R U E) (hnl : J.NoLoops) (m : ℕ)
    {t : ℕ} (l : Fin t) (e : E) (i : Fin (m+2)) : ((J.anchored m).power t).Reachable
      (atCopy l (shadowVertex m E (J.endpt e false))) (atCopy l (J.chainVertex m e i)) := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih => exact ih.trans ((J.anchored m).adj_atCopy_of_noLoops
      (J.anchored_noLoops hnl m) l (.inr (e,k)) false).reachable

private theorem reachable_of_steps {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : A → B) (step : ∀ {v w}, G.Adj v w → H.Reachable (f v) (f w))
    {v w} (h : G.Reachable v w) : H.Reachable (f v) (f w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (step h).trans ih

/-- Lift shadow walks, then attach the teeth and the interior chain positions. -/
theorem anchored_power_one_connected (J : Pattern R U E) (hnl : J.NoLoops)
    (hc : (J.power 1).Connected) (m : ℕ) : ((J.anchored m).power 1).Connected := by
  let G := (J.anchored m).power 1
  let sh (v : R ⊕ U) := atCopy (0 : Fin 1) (shadowVertex m E v)
  let f (v : R ⊕ (Fin 1 × U)) := sh (forgetCopy v)
  have step {v w} (h : (J.power 1).Adj v w) : G.Reachable (f v) (f w) := by
    obtain ⟨_,l,e,b,rfl,rfl⟩ := h
    have he : G.Reachable (sh (J.endpt e false)) (sh (J.endpt e true)) := by
      simpa only [chainVertex_last] using J.anchored_reachable_chainVertex hnl m 0 e (Fin.last (m+1))
    cases b <;> simp only [f, forgetCopy_atCopy] <;> first | exact he | exact he.symm
  obtain ⟨a⟩ := hc.nonempty
  have shadow (v : R ⊕ U) : G.Reachable (f a) (sh v) := by
    simpa only [f, forgetCopy_atCopy] using reachable_of_steps f step (hc a (atCopy 0 v))
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨f a, ?_⟩
  rintro ((r | u) | ⟨l, u | ⟨e,i⟩⟩)
  · exact shadow (.inl r)
  · exact (shadow (.inr u)).trans ((J.anchored m).adj_atCopy_of_noLoops
      (J.anchored_noLoops hnl m) 0 (.inl u) true).reachable
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    exact shadow (.inr u)
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    apply (shadow (J.endpt e false)).trans
    change ((J.anchored m).power 1).Reachable _ (atCopy 0 (.inr (.inr (e,i))))
    rw [← J.chainVertex_inner m e i]
    exact J.anchored_reachable_chainVertex hnl m 0 e i.castSucc.succ

/-- The connected shadow is inhabited, so the anchored copies have a common root. -/
theorem anchored_power_connected (J : Pattern R U E) (hnl : J.NoLoops)
    (hc : (J.power 1).Connected) (m : ℕ) {t : ℕ} (ht : 0 < t) :
    ((J.anchored m).power t).Connected := by
  let : Nonempty (R ⊕ U) := hc.nonempty.map forgetCopy
  exact (J.anchored m).power_connected_of_one (J.anchored_power_one_connected hnl hc m) ht

theorem anchored_power_not_isIsolated (J : Pattern R U E) [Nonempty U] (hnl : J.NoLoops)
    (hc : (J.power 1).Connected) (m : ℕ) {t : ℕ} (ht : 0 < t) (v) :
    ¬ ((J.anchored m).power t).IsIsolated v := by
  obtain ⟨u⟩ := ‹Nonempty U›
  let : Nontrivial ((R ⊕ U) ⊕ (Fin t × (U ⊕ (E × Fin m)))) :=
    ⟨.inl (.inr u), .inr (⟨0,ht⟩, .inl u), Sum.inl_ne_inr⟩
  exact (J.anchored_power_connected hnl hc m ht).preconnected.not_isIsolated v

/-- No two labels are counted as the same undirected edge in one copy. -/
theorem natCard_edgeSet_power_one_eq (J : Pattern R U E) [Finite R] [Finite U] [Finite E]
    (hnl : J.NoLoops) (hse : J.SimpleEdges) : Nat.card (J.power 1).edgeSet = Nat.card E := by
  refine le_antisymm (J.natCard_edgeSet_power_one_le hnl) ?_
  let edge (e : E) : (J.power 1).edgeSet :=
    ⟨s(atCopy (0 : Fin 1) (J.endpt e false), atCopy (0 : Fin 1) (J.endpt e true)),
      J.adj_atCopy_of_noLoops hnl 0 e false⟩
  have hi : Function.Injective (atCopy (R := R) (U := U) (0 : Fin 1)) :=
    fun _ _ h => by simpa only [forgetCopy_atCopy] using congrArg forgetCopy h
  apply Nat.card_le_card_of_injective edge
  intro e f h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact (simpleEdges_iff_pair J).mp hse e f false (hi h₀) (hi h₁)
  · exact (simpleEdges_iff_pair J).mp hse e f true (hi h₀) (hi h₁)

/-- Uniform subdivision and attaching rooted leaves preserve finite trees. -/
theorem anchored_power_one_isTree (J : Pattern R U E) [Finite R] [Finite U] [Finite E]
    (hnl : J.NoLoops) (hse : J.SimpleEdges) (htree : (J.power 1).IsTree) (m : ℕ) :
    ((J.anchored m).power 1).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨J.anchored_power_one_connected hnl htree.connected m, ?_⟩
  have h := (isTree_iff_connected_and_card.mp htree).2
  rw [J.natCard_edgeSet_power_one_eq hnl hse] at h
  rw [(J.anchored m).natCard_edgeSet_power_one_eq (J.anchored_noLoops hnl m)
    (J.anchored_simpleEdges hnl hse m)]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, one_mul, Nat.mul_add, mul_one] at h ⊢
  omega

/-- For odd chain length keep the old colors; even chain length makes all shadow colors agree. -/
def anchoredShadowColor {V : Type*} (m : ℕ) (c : V → Bool) (v : V) : Bool :=
  (m+1).bodd && c v

/-- Explicit coloring on the boundary labels (before inserting any copy index). -/
def anchoredColor (J : Pattern R U E) (m : ℕ) (c : R ⊕ U → Bool) :
    ((R ⊕ U) ⊕ (U ⊕ (E × Fin m))) → Bool
  | .inl (.inl r) => anchoredShadowColor m c (.inl r)
  | .inl (.inr u) => !(anchoredShadowColor m c (.inr u))
  | .inr (.inl u) => anchoredShadowColor m c (.inr u)
  | .inr (.inr (e,i)) => anchoredShadowColor m c (J.endpt e false) ^^ (i.val+1).bodd

@[simp] theorem anchoredColor_shadowVertex (J : Pattern R U E) (m : ℕ) (c : R ⊕ U → Bool)
    (v : R ⊕ U) : J.anchoredColor m c (shadowVertex m E v) = anchoredShadowColor m c v := by
  cases v <;> rfl

theorem anchoredColor_chainVertex (J : Pattern R U E) (m : ℕ) (c : R ⊕ U → Bool)
    (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true)) (e : E) (i : Fin (m+2)) :
    J.anchoredColor m c (J.chainVertex m e i) =
      (anchoredShadowColor m c (J.endpt e false) ^^ i.val.bodd) := by
  rcases position_cases i with rfl | rfl | ⟨k,rfl⟩
  · simp
  · rw [chainVertex_last, anchoredColor_shadowVertex, Fin.val_last, anchoredShadowColor,
      anchoredShadowColor, Bool.eq_not_of_ne (hc e).symm]
    cases (m+1).bodd <;> simp
  · rw [chainVertex_inner]; rfl

/-- Colors are opposite on every tooth and segment, including the first and last segments. -/
theorem anchoredColor_opposite (J : Pattern R U E) (m : ℕ) (c : R ⊕ U → Bool)
    (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true)) (z) :
    J.anchoredColor m c ((J.anchored m).endpt z true) =
      !(J.anchoredColor m c ((J.anchored m).endpt z false)) := by
  rcases z with u | ⟨e,i⟩
  · simp [anchored, anchoredColor]
  · change J.anchoredColor m c (J.chainVertex m e i.succ) =
      !(J.anchoredColor m c (J.chainVertex m e i.castSucc))
    rw [J.anchoredColor_chainVertex m c hc, J.anchoredColor_chainVertex m c hc,
      Fin.val_succ, Fin.val_castSucc, Nat.bodd_succ, Bool.xor_not]

theorem anchoredColor_proper (J : Pattern R U E) (m : ℕ) (c : R ⊕ U → Bool)
    (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true)) (z) :
    J.anchoredColor m c ((J.anchored m).endpt z false) ≠
      J.anchoredColor m c ((J.anchored m).endpt z true) := by
  rw [J.anchoredColor_opposite m c hc]
  exact (Bool.not_ne_self _).symm

/-- Read a coloring of the one-copy graph on the pattern vertices. -/
theorem exists_boolColor_of_one (J : Pattern R U E) (hnl : J.NoLoops)
    (h : (J.power 1).IsBipartite) : ∃ c : R ⊕ U → Bool,
      ∀ e, c (J.endpt e false) ≠ c (J.endpt e true) := by
  obtain ⟨C⟩ := h
  exact ⟨fun v => finTwoEquiv (C (atCopy (0 : Fin 1) v)), fun e =>
    finTwoEquiv.injective.ne (C.valid (J.adj_atCopy_of_noLoops hnl 0 e false))⟩

/-- Color every copy in the same way on the original labels, so that the colors on roots agree. -/
theorem power_isBipartite_of_boolColor (J : Pattern R U E) (c : R ⊕ U → Bool)
    (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true)) (t : ℕ) : (J.power t).IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (c (forgetCopy v))) ?_⟩
  rintro _ _ ⟨_,l,e,b,rfl,rfl⟩
  apply finTwoEquiv.symm.injective.ne
  simp only [forgetCopy_atCopy]
  cases b
  · exact hc e
  · exact (hc e).symm

theorem anchored_power_isBipartite (J : Pattern R U E) (hnl : J.NoLoops)
    (hb : (J.power 1).IsBipartite) (m t : ℕ) : ((J.anchored m).power t).IsBipartite := by
  obtain ⟨c,hc⟩ := J.exists_boolColor_of_one hnl hb
  exact (J.anchored m).power_isBipartite_of_boolColor _ (J.anchoredColor_proper m c hc) t

/-- Next to any incident unroot of the shadow is a segment whose *two* endpoints are unroots. -/
theorem anchored_exists_unroot_edge (J : Pattern R U E) {m : ℕ} (hm : 0 < m)
    {e : E} {b : Bool} {u : U} (hu : J.endpt e b = .inr u) :
    ∃ z x y, (J.anchored m).endpt z false = .inr x ∧ (J.anchored m).endpt z true = .inr y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  cases b
  · refine ⟨.inr (e,0), .inl u, .inr (e,0), ?_, J.chainVertex_inner (m+1) e 0⟩
    change J.chainVertex (m+1) e 0 = _
    simp [hu, shadowVertex]
  · refine ⟨.inr (e,Fin.last (m+1)), .inr (e,Fin.last m), .inl u,
      J.chainVertex_inner (m+1) e (Fin.last m), ?_⟩
    change J.chainVertex (m+1) e (Fin.last (m+2)) = _
    simp [hu, shadowVertex]

/-- A proper Boolean coloring attains both colors on unroots if it has even one unroot-unroot edge. -/
theorem surjective_color_unroots_of_edge (T : Pattern R U E) (c : R ⊕ U → Bool)
    (hc : ∀ e, c (T.endpt e false) ≠ c (T.endpt e true))
    (he : ∃ e x y, T.endpt e false = .inr x ∧ T.endpt e true = .inr y) :
    Function.Surjective (fun u => c (.inr u)) := by
  obtain ⟨e,x,y,hx,hy⟩ := he
  have h := hc e
  rw [hx, hy] at h
  intro b
  by_cases hx' : c (.inr x) = b
  · exact ⟨x,hx'⟩
  · exact ⟨y, (Bool.eq_not_of_ne h.symm).trans (Bool.eq_not_of_ne (Ne.symm hx')).symm⟩

/-- A nonisolated unroot in the one-copy graph supplies the required incident shadow edge. -/
theorem exists_anchored_coloring (J : Pattern R U E) [Nonempty U] (hnl : J.NoLoops)
    (hb : (J.power 1).IsBipartite) (hni : ∀ v, ¬ (J.power 1).IsIsolated v)
    {m : ℕ} (hm : 0 < m) : ∃ χ : ((R ⊕ U) ⊕ (U ⊕ (E × Fin m))) → Bool,
      (∀ z, χ ((J.anchored m).endpt z false) ≠ χ ((J.anchored m).endpt z true)) ∧
      Function.Surjective (fun u => χ (.inr u)) := by
  obtain ⟨c,hc⟩ := J.exists_boolColor_of_one hnl hb
  have hχ := J.anchoredColor_proper m c hc
  refine ⟨J.anchoredColor m c, hχ, (J.anchored m).surjective_color_unroots_of_edge _ hχ ?_⟩
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨_,_,l,e,b,hu,_⟩ := exists_adj_iff_not_isIsolated.mpr (hni (.inr (0,u)))
  apply J.anchored_exists_unroot_edge hm (e := e) (b := b) (u := u)
  have h := congrArg forgetCopy hu.symm
  rw [forgetCopy_atCopy] at h
  exact h

section Caterpillar

variable {n : ℕ} (lab : Fin n ⊕ R ≃ E) (parent : R → Fin (n+1))

/-- A choice-free shadow coloring: parity along the spine, opposite parity at a rooted leaf. -/
def caterpillarColor : R ⊕ Fin (n+1) → Bool :=
  Sum.elim (fun r => !(parent r).val.bodd) (fun i => i.val.bodd)

theorem caterpillarColor_proper (e : E) :
    caterpillarColor parent ((caterpillar lab parent).endpt e false) ≠
      caterpillarColor parent ((caterpillar lab parent).endpt e true) := by
  obtain ⟨k | r,rfl⟩ := lab.surjective e <;> simp [caterpillarColor]

/-- Concrete finite-tree instance, including the unsubdivided case `m = 0`. -/
theorem caterpillar_anchored_power_one_isTree [Finite R] (m : ℕ) :
    (((caterpillar lab parent).anchored m).power 1).IsTree := by
  let : Fintype R := Fintype.ofFinite R
  let : Fintype E := Fintype.ofEquiv _ lab
  exact (caterpillar lab parent).anchored_power_one_isTree (caterpillar_noLoops lab parent)
    (caterpillar_simpleEdges lab parent) (caterpillar_power_one_isTree lab parent) m

/-- Both colors of the explicit formula occur on unroots, not merely somewhere in the tree. -/
theorem caterpillar_anchoredColor_surjective [Nonempty R] {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun u =>
      (caterpillar lab parent).anchoredColor m (caterpillarColor parent) (.inr u)) := by
  let J := caterpillar lab parent
  apply (J.anchored m).surjective_color_unroots_of_edge _
    (J.anchoredColor_proper m _ (caterpillarColor_proper lab parent))
  obtain ⟨r⟩ := ‹Nonempty R›
  apply J.anchored_exists_unroot_edge hm (e := lab (.inr r)) (b := false) (u := parent r)
  simp [J]

/-- Structural and coloring data of the same named anchored caterpillar. No finiteness
assumptions are needed. The color witness is `anchoredColor` applied to `caterpillarColor`. -/
theorem exists_anchored_properties [Nonempty R] {m : ℕ} (hm : 0 < m) :
    let T := (caterpillar lab parent).anchored m
    T.NoLoops ∧ T.SimpleEdges ∧ T.HasInternalEnd ∧
      (∀ t, 0 < t → (T.power t).Connected) ∧ (∀ t, (T.power t).IsBipartite) ∧
      (∀ t, 0 < t → ∀ v, ¬ (T.power t).IsIsolated v) ∧
      ∃ χ : ((R ⊕ Fin (n+1)) ⊕ (Fin (n+1) ⊕ (E × Fin m))) → Bool,
        (∀ z, χ (T.endpt z false) ≠ χ (T.endpt z true)) ∧
        Function.Surjective (fun u => χ (.inr u)) := by
  let J := caterpillar lab parent
  let c := caterpillarColor parent
  have hχ := J.anchoredColor_proper m c (caterpillarColor_proper lab parent)
  have hnl := caterpillar_noLoops lab parent
  have hc := caterpillar_power_one_connected lab parent
  exact ⟨J.anchored_noLoops hnl m, J.anchored_simpleEdges hnl (caterpillar_simpleEdges lab parent) m,
    J.anchored_hasInternalEnd hm, fun _ ht => J.anchored_power_connected hnl hc m ht,
    (J.anchored m).power_isBipartite_of_boolColor _ hχ,
    fun _ ht => J.anchored_power_not_isIsolated hnl hc m ht,
    J.anchoredColor m c, hχ, caterpillar_anchoredColor_surjective lab parent hm⟩

end Caterpillar

end Erdos571.Pattern
