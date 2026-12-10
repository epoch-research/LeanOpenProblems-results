import Submission.AllRatPatterns
import Submission.AnchorLinkSystem
import Submission.WideForcing

/-!
# Wide links for anchored powers

The labels that must be embedded before routing paths form a disjoint union of
anchor stars and isolated naked terminals. Their colors and the orientation of each
shadow edge can be chosen to meet either parity requirement of `CleanSubseq.wide_links`.
-/

namespace Erdos571.Pattern
open SimpleGraph
variable {R U E : Type*} {t : ℕ}

/-- The two orientations of an anchor edge. Naked terminals have no anchor edges. -/
inductive LinkSpoke (R U : Type*) (t : ℕ) : LinkVertex R U t → LinkVertex R U t → Prop
  | out (l : Fin t) (u : U) : LinkSpoke R U t (.inl (.inr u)) (.inr (l, u))
  | back (l : Fin t) (u : U) : LinkSpoke R U t (.inr (l, u)) (.inl (.inr u))

/-- A star at each shared anchor, with one leaf per layer. True terminals are isolated. -/
def linkStars (R U : Type*) (t : ℕ) : SimpleGraph (LinkVertex R U t) where
  Adj := LinkSpoke R U t
  symm := ⟨by rintro _ _ (⟨l, u⟩ | ⟨l, u⟩); exacts [.back l u, .out l u]⟩
  loopless := ⟨fun _ h => nomatch h⟩

/-- Every spoke is a bridge: deleting it isolates its layer vertex. -/
theorem linkStars_isAcyclic (R U : Type*) (t : ℕ) : (linkStars R U t).IsAcyclic := by
  have bridge (l : Fin t) (u : U) : (linkStars R U t).IsBridge s(.inl (.inr u), .inr (l, u)) := by
    apply not_reachable_of_neighborSet_right_eq_empty Sum.inl_ne_inr
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨he, hn⟩ := deleteEdges_adj.mp hz
    cases he
    exact hn (Set.mem_singleton_iff.mpr Sym2.eq_swap)
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro _ _ (⟨l, u⟩ | ⟨l, u⟩)
  · exact bridge l u
  · rw [Sym2.eq_swap]; exact bridge l u

/-- Give shadow copies their original color and shared anchors its complement. -/
def linkStarColor (c : R ⊕ U → Bool) : LinkVertex R U t → Bool
  | .inl (.inl r) => c (.inl r)
  | .inl (.inr u) => !(c (.inr u))
  | .inr (_, u) => c (.inr u)

theorem linkStarColor_proper (c : R ⊕ U → Bool) {x y : LinkVertex R U t}
    (h : (linkStars R U t).Adj x y) : linkStarColor c x ≠ linkStarColor c y := by
  cases h with
  | out l u => exact Bool.not_ne_self _
  | back l u => exact (Bool.not_ne_self _).symm

@[simp] theorem linkStarColor_shadow (c : R ⊕ U → Bool) (l : Fin t) (v : R ⊕ U) :
    linkStarColor c (linkShadow l v) = c v := by cases v <;> rfl

/-- If the two ends must have the same color, use the constant-true shadow coloring.
Otherwise orient every edge of the properly colored shadow from false to true. The
orientation depends on the edge, not its layer, including for links to naked terminals. -/
theorem exists_wideLayout (J : Pattern R U E) (c : R ⊕ U → Bool)
    (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true)) (t : ℕ) (sourceColor : Bool) :
    ∃ (col : LinkVertex R U t → Bool) (o : E → Bool),
      (∀ ⦃x y⦄, (linkStars R U t).Adj x y → col x ≠ col y) ∧
      (∀ a : Fin t × E, col (J.linkEnd a (o a.2)) = sourceColor) ∧
      (∀ a : Fin t × E, col (J.linkEnd a (!(o a.2))) = true) := by
  cases sourceColor
  · let o (e : E) := c (J.endpt e false)
    have h (e : E) : c (J.endpt e (o e)) = false ∧ c (J.endpt e (!(o e))) = true := by
      have := hc e
      cases hf : c (J.endpt e false) <;> cases ht : c (J.endpt e true) <;> simp_all [o]
    exact ⟨linkStarColor c, o, fun {_ _} => linkStarColor_proper c,
      fun a => (linkStarColor_shadow ..).trans (h a.2).1,
      fun a => (linkStarColor_shadow ..).trans (h a.2).2⟩
  · exact ⟨linkStarColor (fun _ => true), fun _ => false, fun {_ _} => linkStarColor_proper _,
      fun _ => linkStarColor_shadow .., fun _ => linkStarColor_shadow ..⟩

end Erdos571.Pattern

namespace Erdos571.SP.CleanSubseq
open Filter SimpleGraph
variable {S : HostSeq} {j k : ℕ}

/-- Regard a clean diagonal as a clean family at *every* index of its own host sequence. -/
private def onStep (P : CleanSubseq S j) : CleanSubseq P.step.out j where
  σ := id
  strict := strictMono_id
  A := P.A
  C := P.C
  C_pos := P.C_pos
  P := P.P
  mass := P.mass
  clean := P.clean
  rich := P.rich

/-- `wide_links` with only eventual positivity of the orders. Thin the existing
clean family by a *shift*, so the conclusion still holds eventually on the original
clean diagonal, not just on an unspecified further subsequence. -/
theorem wide_links_of_eventually_pos {W E : Type*} [Finite W] [Finite E] (P : CleanSubseq S j)
    (hb : S.Bounded) (hn : ∀ᶠ i in atTop, 0 < S.n i) (hD : Tendsto S.D atTop atTop)
    (hj : 2 ≤ j) (hjk : 2*j ≤ k)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (src dst : E → W) (hne : ∀ e, src e ≠ dst e)
    (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hs : ∀ e, col (src e) = (if Even (k-2*j) then true else false)) (hd : ∀ e, col (dst e) = true) :
    ∀ᶠ i in atTop, ∃ g : W ↪ Fin (S.n (P.σ i)),
      (∀ ⦃u v⦄, F.Adj u v → (S.G (P.σ i)).Adj (g u) (g v)) ∧
      Nonempty (LinkSystem (S.G (P.σ i)) g src dst k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (P.strict.tendsto_atTop.eventually hn)
  let Q := P.thin (fun i => i + N) (fun _ _ h => Nat.add_lt_add_right h N)
  have hpos : ∀ i, 0 < Q.step.out.n i := fun i => hN (i+N) (Nat.le_add_left N i)
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact (onStep Q).wide_links (Q.step.bounded hb) hpos (Q.step.tendsto_D hD) hj hjk F hF
    src dst hne col hc hs hd

end Erdos571.SP.CleanSubseq

namespace Erdos571.Pattern
open SimpleGraph Filter Finset
variable {R U E : Type*} {S : HostSeq} {j : ℕ}

/-- The generic forcing theorem now gives the actual anchored power, at all sufficiently
late stages of the given clean diagonal. Properness of the endpoint coloring implies
looplessness; parallel edge labels cause no difficulty. No all-stage positivity or
density assumption on the original host is needed here. -/
theorem anchoredPower_eventually_wide [Finite R] [Finite U] [Finite E]
    (J : Pattern R U E) (c : R ⊕ U → Bool) (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true))
    (m t : ℕ) (P : SP.CleanSubseq S j) (hb : S.Bounded) (hn : ∀ᶠ i in atTop, 0 < S.n i)
    (hD : Tendsto S.D atTop atTop) (hj : 2 ≤ j) (hwide : 2*j ≤ m+1) :
    ∀ᶠ s in atTop, 0 < S.n (P.σ s) ∧ (J.anchored m).power t ⊑ S.G (P.σ s) := by
  classical
  obtain ⟨col, o, hcol, hs, hd⟩ := J.exists_wideLayout c hc t (if Even (m+1-2*j) then true else false)
  have hno : J.NoLoops := fun e h => hc e (congrArg c h)
  have hw := P.wide_links_of_eventually_pos hb hn hD hj hwide (linkStars R U t) (linkStars_isAcyclic ..)
    (fun a : Fin t × E => J.linkEnd a (o a.2)) (fun a => J.linkEnd a (!(o a.2)))
    (fun a => J.linkEnd_ne hno a (o a.2)) col hcol hs hd
  filter_upwards [P.strict.tendsto_atTop.eventually hn, hw] with s hp ⟨g, hg, ⟨L⟩⟩
  exact ⟨hp, J.anchoredPower_of_orientedLinkSystem g (fun l u => hg (.out l u)) (fun a => o a.2) L⟩

/-- In particular, there is a copy at a positive-order index of the original sequence. -/
theorem exists_anchoredPower_wide [Finite R] [Finite U] [Finite E]
    (J : Pattern R U E) (c : R ⊕ U → Bool) (hc : ∀ e, c (J.endpt e false) ≠ c (J.endpt e true))
    (m t : ℕ) (P : SP.CleanSubseq S j) (hb : S.Bounded) (hn : ∀ᶠ i in atTop, 0 < S.n i)
    (hD : Tendsto S.D atTop atTop) (hj : 2 ≤ j) (hwide : 2*j ≤ m+1) :
    ∃ i, 0 < S.n i ∧ (J.anchored m).power t ⊑ S.G i := by
  obtain ⟨s, hpos, hcopy⟩ := (J.anchoredPower_eventually_wide c hc m t P hb hn hD hj hwide).exists
  exact ⟨P.σ s, hpos, hcopy⟩

/-- Pull a two-coloring of one copy back to the endpoint type of a loopless pattern. -/
theorem exists_endColor_of_power_one (J : Pattern R U E) (hno : J.NoLoops)
    (hbip : (J.power 1).IsBipartite) :
    ∃ c : R ⊕ U → Bool, ∀ e, c (J.endpt e false) ≠ c (J.endpt e true) := by
  obtain ⟨d⟩ := hbip
  exact ⟨fun x => finTwoEquiv (d (atCopy (0 : Fin 1) x)), fun e eq =>
    d.valid (J.adj_atCopy_of_noLoops hno 0 e false) (finTwoEquiv.injective eq)⟩

/-- Wide forcing for the named arithmetic caterpillar. Only activity and shorter
inactivity on this host, not persistence on all refinements, are needed. -/
theorem ratCaterpillar_wide_of_active {n e : ℕ} (hne : n+1 ≤ e) (m t : ℕ)
    (hb : S.Bounded) (hn : ∀ᶠ i in atTop, 0 < S.n i) (hD : Tendsto S.D atTop atTop)
    (hj : 2 ≤ j) (ha : S.Active j) (hi : ∀ l ∈ Ico 2 j, S.Inactive l) (hwide : 2*j ≤ m+1) :
    ∃ i, 0 < S.n i ∧ ((ratCaterpillar hne).anchored m).power t ⊑ S.G i := by
  obtain ⟨_, _, _, hno, _, hbip, _⟩ := ratCaterpillar_properties hne
  obtain ⟨c, hc⟩ := (ratCaterpillar hne).exists_endColor_of_power_one hno (hbip 1)
  obtain ⟨P⟩ := SP.exists_clean_subseq hb ha hi
  exact (ratCaterpillar hne).exists_anchoredPower_wide c hc m t P hb hn hD hj hwide

/-- The full, definitionally expanded `SequenceReduction.WideCase` interface. This
module needs no import of the outer reduction: `exact Pattern.ratCaterpillar_wideCase`
supplies its wide input. The degree growth exponent and positivity of the target
sizes need not be used in this branch. -/
theorem ratCaterpillar_wideCase (n e : ℕ) (hne : n+1 ≤ e) (m : ℕ) (_hm : 0 < m)
    (t : ℕ) (_ht : 0 < t) (S : HostSeq) (hb : S.Bounded) (hd : S.Dense)
    (_hg : S.Grows ((e : ℝ) / (((m+1 : ℕ) : ℝ) * e + ((n+1 : ℕ) : ℝ))))
    (hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop) (j : ℕ) (hj : j ∈ Icc 2 (m+1))
    (hpersistent : ∀ F : S.Ref, F.out.Active j ∧ ∀ l ∈ Ico 2 j, F.out.Inactive l) (hwide : 2*j ≤ m+1) :
    ∃ i, ((ratCaterpillar hne).anchored m).power t ⊑ S.G i := by
  obtain ⟨ha, hi⟩ := hpersistent (HostSeq.Ref.id S hd)
  obtain ⟨i, _, hcopy⟩ := ratCaterpillar_wide_of_active hne m t hb (hn.eventually_gt_atTop 0) hD
    (mem_Icc.mp hj).1 ha hi hwide
  exact ⟨i, hcopy⟩

end Erdos571.Pattern
