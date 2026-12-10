import Submission.AllRatPatterns

/-!
# Densifying a two-colored rooted pattern

Add two roots, labeled by their colors. Each unroot gets one new edge, to the
new root of the opposite color. A power still has just these two new vertices:
all copies share the roots. Thus a copy of the old power can be extended using
two unused host vertices adjacent to the appropriate whole color classes.
-/

namespace Erdos571.Pattern

open SimpleGraph

variable {R U E V : Type*}

/-- A Boolean coloring separates the two ends of each named edge. -/
def ProperColor (T : Pattern R U E) (χ : R ⊕ U → Bool) : Prop :=
  ∀ e, χ (T.endpt e false) ≠ χ (T.endpt e true)

/-- Include the old vertices, either of a pattern (`A = U`) or of a power
(`A = Fin t × U`). The two missing vertices are the new roots. -/
def densifyOldVertex {A : Type*} : R ⊕ A ↪ (R ⊕ Bool) ⊕ A :=
  ⟨Sum.map Sum.inl id, Sum.inl_injective.sumMap Function.injective_id⟩

@[simp] theorem densifyOldVertex_inl {A : Type*} (r : R) :
    densifyOldVertex (.inl r : R ⊕ A) = .inl (.inl r) := rfl

@[simp] theorem densifyOldVertex_inr {A : Type*} (u : A) :
    densifyOldVertex (.inr u : R ⊕ A) = .inr u := rfl

@[simp] theorem densifyOldVertex_ne_new {A : Type*} (v : R ⊕ A) (c : Bool) :
    densifyOldVertex v ≠ .inl (.inr c) := by cases v <;> simp

@[simp] theorem atCopy_densifyOldVertex {L : Type*} (l : L) (v : R ⊕ U) :
    atCopy l (densifyOldVertex v) = densifyOldVertex (atCopy l v) := by cases v <;> rfl

/-- Old labels are included on the left. The fresh label for `u` goes from `u`
to the root labeled `!(χ (.inr u))`. -/
def densify (T : Pattern R U E) (χ : R ⊕ U → Bool) : Pattern (R ⊕ Bool) U (E ⊕ U) where
  endpt z j := match z with
    | .inl e => densifyOldVertex (T.endpt e j)
    | .inr u => if j then .inl (.inr (!(χ (.inr u)))) else .inr u

variable (T : Pattern R U E) (χ : R ⊕ U → Bool)

@[simp] theorem densify_endpt_old (e : E) (j : Bool) :
    (T.densify χ).endpt (.inl e) j = densifyOldVertex (T.endpt e j) := rfl

@[simp] theorem densify_endpt_new_false (u : U) :
    (T.densify χ).endpt (.inr u) false = .inr u := rfl

@[simp] theorem densify_endpt_new_true (u : U) :
    (T.densify χ).endpt (.inr u) true = .inl (.inr (!(χ (.inr u)))) := rfl

/-- Extend the old coloring by reading the color label on each new root. -/
def densifyColor (_T : Pattern R U E) (χ : R ⊕ U → Bool) : (R ⊕ Bool) ⊕ U → Bool
  | .inl (.inl r) => χ (.inl r)
  | .inl (.inr c) => c
  | .inr u => χ (.inr u)

@[simp] theorem densifyColor_old (v : R ⊕ U) :
    T.densifyColor χ (densifyOldVertex v) = χ v := by cases v <;> rfl

@[simp] theorem densifyColor_new (c : Bool) : T.densifyColor χ (.inl (.inr c)) = c := rfl

@[simp] theorem densifyColor_unroot (u : U) : T.densifyColor χ (.inr u) = χ (.inr u) := rfl

theorem densifyColor_proper (hχ : T.ProperColor χ) : (T.densify χ).ProperColor (T.densifyColor χ) := by
  rintro (e | u)
  · simpa using hχ e
  · simp

/-- In particular, having both colors represented among the unroots is unchanged. -/
@[simp] theorem densifyColor_surjective_unroots_iff :
    Function.Surjective (fun u : U => T.densifyColor χ (.inr u)) ↔
      Function.Surjective (fun u : U => χ (.inr u)) := Iff.rfl

theorem densify_hasInternalEnd (h : T.HasInternalEnd) : (T.densify χ).HasInternalEnd := by
  rintro (e | u)
  · obtain ⟨j, u, hu⟩ := h e
    exact ⟨j, u, by simp [hu]⟩
  · exact ⟨false, u, rfl⟩

theorem densify_noLoops (h : T.NoLoops) : (T.densify χ).NoLoops := by
  rintro (e | u)
  · exact densifyOldVertex.injective.ne (h e)
  · exact Sum.inr_ne_inl

theorem densify_simpleEdges (h : T.SimpleEdges) : (T.densify χ).SimpleEdges := by
  intro o
  let D := (T.densify χ).flip o
  have old (e : E) (j : Bool) : D.endpt (.inl e) j =
      densifyOldVertex ((T.flip (fun f => o (.inl f))).endpt e j) := by
    cases ho : o (.inl e) <;> simp [D, flip, ho]
  have mixed (e : E) (u : U) : D.endpt (.inl e) ≠ D.endpt (.inr u) := by
    intro he
    have eq := (old e _).symm.trans (congrFun he (!(o (.inr u))))
    have fresh : D.endpt (.inr u) (!(o (.inr u))) = .inl (.inr (!(χ (.inr u)))) := by
      cases ho : o (.inr u) <;> simp [D, flip, ho]
    exact densifyOldVertex_ne_new _ _ (eq.trans fresh)
  rintro (e | u) (f | v) he
  · apply congrArg Sum.inl
    apply h (fun f => o (.inl f))
    funext j
    exact densifyOldVertex.injective ((old e j).symm.trans ((congrFun he j).trans (old f j)))
  · exact False.elim (mixed e v he)
  · exact False.elim (mixed f u he.symm)
  · apply congrArg Sum.inr
    have eq := congrFun he (o (.inr u))
    cases ho : o (.inr u) <;> cases ho' : o (.inr v) <;>
      simp [flip, ho, ho'] at eq <;> assumption

@[simp] theorem densify_incident_old (S : Finset U) (e : E) :
    (T.densify χ).Incident S (.inl e) ↔ T.Incident S e := by
  have eq (v : R ⊕ U) (u : U) : densifyOldVertex v = .inr u ↔ v = .inr u := by
    cases v <;> simp
  simp only [Incident, densify_endpt_old, eq]

@[simp] theorem densify_incident_new (S : Finset U) (u : U) :
    (T.densify χ).Incident S (.inr u) ↔ u ∈ S := by
  constructor
  · rintro ⟨j, v, hv, he⟩
    cases j <;> simp_all
  · exact fun hu => ⟨false, u, hu, rfl⟩

/-- Precisely one new incident edge for each unroot in `S`. -/
theorem natCard_densify_incident [Finite U] [Finite E] (S : Finset U) :
    Nat.card {z // (T.densify χ).Incident S z} = Nat.card {e // T.Incident S e} + S.card := by
  rw [Nat.card_congr (Equiv.subtypeSum (p := (T.densify χ).Incident S)), Nat.card_sum]
  simp only [densify_incident_old, densify_incident_new]
  congr 1
  change Nat.card ↥S = S.card
  simp [Nat.card_eq_fintype_card]

theorem densify_balanced [Fintype U] [Fintype E] (h : T.Balanced) : (T.densify χ).Balanced := by
  intro S
  rw [Fintype.card_sum, T.natCard_densify_incident, Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add_right (h S) _

/-- Read an old color on a power vertex by dropping the copy index. -/
def powerColor {L : Type*} (χ : R ⊕ U → Bool) : R ⊕ (L × U) → Bool :=
  χ ∘ Sum.map id Prod.snd

@[simp] theorem powerColor_atCopy {L : Type*} (l : L) (v : R ⊕ U) :
    powerColor χ (atCopy l v) = χ v := by cases v <;> rfl

/-- Each edge of any power crosses the lifted coloring. -/
theorem ProperColor.powerColor_ne {T : Pattern R U E} {χ : R ⊕ U → Bool} (hχ : T.ProperColor χ)
    {t : ℕ} {v w} (hw : (T.power t).Adj v w) : powerColor χ v ≠ powerColor χ w := by
  obtain ⟨_, l, e, j, rfl, rfl⟩ := hw
  simp only [powerColor_atCopy]
  cases j
  · exact hχ e
  · exact (hχ e).symm

theorem densify_power_isBipartite (hχ : T.ProperColor χ) (t : ℕ) :
    ((T.densify χ).power t).IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (powerColor (T.densifyColor χ) v)) ?_⟩
  exact fun h => finTwoEquiv.symm.injective.ne ((T.densifyColor_proper χ hχ).powerColor_ne h)

/-- Every old edge of the power is kept, with exactly the old vertex labels. -/
def densifyOldPowerCopy (t : ℕ) : Copy (T.power t) ((T.densify χ).power t) where
  toHom := {
    toFun := densifyOldVertex
    map_rel' := by
      rintro _ _ ⟨hn, l, e, j, rfl, rfl⟩
      exact ⟨densifyOldVertex.injective.ne hn, l, .inl e, j, by simp, by simp⟩ }
  injective' := densifyOldVertex.injective

/-- The new adjacency in each copy does not require a no-loops assumption on the old pattern. -/
theorem densify_new_adj {t : ℕ} (l : Fin t) (u : U) : ((T.densify χ).power t).Adj
    (.inr (l,u)) (.inl (.inr (!(χ (.inr u))))) :=
  ⟨Sum.inr_ne_inl, l, .inr u, false, rfl, rfl⟩

/-- The old connected graph is extended by two nonisolated roots. -/
theorem densify_power_connected_of_connected {t : ℕ} (hc : (T.power t).Connected) (ht : 0 < t)
    (hboth : Function.Surjective (fun u : U => χ (.inr u))) : ((T.densify χ).power t).Connected := by
  obtain ⟨v⟩ := hc.nonempty
  let i := T.densifyOldPowerCopy χ t
  apply ((T.densify χ).power t).connected_iff_exists_forall_reachable.mpr
  refine ⟨i v, ?_⟩
  have old (w : R ⊕ (Fin t × U)) := (hc v w).map i.toHom
  rintro ((r | c) | ⟨l, u⟩)
  · exact old (.inl r)
  · obtain ⟨u, hu⟩ := hboth (!c)
    change χ (.inr u) = !c at hu
    let l : Fin t := ⟨0, ht⟩
    have hn := (T.densify_new_adj χ l u).reachable
    rw [hu, Bool.not_not] at hn
    exact (old (.inr (l, u))).trans hn
  · exact old (.inr (l, u))

theorem densify_power_connected [Nonempty R] (hc : (T.power 1).Connected)
    (hboth : Function.Surjective (fun u : U => χ (.inr u))) {t : ℕ} (ht : 0 < t) :
    ((T.densify χ).power t).Connected :=
  T.densify_power_connected_of_connected χ (T.power_connected_of_one hc ht) ht hboth

theorem densify_power_not_isIsolated [Nonempty R] (hc : (T.power 1).Connected)
    (hboth : Function.Surjective (fun u : U => χ (.inr u))) {t : ℕ} (ht : 0 < t) (v) :
    ¬ ((T.densify χ).power t).IsIsolated v := by
  let : Nontrivial ((R ⊕ Bool) ⊕ (Fin t × U)) :=
    ⟨.inl (.inr false), .inl (.inr true), by simp⟩
  exact (T.densify_power_connected χ hc hboth ht).preconnected.not_isIsolated v

section Extension

variable {t : ℕ} {G : SimpleGraph V}

/-- Regroup the vertices as the old vertex type plus the two fresh roots. -/
private def oldSumNew {A : Type*} : (R ⊕ Bool) ⊕ A ≃ (R ⊕ A) ⊕ Bool :=
  ((Equiv.sumAssoc R Bool A).trans ((Equiv.refl R).sumCongr (Equiv.sumComm Bool A))).trans
    (Equiv.sumAssoc R A Bool).symm

private def place {A : Type*} (f : R ⊕ A → V) (p : Bool → V) : (R ⊕ Bool) ⊕ A → V :=
  (Sum.elim f p) ∘ oldSumNew

@[simp] private theorem place_old {A : Type*} (f : R ⊕ A → V) (p : Bool → V) (v : R ⊕ A) :
    place f p (densifyOldVertex v) = f v := by cases v <;> rfl

/-- **Explicit colored extension.** Keep the given old copy `f`, and send the two new roots
according to `p`. Only adjacency to the appropriate unroots is needed: no adjacency between
the two new host vertices, inducedness, or even connectivity of the old power is required. -/
def densifyPowerCopy (f : Copy (T.power t) G) (p : Bool ↪ V)
    (havoid : ∀ v c, f v ≠ p c)
    (hadj : ∀ l u, G.Adj (f (.inr (l, u))) (p (!(χ (.inr u))))) :
    Copy ((T.densify χ).power t) G where
  toHom := {
    toFun := place f p
    map_rel' := by
      rintro _ _ ⟨hn, l, e | u, j, rfl, rfl⟩
      · simp only [densify_endpt_old, atCopy_densifyOldVertex, place_old] at hn ⊢
        exact f.toHom.map_adj ⟨fun he => hn (congrArg densifyOldVertex he), l, e, j, rfl, rfl⟩
      · cases j
        · exact hadj l u
        · exact (hadj l u).symm }
  injective' := (f.injective.sumElim p.injective havoid).comp oldSumNew.injective

@[simp] theorem densifyPowerCopy_old (f : Copy (T.power t) G) (p : Bool ↪ V) (havoid hadj) (v) :
    T.densifyPowerCopy χ f p havoid hadj (densifyOldVertex v) = f v := place_old _ _ _

@[simp] theorem densifyPowerCopy_new (f : Copy (T.power t) G) (p : Bool ↪ V) (havoid hadj) (c) :
    T.densifyPowerCopy χ f p havoid hadj (.inl (.inr c)) = p c := rfl

/-- Agreement of two Boolean colorings propagates along a walk: both colors change at each step. -/
theorem boolColoring_eq_iff_of_reachable {H : SimpleGraph V} (c d : H.Coloring Bool)
    {v w : V} (h : H.Reachable v w) : c v = d v ↔ c w = d w := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => rfl
  | cons he _ ih =>
    apply Iff.trans _ ih
    rw [Bool.eq_not_of_ne (c.valid he), Bool.eq_not_of_ne (d.valid he), Bool.not_inj_iff]

/-- Two proper Boolean colorings of a connected graph either agree everywhere or are
opposite everywhere, including when the graph is a singleton. -/
theorem boolColoring_eq_or_not_of_connected {H : SimpleGraph V} (hc : H.Connected)
    (c d : H.Coloring Bool) : (∀ v, c v = d v) ∨ (∀ v, c v = !(d v)) := by
  obtain ⟨v⟩ := hc.nonempty
  by_cases hv : c v = d v
  · exact Or.inl fun w => (boolColoring_eq_iff_of_reachable c d (hc v w)).mp hv
  · exact Or.inr fun w => Bool.eq_not_of_ne
      (fun hw => hv ((boolColoring_eq_iff_of_reachable c d (hc v w)).mpr hw))

/-- A host side coloring `d` need not come with a chosen alignment to the pattern coloring.
Connectedness chooses one alignment for the *entire* old copy. The extension agrees with
that very copy on every old vertex; the only choice is whether to swap the two new roots. -/
theorem exists_densifyPowerCopy_of_coloring (hχ : T.ProperColor χ) (hc : (T.power t).Connected)
    (f : Copy (T.power t) G) (p : Bool ↪ V) (d : (T.power t).Coloring Bool)
    (havoid : ∀ v c, f v ≠ p c)
    (hadj : ∀ l u, G.Adj (f (.inr (l, u))) (p (!(d (.inr (l, u)))))) :
    ∃ F : Copy ((T.densify χ).power t) G,
      (∀ v, F (densifyOldVertex v) = f v) ∧
        ((∀ c, F (.inl (.inr c)) = p c) ∨ (∀ c, F (.inl (.inr c)) = p (!c))) := by
  let c : (T.power t).Coloring Bool := Coloring.mk (powerColor χ) (fun he => hχ.powerColor_ne he)
  have read (l : Fin t) (u : U) : c (.inr (l, u)) = χ (.inr u) := rfl
  rcases boolColoring_eq_or_not_of_connected hc d c with he | he
  · have ha (l : Fin t) (u : U) : G.Adj (f (.inr (l, u))) (p (!(χ (.inr u)))) := by
      simpa only [he, read] using hadj l u
    exact ⟨T.densifyPowerCopy χ f p havoid ha, fun v => T.densifyPowerCopy_old ..,
      .inl fun _ => rfl⟩
  · let p' := Equiv.boolNot.toEmbedding.trans p
    have ha (l : Fin t) (u : U) : G.Adj (f (.inr (l, u))) (p' (!(χ (.inr u)))) := by
      change G.Adj _ (p (!!(χ (.inr u))))
      simpa only [he, read] using hadj l u
    exact ⟨T.densifyPowerCopy χ f p' (fun v c' => havoid v (!c')) ha,
      fun v => T.densifyPowerCopy_old .., .inr fun _ => rfl⟩

/-- `false` picks `a`, `true` picks `b`. -/
private def twoCenters (a b : V) (hab : a ≠ b) : Bool ↪ V where
  toFun c := if c then b else a
  inj' := by rintro (_ | _) (_ | _) he <;> simp_all

/-- Auxiliary form allowing the alternating old graph `K` and the final host `G` to differ. -/
private theorem densify_from_sides (hχ : T.ProperColor χ) (hc : (T.power t).Connected)
    {K : SimpleGraph V} {X Y : Set V} (hKG : K ≤ G) (hK : K.IsBipartiteWith X Y)
    (f : Copy (T.power t) K) {a b : V} (hab : a ≠ b) (hf : ∀ v, f v ≠ a ∧ f v ≠ b)
    (hside : ∀ v, (f v ∈ X ∧ G.Adj a (f v)) ∨ (f v ∈ Y ∧ G.Adj b (f v))) :
    (T.densify χ).power t ⊑ G := by
  classical
  let old := (Copy.ofLE K G hKG).comp f
  let p := twoCenters a b hab
  let d : (T.power t).Coloring Bool := Coloring.mk (fun v => decide (f v ∈ X)) (by
    intro v w he
    have hstep : K.Adj (f v) (f w) := f.toHom.map_adj he
    rcases hK.mem_of_adj hstep with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simp [hv, Set.disjoint_right.mp hK.disjoint hw]
    · simp [hw, Set.disjoint_right.mp hK.disjoint hv])
  have avoid (v) (c : Bool) : old v ≠ p c := by
    cases c
    · exact (hf v).1
    · exact (hf v).2
  have adj (l : Fin t) (u : U) : G.Adj (old (.inr (l, u))) (p (!(d (.inr (l, u))))) := by
    let v : R ⊕ (Fin t × U) := .inr (l, u)
    change G.Adj (f v) (if !decide (f v ∈ X) then b else a)
    rcases hside v with ⟨hv, ha⟩ | ⟨hv, hb⟩
    · simpa [hv] using ha.symm
    · simpa [Set.disjoint_right.mp hK.disjoint hv] using hb.symm
  obtain ⟨F, _, _⟩ := T.exists_densifyPowerCopy_of_coloring χ hχ hc old p d avoid adj
  exact ⟨F⟩

/-- Extend a particular old copy alternating between two disjoint sets. The assumption
`hland` says that even isolated vertices of this copy land in their union. -/
theorem densify_power_isContained_of_copy_between (hχ : T.ProperColor χ) (hc : (T.power t).Connected)
    (X Y : Set V) (a b : V) (hab : a ≠ b) (hXY : Disjoint X Y)
    (ha : a ∉ X ∪ Y) (hb : b ∉ X ∪ Y) (hAX : ∀ x ∈ X, G.Adj a x) (hBY : ∀ y ∈ Y, G.Adj b y)
    (f : Copy (T.power t) (G.between X Y)) (hland : ∀ v, f v ∈ X ∪ Y) :
    (T.densify χ).power t ⊑ G := by
  apply T.densify_from_sides χ hχ hc between_le (between_isBipartiteWith hXY) f hab
  · intro v
    exact ⟨fun he => ha (he ▸ hland v), fun he => hb (he ▸ hland v)⟩
  · intro v
    rcases hland v with hx | hy
    · exact .inl ⟨hx, hAX _ hx⟩
    · exact .inr ⟨hy, hBY _ hy⟩

/-- For the between graph *on* `X ∪ Y`, landing in the union is automatic, even if
the old power is a singleton. No finiteness assumptions are needed. -/
theorem densify_power_isContained_of_induce_between (hχ : T.ProperColor χ) (hc : (T.power t).Connected)
    (X Y : Set V) (a b : V) (hab : a ≠ b) (hXY : Disjoint X Y)
    (ha : a ∉ X ∪ Y) (hb : b ∉ X ∪ Y) (hAX : ∀ x ∈ X, G.Adj a x) (hBY : ∀ y ∈ Y, G.Adj b y) :
    T.power t ⊑ (G.between X Y).induce (X ∪ Y) → (T.densify χ).power t ⊑ G := by
  rintro ⟨f⟩
  exact T.densify_power_isContained_of_copy_between χ hχ hc X Y a b hab hXY ha hb hAX hBY
    ((Copy.induce _ _).comp f) (fun v => (f v).property)

/-- **Finite between-set API.** To extend a copy, it suffices to find it in the graph of
host edges crossing `X × Y`. No coloring or orientation of the copy needs to be supplied.
Mathlib's `between` keeps all ambient vertices (including isolates outside `X ∪ Y`);
nontriviality and connectedness guarantee that every old vertex lies on a crossing edge. -/
theorem densify_power_isContained_of_between (hχ : T.ProperColor χ) (hc : (T.power t).Connected)
    [Nontrivial (R ⊕ (Fin t × U))] (X Y : Finset V) (a b : V) (hab : a ≠ b) (hXY : Disjoint X Y)
    (haX : a ∉ X) (haY : a ∉ Y) (hbX : b ∉ X) (hbY : b ∉ Y)
    (hAX : ∀ x ∈ X, G.Adj a x) (hBY : ∀ y ∈ Y, G.Adj b y) :
    T.power t ⊑ G.between (↑X) (↑Y) → (T.densify χ).power t ⊑ G := by
  rintro ⟨f⟩
  apply T.densify_power_isContained_of_copy_between χ hχ hc X Y a b hab
    (Finset.disjoint_coe.mpr hXY) (fun h => Or.elim h haX haY) (fun h => Or.elim h hbX hbY) hAX hBY f
  intro v
  obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
  rcases (f.toHom.map_adj hw).2 with ⟨hx, _⟩ | ⟨hy, _⟩
  · exact .inl hx
  · exact .inr hy

/-- The finite between-set criterion for a positive power, using just the usual
one-copy connectivity and unroot-color hypotheses instead of a `Nontrivial` instance. -/
theorem densify_power_isContained_of_between_pos [Nonempty R] (hχ : T.ProperColor χ)
    (hc : (T.power 1).Connected) (hboth : Function.Surjective (fun u : U => χ (.inr u))) (ht : 0 < t)
    (X Y : Finset V) (a b : V) (hab : a ≠ b) (hXY : Disjoint X Y)
    (haX : a ∉ X) (haY : a ∉ Y) (hbX : b ∉ X) (hbY : b ∉ Y)
    (hAX : ∀ x ∈ X, G.Adj a x) (hBY : ∀ y ∈ Y, G.Adj b y) :
    T.power t ⊑ G.between (↑X) (↑Y) → (T.densify χ).power t ⊑ G := by
  let : Nontrivial (R ⊕ (Fin t × U)) := by
    obtain ⟨r⟩ := ‹Nonempty R›
    obtain ⟨u, _⟩ := hboth false
    exact ⟨.inl r, .inr (⟨0, ht⟩, u), Sum.inl_ne_inr⟩
  exact T.densify_power_isContained_of_between χ hχ (T.power_connected_of_one hc ht)
    X Y a b hab hXY haX haY hbX hbY hAX hBY

/-- In a bipartite host take *any* subset of the union of the two neighborhoods, as long
as it avoids the two centers. Every edge of its induced graph automatically alternates
between the two neighborhoods, since `a` and `b` lie on opposite sides. -/
theorem densify_power_isContained_of_induce_subset_neighbors (hχ : T.ProperColor χ)
    (hc : (T.power t).Connected) {L M : Set V} (hG : G.IsBipartiteWith L M)
    (a b : V) (ha : a ∈ L) (hb : b ∈ M) (W : Set V) (haW : a ∉ W) (hbW : b ∉ W)
    (hW : W ⊆ G.neighborSet a ∪ G.neighborSet b) :
    T.power t ⊑ G.induce W → (T.densify χ).power t ⊑ G := by
  have hab : a ≠ b := fun he => Set.disjoint_left.mp hG.disjoint (he ▸ ha) hb
  rintro ⟨f⟩
  let old := (Copy.induce G W).comp f
  have land (v) : old v ∈ W := (f v).property
  apply T.densify_from_sides χ hχ hc le_rfl hG.symm old hab
  · intro v
    exact ⟨fun he => haW (he ▸ land v), fun he => hbW (he ▸ land v)⟩
  · intro v
    rcases hW (land v) with hv | hv
    · exact .inl ⟨hG.mem_of_mem_adj ha hv, hv⟩
    · exact .inr ⟨hG.symm.mem_of_mem_adj hb hv, hv⟩

/-- **Induced-neighborhood extension.** The two opposite-side vertices need not be adjacent. -/
theorem densify_power_isContained_of_induce_neighbors (hχ : T.ProperColor χ)
    (hc : (T.power t).Connected) {L M : Set V} (hG : G.IsBipartiteWith L M)
    (a b : V) (ha : a ∈ L) (hb : b ∈ M) :
    T.power t ⊑ G.induce ((G.neighborSet a ∪ G.neighborSet b) \ {a, b}) →
      (T.densify χ).power t ⊑ G :=
  T.densify_power_isContained_of_induce_subset_neighbors χ hχ hc hG a b ha hb _
    (by simp) (by simp) (fun _ h => h.1)

/-- Adjacent vertices in a bipartite graph are on opposite sides: in this case callers
need not even provide the bipartition. -/
theorem densify_power_isContained_of_adj_neighbors (hχ : T.ProperColor χ) (hc : (T.power t).Connected)
    (hG : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    T.power t ⊑ G.induce ((G.neighborSet a ∪ G.neighborSet b) \ {a, b}) →
      (T.densify χ).power t ⊑ G := by
  obtain ⟨L, M, hLM⟩ := isBipartite_iff_exists_isBipartiteWith.mp hG
  rcases hLM.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact T.densify_power_isContained_of_induce_neighbors χ hχ hc hLM a b ha hb
  · exact T.densify_power_isContained_of_induce_neighbors χ hχ hc hLM.symm a b ha hb

end Extension
end Erdos571.Pattern
