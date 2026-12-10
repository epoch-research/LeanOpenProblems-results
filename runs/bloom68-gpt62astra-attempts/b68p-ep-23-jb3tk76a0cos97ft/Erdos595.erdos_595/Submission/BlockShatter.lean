import FormalConjecturesUtil
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Erdős 595: block shattering of whole forward rows at terminal tags

`Erdos595.BlockShatter.positive_u` is the universe-polymorphic cover formulation.
The reflection lemma retains the well-order instance on its output ranks. It is
used twice, including for the monochromatic fan in a shift.

The ranks have a relation `F` on triples: the three faces at the top of a
four-clique cannot all satisfy `F`. Yet every coloring of rank pairs by sets
of naturals yields a root `i` and uncountably many tips, with `F i j k` and
the same color on `(i,j)` and `(j,k)` whenever `j < k` are tips.

A vertex at `i` carries a history and a table of legal sets of future neighbors.
Later histories choose the table entry. Adjacent later vertices agree on any
earlier entry they read, so every triple in a graph clique satisfies `F`.
For the Ramsey argument we select actual vertices for every legal set of tips.
The diagonal lemma `shatter` lets all vertices selected at a rank have one
incoming color profile without sacrificing any of the legal sets. Coloring
rank pairs by their sets of matched spoke colors then produces a monochromatic
triangle. No locality assumption is made on the original edge coloring.
-/

namespace Erdos595.BlockReflection

universe u

open Cardinal Set

private abbrev RPoint (K J : Type u) := K × (K → J)

private abbrev Layer (P : Type u) (κ : Cardinal.{u}) := {s : Set P // #s ≤ κ}

/-- Dependent choice along the given well-order, retaining the specification of each step. -/
private theorem chooseAlong {J : Type u} [LinearOrder J] [WellFoundedLT J] {A : J → Type u}
    (P : (i : J) → ((j : Iio i) → A j.1) → A i → Prop)
    (step : ∀ i past, ∃ a, P i past a) :
    ∃ f : (i : J) → A i, ∀ i, P i (fun j ↦ f j.1) (f i) := by
  let F (i : J) (g : ∀ j, j < i → A j) : A i := (step i (fun j ↦ g j.1 j.2)).choose
  let f : (i : J) → A i := wellFounded_lt.fix F
  refine ⟨f, fun i ↦ ?_⟩
  have he : f i = F i (fun j _ ↦ f j) := wellFounded_lt.fix_eq ..
  rw [he]
  exact (step i (fun j ↦ f j.1)).choose_spec

/-- Discard unrealized requests and choose a witness for each remaining request. -/
private theorem representatives {P R : Type u} {κ : Cardinal.{u}} (hR : #R ≤ κ)
    (high : P → Prop) (matchesReq : R → P → Prop) :
    ∃ s : Layer P κ, (∀ x : s.1, high x.1) ∧
      ∀ r, (∃ z, high z ∧ matchesReq r z) → ∃ x : s.1, matchesReq r x.1 := by
  let Q := {r : R // ∃ z, high z ∧ matchesReq r z}
  let pick (q : Q) : P := q.2.choose
  have hQ : #Q ≤ #R := mk_subtype_le _
  refine ⟨⟨range pick, mk_range_le.trans (hQ.trans hR)⟩, ?_, ?_⟩
  · rintro ⟨_, q, rfl⟩
    exact q.2.choose_spec.1
  · intro r hr
    exact ⟨⟨pick ⟨r, hr⟩, mem_range_self _⟩, hr.choose_spec.2⟩

private abbrev Request (D : Type u) {I P : Type u} {κ : Cardinal.{u}}
    (past : I → Layer P κ) := (j : I) → (past j).1 × D

private theorem requests_le {I P D : Type u} {μ : Cardinal.{u}}
    (past : I → Layer P (2 ^ μ)) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ) (hD : #D ≤ μ) :
    #(Request D past) ≤ 2 ^ μ := by
  let κ : Cardinal.{u} := 2 ^ μ
  have hκ : μ ≤ κ := (cantor μ).le
  have hfac (i : I) : #((past i).1 × D) ≤ κ := by
    simpa only [mk_prod, lift_id] using mul_le_of_le (hμ.trans hκ) (past i).2 (hD.trans hκ)
  calc
    #(Request D past) = prod (fun i ↦ #((past i).1 × D)) := mk_pi _
    _ ≤ prod (fun _ : I ↦ κ) := prod_le_prod _ _ hfac
    _ = κ ^ #I := prod_const' ..
    _ ≤ κ ^ μ := power_le_power_left (aleph0_pos.trans_le (hμ.trans hκ)).ne' hI
    _ = 2 ^ μ := by rw [show κ = 2 ^ μ from rfl, ← power_mul, mul_eq_self hμ]

private def Above {I K J : Type u} [LinearOrder K] {κ : Cardinal.{u}}
    (past : I → Layer (RPoint K J) κ) (z : RPoint K J) : Prop :=
  ∀ (j : I) (p : (past j).1), p.1.1 < z.1

private def Matches {K J D : Type u} [LinearOrder J] {κ : Cardinal.{u}}
    (c : RPoint K J → RPoint K J → D) {i : J} (past : Iio i → Layer (RPoint K J) κ)
    (r : Request D past) (z : RPoint K J) : Prop :=
  ∀ j, c (r j).1.1 z = (r j).2 ∧ z.2 (r j).1.1.1 = j.1

private def Stage {K J D : Type u} [LinearOrder K] [LinearOrder J] {κ : Cardinal.{u}}
    (c : RPoint K J → RPoint K J → D) (i : J) (past : Iio i → Layer (RPoint K J) κ)
    (s : Layer (RPoint K J) κ) : Prop :=
  (∀ x : s.1, Above past x.1) ∧ ∀ r : Request D past,
    (∃ z, Above past z ∧ Matches c past r z) → ∃ x : s.1, Matches c past r x.1

private theorem exists_layers {K J D : Type u} [LinearOrder K] [LinearOrder J] [WellFoundedLT J]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hJ : #J ≤ μ) (hD : #D ≤ μ)
    (c : RPoint K J → RPoint K J → D) :
    ∃ T : J → Layer (RPoint K J) (2 ^ μ), ∀ i, Stage c i (fun j ↦ T j.1) (T i) := by
  apply chooseAlong (A := fun _ : J ↦ Layer (RPoint K J) (2 ^ μ)) (Stage c)
  intro i past
  exact representatives (requests_le past hμ ((mk_set_le _).trans hJ) hD)
    (Above past) (Matches c past)

/-- Fewer than `cof K` ranks occur in all the layers together. -/
private theorem bound_layers {K J P : Type u} [LinearOrder K] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hJ : #J ≤ κ) (hcof : κ < Order.cof K) (rank : P → K)
    (T : J → Layer P κ) : ∃ b : K, ∀ (i : J) (x : (T i).1), rank x.1 < b := by
  let f (a : Σ i : J, (T i).1) := rank a.2.1
  have hsmall : #(Σ i : J, (T i).1) ≤ κ := calc
    _ = sum (fun i ↦ #((T i).1)) := mk_sigma _
    _ ≤ sum (fun _ : J ↦ κ) := sum_le_sum _ _ fun i ↦ (T i).2
    _ = #J * κ := sum_const' ..
    _ ≤ κ := mul_le_of_le hκ hJ le_rfl
  have hn : ¬ IsCofinal (range f) := fun h ↦
    hcof.not_ge ((Order.cof_le h).trans (mk_range_le.trans hsmall))
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hn
  exact ⟨b, fun i x ↦ hb _ (mem_range_self (f := f) ⟨i, x⟩)⟩

/-- Separation of layers makes the stage index a well-defined function of the rank. -/
private theorem label_layers {K J P : Type u} [LinearOrder K] [LinearOrder J] [Nonempty J]
    {κ : Cardinal.{u}} (rank : P → K) (T : J → Layer P κ)
    (sep : ∀ {i j : J}, i < j → ∀ (a : (T i).1) (b : (T j).1), rank a.1 < rank b.1) :
    ∃ label : K → J, ∀ (i : J) (x : (T i).1), label (rank x.1) = i := by
  let f (a : Σ i : J, (T i).1) := rank a.2.1
  have hf : Function.FactorsThrough (fun a : Σ i : J, (T i).1 ↦ a.1) f := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact ((sep h a.2 b.2).ne hab).elim
    · exact h
    · exact ((sep h b.2 a.2).ne hab.symm).elim
  exact ⟨Function.extend f Sigma.fst (fun _ ↦ Classical.ofNonempty),
    fun i x ↦ hf.extend_apply _ ⟨i, x⟩⟩

/-- For any coloring, the earlier points see the same outgoing color to each later
point as to `w`, and their ranks receive their stage labels from every later point. -/
theorem reflection (J D : Type u) [Nonempty J] [LinearOrder J] [WellFoundedLT J] :
    ∃ (K : Type u) (_ : LinearOrder K) (_ : WellFoundedLT K),
      ∀ c : (K × (K → J)) → (K × (K → J)) → D,
        ∃ (w : K × (K → J)) (x : J → K × (K → J)),
          (∀ i, (x i).1 < w.1 ∧ w.2 (x i).1 = i) ∧
          ∀ i j, i < j → (x i).1 < (x j).1 ∧ c (x i) (x j) = c (x i) w ∧
            (x j).2 (x i).1 = i := by
  let μ := max ℵ₀ (max #J #D)
  let κ : Cardinal.{u} := 2 ^ μ
  let K := (Order.succ κ).ord.ToType
  have hμ : ℵ₀ ≤ μ := le_max_left ..
  have hJ : #J ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hD : #D ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hκ : ℵ₀ ≤ κ := hμ.trans (cantor μ).le
  have hcof : κ < Order.cof K := by
    change κ < Order.cof (Order.succ κ).ord.ToType
    rw [Ordinal.cof_toType, (isRegular_succ hκ).cof_ord]
    exact Order.lt_succ _
  refine ⟨K, inferInstance, inferInstance, ?_⟩
  intro c
  obtain ⟨T, hT⟩ := exists_layers hμ hJ hD c
  have sep {i j : J} (h : i < j) (a : (T i).1) (b : (T j).1) : a.1.1 < b.1.1 :=
    (hT j).1 b ⟨i, h⟩ a
  obtain ⟨b, hb⟩ := bound_layers hκ (hJ.trans (cantor μ).le) hcof Prod.fst T
  obtain ⟨label, hlabel⟩ := label_layers Prod.fst T sep
  let w : RPoint K J := (b, label)
  -- At every stage `w` realizes the request to match its colors from the earlier points.
  let copy (i : J) (past : (j : Iio i) → (T j.1).1) (z : (T i).1) : Prop :=
    ∀ j : Iio i, c (past j).1 z.1 = c (past j).1 w ∧ z.1.2 (past j).1.1 = j.1
  have step (i : J) (past : (j : Iio i) → (T j.1).1) : ∃ z, copy i past z := by
    let r : Request D (fun j : Iio i ↦ T j.1) := fun j ↦ (past j, c (past j).1 w)
    exact (hT i).2 r ⟨w, fun j p ↦ hb j.1 p, fun j ↦ ⟨rfl, hlabel j.1 (past j)⟩⟩
  obtain ⟨y, hy⟩ := chooseAlong (A := fun i : J ↦ (T i).1) copy step
  exact ⟨w, fun i ↦ (y i).1, fun i ↦ ⟨hb i (y i), hlabel i (y i)⟩,
    fun i j h ↦ ⟨sep h (y i) (y j), hy j ⟨i, h⟩⟩⟩

end Erdos595.BlockReflection

namespace Erdos595.BlockFan
open Cardinal Set

private theorem uncountable_sdiff_one {A : Type} (s : Set A) [Uncountable s] (a : A) :
    Uncountable ↥(s \ {a}) := not_countable_iff.mp fun h ↦
  not_countable (α := s) <| countable_coe_iff.mpr ((countable_coe_iff.mp h).of_sdiff (countable_singleton a))

private theorem uncRange {A B : Type} [Uncountable A] {f : A → B} (inj : Function.Injective f) : Uncountable (range f) :=
  Function.Injective.uncountable (f := rangeFactorization f) fun _ _ h ↦ inj (congrArg Subtype.val h)

private structure Lab (K J : Type) where
  get : K → J

private def Shift {A : Type} [LinearOrder A] (x y : A ×ₗ A) :=
  (ofLex x).2 < (ofLex x).1 ∧ (ofLex x).1 = (ofLex y).2 ∧ (ofLex y).2 < (ofLex y).1

private theorem shiftFan (D : Type) [Nonempty D] : ∃ (J : Type) (_ : LinearOrder J)
    (_ : WellFoundedLT J) (_ : Nonempty J) (Q : J → J → Prop),
    (∀ a b c, Q a b → Q a c → Q b c → False) ∧
    ∀ g : J → D, ∃ (i : J) (S : Set J), Uncountable S ∧
      ∀ j ∈ S, i < j ∧ Q i j ∧ g i = g j := by
  classical
  let C := (Order.succ (max (#D) ℵ₀)).ord.ToType
  have hC : #C = Order.succ (max (#D) ℵ₀) := mk_ord_toType _
  have hD : #D < #C := hC ▸ ((le_max_left ..).trans_lt (Order.lt_succ _))
  have : Uncountable C := aleph0_lt_mk_iff.mp (hC ▸ ((le_max_right ..).trans_lt (Order.lt_succ _)))
  obtain ⟨K, _, _, copy⟩ := Erdos595.BlockReflection.reflection C D
  obtain ⟨w₀, _⟩ := copy (fun _ _ ↦ Classical.ofNonempty)
  have : Nonempty K := ⟨w₀.1⟩
  refine ⟨K ×ₗ K, inferInstance, inferInstance, inferInstance, Shift, ?_, ?_⟩
  · intro a b c hab hac hbc
    exact (ne_of_gt hab.2.2) (hbc.2.1.trans (hac.2.1.symm.trans hab.2.1))
  intro g
  let d (x y : K × (K → C)) := g (toLex (y.1,x.1))
  obtain ⟨w, x, _, hx⟩ := copy d
  let rank (a : C) := (x a).1
  have mono : StrictMono rank := fun _ _ h ↦ (hx _ _ h).1
  let e (a : C) := d (x a) w
  obtain ⟨p, hu⟩ := exists_uncountable_fiber e hD
  let s := e ⁻¹' {p}
  have : Uncountable s := hu
  obtain ⟨a, ha, hma⟩ := wellFounded_lt.has_min s Nonempty.of_subtype
  let s' := s \ {a}
  have : Uncountable s' := uncountable_sdiff_one s a
  obtain ⟨b, hb, hmb⟩ := wellFounded_lt.has_min s' Nonempty.of_subtype
  have ab : a < b := lt_of_le_of_ne (le_of_not_gt (hma b hb.1)) (fun eq ↦ hb.2 eq.symm)
  let rest := s' \ {b}
  have : Uncountable rest := uncountable_sdiff_one s' b
  let tip (c : rest) := toLex (rank c.1,rank b)
  let root := toLex (rank b,rank a)
  have inj : Function.Injective tip := fun _ _ h ↦ Subtype.ext (mono.injective (congrArg (fun z ↦ (ofLex z).1) h))
  refine ⟨root, range tip, uncRange inj, ?_⟩
  rintro _ ⟨c,rfl⟩
  have bc : b < c.1 := lt_of_le_of_ne (le_of_not_gt (hmb _ c.2.1)) (fun eq ↦ c.2.2 eq.symm)
  refine ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inl (mono bc)), ⟨mono ab,rfl,mono bc⟩, ?_⟩
  change d (x a) (x b) = d (x b) (x c.1)
  rw [(hx _ _ ab).2.1, (hx _ _ bc).2.1]
  exact (show e a = p from ha).trans (show e b = p from hb.1).symm

/-- Only three of the tetrahedron faces (those containing its top) are needed. -/
theorem fan (D : Type) [Nonempty D] : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I)
    (F : I → I → I → Prop), (∀ a b c d, F a b d → F a c d → F b c d → False) ∧
    ∀ M : I → I → D, ∃ (i : I) (S : Set I), Uncountable S ∧ (∀ j ∈ S, i < j) ∧
      ∀ j ∈ S, ∀ k ∈ S, j < k → F i j k ∧ M i j = M j k := by
  classical
  obtain ⟨J, _, _, _, Q, free, big⟩ := shiftFan D
  obtain ⟨K, _, _, copy⟩ := Erdos595.BlockReflection.reflection J D
  obtain ⟨_, _⟩ := exists_wellFoundedLT (Lab K J)
  let I := K ×ₗ (Lab K J)
  let mark (x : K × (K → J)) : I := toLex (x.1,⟨x.2⟩)
  let F (a b c : I) := Q ((ofLex c).2.get (ofLex a).1) ((ofLex c).2.get (ofLex b).1)
  refine ⟨I, inferInstance, inferInstance, F, fun a b c d ↦ free _ _ _, ?_⟩
  intro M
  let d (a b : K × (K → J)) := M (mark a) (mark b)
  obtain ⟨w,x,_,hx⟩ := copy d
  let y (t : J) : I := mark (x t)
  have mono : StrictMono y := fun i j h ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hx i j h).1)
  obtain ⟨i,S,hu,hs⟩ := big (fun t ↦ d (x t) w)
  let t (j : S) := y j.1
  have inj : Function.Injective t := mono.injective.comp Subtype.val_injective
  refine ⟨y i, range t, uncRange inj, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩; exact mono (hs _ j.2).1
  rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hjk
  have h : j.1 < k.1 := mono.lt_iff_lt.mp hjk
  have hij := (hs _ j.2).1
  constructor
  · change Q ((x k.1).2 (x i).1) ((x k.1).2 (x j.1).1)
    rw [(hx i k.1 (hij.trans h)).2.2, (hx j.1 k.1 h).2.2]
    exact (hs _ j.2).2.1
  · change d (x i) (x j.1) = d (x j.1) (x k.1)
    rw [(hx i j.1 hij).2.1,(hx j.1 k.1 h).2.1]
    exact (hs _ j.2).2.2
end Erdos595.BlockFan

namespace Erdos595.BlockPort
open Set SimpleGraph
variable {I : Type} [LinearOrder I]

abbrev Port (I : Type) := I → Set I → ℕ
abbrev Row (F : I → I → I → Prop) (i : I) :=
  { S : Set I // (∀ j ∈ S, i < j) ∧ ∀ j ∈ S, ∀ k ∈ S, j < k → F i j k }
private def noneRow (F : I → I → I → Prop) (i : I) : Row F i := ⟨∅, by simp⟩

structure Vertex (F : I → I → I → Prop) where
  i : I
  h : I → Port I
  t : Port I → Row F i

private def E {F : I → I → I → Prop} (x y : Vertex F) :=
  x.i < y.i ∧ (∀ k < x.i, x.h k = y.h k) ∧ y.i ∈ (x.t (y.h x.i)).1

def graph (F : I → I → I → Prop) : SimpleGraph (Vertex F) where
  Adj x y := E x y ∨ E y x
  symm.symm _ _ := Or.symm
  loopless.irrefl x h := (lt_irrefl x.i) (h.elim And.left And.left)

private lemma orient {F : I → I → I → Prop} {x y : Vertex F} (h : (graph F).Adj x y)
    (le : x.i ≤ y.i) : E x y := h.resolve_right (fun q ↦ le.not_gt q.1)

theorem free (F : I → I → I → Prop) (hf : ∀ a b c d, F a b d → F a c d → F b c d → False) :
    (graph F).CliqueFree 4 := by
  classical
  intro s hs
  let e : Fin 4 ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
  let p := Tuple.sort (fun k ↦ (e k).1.i)
  let v (k : Fin 4) := (e (p k)).1
  have mono : Monotone (fun k ↦ (v k).i) := Tuple.monotone_sort (fun k ↦ (e k).1.i)
  have edge {j k : Fin 4} (h : j < k) : E (v j) (v k) :=
    orient (hs.isClique (e (p j)).2 (e (p k)).2 fun eq ↦ h.ne (p.injective (e.injective (Subtype.ext eq)))) (mono h.le)
  have face {a b c : Fin 4} (hab : a < b) (hbc : b < c) : F (v a).i (v b).i (v c).i := by
    have ab := edge hab
    have bc := edge hbc
    have ac := edge (hab.trans hbc)
    let row := (v a).t ((v c).h (v a).i)
    have mem : (v b).i ∈ row.1 := by
      dsimp only [row]
      rw [← bc.2.1 _ ab.1]
      exact ab.2.2
    exact row.2.2 _ mem _ ac.2.2 bc.1
  exact hf _ _ _ _ (face (show (0:Fin 4)<1 by decide) (show (1:Fin 4)<3 by decide))
    (face (show (0:Fin 4)<2 by decide) (show (2:Fin 4)<3 by decide)) (face (show (1:Fin 4)<2 by decide) (show (2:Fin 4)<3 by decide))

/-- Diagonalizing one missed whole row per cell. -/
private theorem shatter {P A : Type} (f : (P → A) → P) : ∃ p, ∀ a, ∃ t, f t = p ∧ t p = a := by
  classical
  by_contra! bad
  choose g hg using bad
  exact hg (f g) g rfl rfl

private structure Turn (F : I → I → I → Prop) (i : I) where
  p : Port I
  v : Row F i → Vertex F

private noncomputable def cand (F : I → I → I → Prop) (i : I) (past : ∀ k, k < i → Turn F k)
    (t : Port I → Row F i) : Vertex F := by
  classical
  exact ⟨i,fun k ↦ if h : k < i then (past k h).p else fun _ _ ↦ 0, t⟩

private noncomputable def table (F : I → I → I → Prop) (col : Vertex F → Vertex F → ℕ) (i : I)
    (past : ∀ k, k < i → Turn F k) (t : Port I → Row F i) : Port I := by
  classical
  exact fun k S ↦ if hk : k < i then if hs : (∀ j ∈ S, k < j) ∧ ∀ j ∈ S, ∀ l ∈ S, j < l → F k j l
    then col ((past k hk).v ⟨S,hs⟩) (cand F i past t) else 0 else 0

private noncomputable def play (F : I → I → I → Prop) (col : Vertex F → Vertex F → ℕ) (i : I)
    (past : ∀ k, k < i → Turn F k) : Turn F i :=
  let sh := shatter (table F col i past)
  ⟨sh.choose,fun S ↦ cand F i past (sh.choose_spec S).choose⟩

private theorem played (F : I → I → I → Prop) (col : Vertex F → Vertex F → ℕ) (i : I)
    (past : ∀ k, k < i → Turn F k) (S : Row F i) :
    let n := play F col i past
    let x := n.v S
    x.i = i ∧ (x.t n.p).1 = S.1 ∧ ∀ k (hk : k < i), x.h k = (past k hk).p ∧
      ∀ R : Row F k, col ((past k hk).v R) x = n.p k R.1 := by
  classical
  dsimp only [play]
  exact ⟨rfl, congrArg Subtype.val (((shatter _).choose_spec S).choose_spec.2),
    fun k hk ↦ ⟨dif_pos hk, fun R ↦ by
      have he := congrFun (congrFun (((shatter (table F col i past)).choose_spec S).choose_spec.1) k) R.1
      exact (by simpa only [table, dif_pos hk, dif_pos R.2] using he)⟩⟩

/-- On one schedule of history entries, every legal row is realized, and the
color of an edge into a later rank is independent of the row chosen there. -/
private theorem deploy [WellFoundedLT I] (F : I → I → I → Prop) (col : Vertex F → Vertex F → ℕ) :
    ∃ (V : (i : I) → Row F i → Vertex F) (a : (i : I) → Row F i → I → ℕ),
      ∀ i (R : Row F i) j, j ∈ R.1 → ∀ S : Row F j,
        (graph F).Adj (V i R) (V j S) ∧ col (V i R) (V j S) = a i R j := by
  classical
  let turn := wellFounded_lt.fix (play F col)
  have valid (i : I) (S : Row F i) :
      let x := (turn i).v S
      x.i = i ∧ (x.t (turn i).p).1 = S.1 ∧ ∀ k (hk : k < i), x.h k = (turn k).p ∧
      ∀ R : Row F k, col ((turn k).v R) x = (turn i).p k R.1 := by
    have eq : turn i = play F col i (fun k _ ↦ turn k) := wellFounded_lt.fix_eq ..
    have out := played F col i (fun k _ ↦ turn k) S
    dsimp only at out ⊢
    rw [←eq] at out
    exact out
  refine ⟨fun i ↦ (turn i).v, fun i R j ↦ (turn j).p i R.1, ?_⟩
  intro i R j hj S
  have ij := R.2.1 _ hj
  have vi := valid i R
  have vj := valid j S
  refine ⟨Or.inl ⟨by simpa only [vi.1,vj.1] using ij, ?_, ?_⟩, (vj.2.2 i ij).2 R⟩
  · intro k hk; rw [vi.1] at hk
    exact (vi.2.2 _ hk).1.trans (vj.2.2 _ (hk.trans ij)).1.symm
  · have eqh := (congrArg ((turn j).v S).h vi.1).trans (vj.2.2 i ij).1
    rw [eqh, vi.2.1, vj.1]; exact hj

theorem triangle [WellFoundedLT I] (F : I → I → I → Prop)
    (fan : ∀ M : I → I → Set ℕ, ∃ (i : I) (S : Set I), Uncountable S ∧ (∀ j ∈ S, i < j) ∧
      ∀ j ∈ S, ∀ k ∈ S, j < k → F i j k ∧ M i j = M j k)
    (col : Vertex F → Vertex F → ℕ) : ∃ x y z, (graph F).Adj x y ∧ (graph F).Adj x z ∧
      (graph F).Adj y z ∧ col x y = col y z ∧ col x z = col y z := by
  classical
  obtain ⟨v,a,hv⟩ := deploy F col
  -- Record the colors that an earlier row sends to both ranks. Because of
  -- `deploy`, such a match works for any choice of row at either rank.
  let M (j k : I) : Set ℕ := {n | ∃ (b : I) (R : Row F b), j ∈ R.1 ∧ k ∈ R.1 ∧ a b R j = n ∧ a b R k = n}
  obtain ⟨i,S,hu,ltS,hs⟩ := fan M
  let R : Row F i := ⟨S,ltS,fun j hj k hk h ↦ (hs j hj k hk h).1⟩
  obtain ⟨j,k,jk,e⟩ : ∃ j k : S, j.1 < k.1 ∧ a i R j.1 = a i R k.1 := by
    by_contra! hn
    apply not_injective_uncountable_countable (fun x : S ↦ a i R x.1)
    intro j k eq
    rcases lt_trichotomy j.1 k.1 with h|h|h
    · exact False.elim (hn j k h eq)
    · exact Subtype.ext h
    · exact False.elim (hn k j h eq.symm)
  have mem : a i R j.1 ∈ M j.1 k.1 := ⟨i,R,j.2,k.2,rfl,e.symm⟩
  -- The root witnesses a match on the two tips. Transfer this color to the
  -- root--tip pair, where the match must come from a strictly earlier row.
  rw [← (hs _ j.2 _ k.2 jk).2] at mem
  obtain ⟨b,U,hi,hj,ci,cj⟩ := mem
  let Z := noneRow F j.1
  have bi := hv b U i hi R
  have bj := hv b U j.1 hj Z
  have ij := hv i R j.1 j.2 Z
  exact ⟨_,_,_,bi.1,bj.1,ij.1,bi.2.trans (ci.trans ij.2.symm),bj.2.trans (cj.trans ij.2.symm)⟩

end Erdos595.BlockPort

namespace Erdos595.BlockShatter
open SimpleGraph Set

theorem positive : ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬ (∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n) := by
  classical
  obtain ⟨I, _, _, F, hf, fan⟩ := Erdos595.BlockFan.fan (Set ℕ)
  let G := BlockPort.graph F
  obtain ⟨_, S,hu,_⟩ := fan (fun _ _ ↦ ∅)
  let base (i : S) : BlockPort.Vertex F :=
    ⟨i.1,fun _ _ _ ↦ 0,fun _ ↦ ⟨∅,by simp⟩⟩
  have inj : Function.Injective base := fun _ _ h ↦ Subtype.ext (congrArg BlockPort.Vertex.i h)
  refine ⟨_,Infinite.of_injective base inj,G,BlockPort.free F hf,?_⟩
  rintro ⟨H,hH,eg⟩
  have ex {x y} (h : G.Adj x y) : ∃ n, (H n).Adj x y := by rwa [eg, iSup_adj] at h
  let c (x y : BlockPort.Vertex F) := if h : G.Adj x y then (ex h).choose else 0
  have mem {x y} (h : G.Adj x y) : (H (c x y)).Adj x y := by
    simpa only [c, dif_pos h] using (ex h).choose_spec
  obtain ⟨x,y,z,xy,xz,yz,exy,exz⟩ := BlockPort.triangle F fan c
  exact hH (c y z) {x,y,z} (is3Clique_triple_iff.mpr
    ⟨exy ▸ mem xy, exz ▸ mem xz, mem yz⟩)


universe u
theorem positive_u : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬ (∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n) := by
  classical
  obtain ⟨V, _, G, hf, hn⟩ := positive
  let e : ULift.{u} V ≃ V := Equiv.ulift
  let J := G.comap e
  refine ⟨ULift.{u} V, inferInstance, J, hf.comap (SimpleGraph.Iso.comap e G).isContained, ?_⟩
  rintro ⟨H,hH,eq⟩
  apply hn
  refine ⟨fun n ↦ (H n).comap e.symm, fun n ↦ (hH n).comap (SimpleGraph.Iso.comap e.symm (H n)).isContained, ?_⟩
  ext x y
  change J.Adj (e.symm x) (e.symm y) ↔ _
  rw [eq,iSup_adj,iSup_adj]
  rfl
end Erdos595.BlockShatter
