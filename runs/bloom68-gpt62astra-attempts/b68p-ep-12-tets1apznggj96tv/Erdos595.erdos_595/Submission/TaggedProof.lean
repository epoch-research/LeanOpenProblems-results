import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Choose
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.WellFounded
import Mathlib.Data.Fin.SuccPred

/-!
# Erdős 595: tagged full-branch pointers

`E595TaggedFocus.tagged_arrow` constructs a K₄-free infinite graph, for any palette,
with a monochromatic triangle in every edge coloring. `E595TaggedFocus.tagged_not_cover`
is the universe-polymorphic countable-cover formulation. The proof is standalone;
its only imports are from Mathlib. No declarations from Submission are used.
-/

/-! ## E595TaggedFocus -/

namespace E595TaggedFocus

universe u v w t s

/-- Assemble a dependent play even if a move needs every earlier move. -/
theorem play {A : Type u} {r : A → A → Prop} (wf : WellFounded r)
    {W : A → Type v} (Q : ∀ a, ((b : A) → r b a → W b) → W a → Prop)
    (can : ∀ a p, ∃ z, Q a p z) :
    ∃ f : (a : A) → W a, ∀ a, Q a (fun b _ ↦ f b) (f a) := by
  classical
  let move (a : A) (p : (b : A) → r b a → W b) := (can a p).choose
  let f := wf.fix move
  refine ⟨f, fun a ↦ ?_⟩
  have eqn : f a = move a (fun b _ ↦ f b) := wf.fix_eq move a
  rw [eqn]
  exact (can a _).choose_spec

/-- One pointed representative per earlier neighboring role may be prescribed,
with its own tag. A single child reflects all its profiles with *every* tag. -/
theorem tagged_focus {A : Type u} {r : A → A → Prop} (wf : WellFounded r)
    {C : A → Type v} {B : (a : A) → C a → Type w} {Tag : Type t} {P : Type s}
    (pt : (a : A) → C a → (b : A) → Sigma (B b) → Tag → Prop)
    (prescribe : ∀ a (p : (b : A) → r b a → Sigma (B b) × Tag),
      ∃ c : C a, ∀ b (h : r b a), pt a c b (p b h).1 (p b h).2)
    (phi : (a : A) → Sigma (B a) → P)
    (high : ∀ col : A → Tag × P, ∃ a b, r a b ∧ col a = col b) :
    ∃ (a : A) (c : C a), ∀ (y : B a c) (g : Tag),
      ∃ b, r b a ∧ ∃ x : Sigma (B b), pt a c b x g ∧ phi b x = phi a ⟨c,y⟩ := by
  classical
  by_contra no
  let lab (a : A) (x : Sigma (B a) × Tag) := (x.2, phi a x.1)
  let Q (a : A) (p : (b : A) → r b a → Sigma (B b) × Tag) (z : Sigma (B a) × Tag) :=
    ∀ b (h : r b a), lab b (p b h) ≠ lab a z
  have can : ∀ a p, ∃ z, Q a p z := by
    intro a p
    obtain ⟨c, hc⟩ := prescribe a p
    by_contra fail
    apply no
    refine ⟨a,c,fun y g ↦ ?_⟩
    let z : Sigma (B a) × Tag := (⟨c,y⟩,g)
    have hn : ¬ ∀ b (h : r b a), lab b (p b h) ≠ lab a z := fun ok ↦ fail ⟨z,ok⟩
    obtain ⟨b, hh⟩ := Classical.not_forall.mp hn
    obtain ⟨h, he⟩ := Classical.not_forall.mp hh
    have heq := Classical.not_not.mp he
    have et : (p b h).2 = g := congrArg Prod.fst heq
    have ep : phi b (p b h).1 = phi a ⟨c,y⟩ := congrArg Prod.snd heq
    exact ⟨b,h,(p b h).1,et ▸ hc b h,ep⟩
  obtain ⟨f,hf⟩ := play wf Q can
  obtain ⟨a,b,h,e⟩ := high (fun a ↦ lab a (f a))
  exact hf b a h e

/-- The transversal is the *whole* dependent function f, and d may depend
arbitrarily on f. Only one label in P per incidence, not a profile across all f. -/
theorem row_focus {A : Type u} {r : A → A → Prop} (wf : WellFounded r)
    {X : A → Type v} {P : Type w} (d : ((a : A) → X a) → A → P)
    (high : ∀ c : A → P, ∃ a b, r a b ∧ c a = c b) :
    ∃ (a : A) (p : (b : A) → r b a → X b), ∀ y : X a,
      ∃ (b : A) (h : r b a) (f : (j : A) → X j),
        f b = p b h ∧ f a = y ∧ d f b = d f a := by
  classical
  by_contra no
  let Q (a : A) (p : (b : A) → r b a → X b) (y : X a) :=
    ¬ ∃ (b : A) (h : r b a) (f : (j : A) → X j),
        f b = p b h ∧ f a = y ∧ d f b = d f a
  have can : ∀ a p, ∃ z, Q a p z := by
    intro a p
    exact Classical.not_forall.mp (fun yes ↦ no ⟨a,p,yes⟩)
  obtain ⟨f,hf⟩ := play wf Q can
  obtain ⟨a,b,h,e⟩ := high (d f)
  exact hf b ⟨a,h,f,rfl,rfl,e⟩

/-- The shift collision needs only that the index type cannot be injected
into the powerset of the palette. Values off the increasing pairs are unused. -/
theorem shift_collision {I : Type u} [LinearOrder I] {P : Type v}
    (large : ∀ f : I → Set P, ¬ Function.Injective f) (c : I → I → P) :
    ∃ h i j, h < i ∧ i < j ∧ c h i = c i j := by
  classical
  by_contra no
  let A (i : I) : Set P := {n | ∃ h < i, c h i = n}
  apply large A
  suffices sep : ∀ i j, i < j → A i ≠ A j by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h e).elim
    · exact h
    · exact (sep j i h e.symm).elim
  intro i j hij e
  have atJ : c i j ∈ A j := ⟨i,hij,rfl⟩
  obtain ⟨h,hhi,eq⟩ : c i j ∈ A i := e ▸ atJ
  exact no ⟨h,i,j,hhi,hij,eq⟩

/-- Given a local multi-tag reflector, the physical spine stabilizes the entire
color matrix against every earlier *chosen* branch, even though none of the
choices r(i,T) is required to be made during construction of the spine. -/
theorem physical_spine {I : Type u} [LT I] (wf : WellFounded ((· < ·) : I → I → Prop))
    {C : Type v} (code₀ : C) {X : Type w} {D : Type t} (T P : I → Type s)
    (pt : (i : I) → C → (I → C) → T i → Prop)
    (enc : (i : I) → ((h : I) → h < i → T h → P h → X → X → D) ↪ P i)
    (localPick : ∀ i (p : (h : I) → h < i → C) (φ : (I → C) → P i), ∃ c,
      ∀ y, y i = c → (∀ h (e : h < i), y h = p h e) → ∀ g : T i,
        ∃ r : I → C, r i ≠ c ∧ (∀ h (e : h < i), r h = p h e) ∧
          pt i c r g ∧ φ r = φ y)
    (q : (I → C) → X → (I → C) → X → D) :
    ∃ (b : I → C) (r : (i : I) → T i → I → C),
      (∀ i g, r i g i ≠ b i ∧ (∀ h < i, r i g h = b h) ∧ pt i (b i) (r i g) g) ∧
      ∀ i j, i < j → ∀ (g : T i) (v : T j) (s t : X),
        q (r i g) s (r j v) t = q (r i g) s b t := by
  classical
  let S (i : I) := C × (T i → P i → I → C)
  let vec (i : I) (past : (h : I) → h < i → S h) (y : I → C)
      (h : I) (e : h < i) (g : T h) (d : P h) (s t : X) := q ((past h e).2 g d) s y t
  let Good (i : I) (past : (h : I) → h < i → S h) (z : S i) :=
    ∀ y : I → C, y i = z.1 → (∀ h (e : h < i), y h = (past h e).1) → ∀ g : T i,
      ∃ d : P i, let r := z.2 g d
                 r i ≠ z.1 ∧ (∀ h (e : h < i), r h = (past h e).1) ∧
                   pt i z.1 r g ∧ vec i past r = vec i past y
  have can : ∀ i p, ∃ z, Good i p z := by
    intro i p
    let φ (y : I → C) := enc i (vec i p y)
    obtain ⟨c,hc⟩ := localPick i (fun h e ↦ (p h e).1) φ
    let Ok (g : T i) (d : P i) (r : I → C) := r i ≠ c ∧
      (∀ h (e : h < i), r h = (p h e).1) ∧ pt i c r g ∧ φ r = d
    let kept (g : T i) (d : P i) := if h : ∃ r, Ok g d r then h.choose else fun _ ↦ code₀
    refine ⟨(c,kept), ?_⟩
    intro y hy hp g
    obtain ⟨r,hr⟩ := hc y hy hp g
    have hit : ∃ r, Ok g (φ y) r := ⟨r,hr⟩
    have ok : Ok g (φ y) (kept g (φ y)) := by simpa [kept, hit] using hit.choose_spec
    exact ⟨φ y,ok.1,ok.2.1,ok.2.2.1,(enc i).injective ok.2.2.2⟩
  obtain ⟨f,hf⟩ := play wf Good can
  let b (i : I) := (f i).1
  have allHit (i : I) := hf i b rfl (fun _ _ ↦ rfl)
  choose key spec using allHit
  let r (i : I) (g : T i) := (f i).2 g (key i g)
  refine ⟨b,r,fun i g ↦ ⟨(spec i g).1,(spec i g).2.1,(spec i g).2.2.1⟩, ?_⟩
  intro i j hij g v s t
  exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (spec j v).2.2.2 i) hij) g) (key i g)) s) t

/-- The global row synchronization for arbitrary matrices, padded on unused
entries. The local cardinal bound is expressed as a collision for labels
indexed by all earlier child slots. No bound involving all transversals is assumed. -/
theorem row_path {I : Type u} [LT I] (wf : WellFounded ((· < ·) : I → I → Prop))
    (K : I → Type v) [∀ i, LinearOrder (K i)]
    (kwf : ∀ i, WellFounded ((· < ·) : K i → K i → Prop))
    {D : Type w} (x₀ : (j : I) → K j)
    (high : ∀ i (c : K i → (h : I) → h < i → K h → D),
      ∃ a b, a < b ∧ c a = c b)
    (F : (i : I) → (K i → (j : I) → K j) → ((j : I) → K j) → ((j : I) → K j) → D) :
    ∃ (x : (i : I) → K i) (v : I → (i : I) → K i) (T : (i : I) → K i → (j : I) → K j),
      (∀ i, (v i) i < x i ∧ (∀ h < i, (v i) h = x h) ∧
        (∀ a, (T i a) i = a ∧ ∀ h < i, (T i a) h = x h) ∧
        T i (x i) = x ∧ T i ((v i) i) = v i) ∧
      ∀ h i, h < i → F i (T i) (v h) (v i) = F i (T i) (v h) x := by
  classical
  let X := (j : I) → K j
  let S (i : I) := K i × (K i → X)
  let Fits (i : I) (past : (h : I) → h < i → S h) (a : K i) (y : X) :=
    y i = a ∧ ∀ h (e : h < i), y h = (past h e).1
  let Good (i : I) (past : (h : I) → h < i → S h) (z : S i) :=
    ∀ y : X, Fits i past z.1 y → ∃ (b : K i) (t : K i → X),
      b < z.1 ∧ Fits i past b (z.2 b) ∧ (∀ a, Fits i past a (t a)) ∧
      t z.1 = y ∧ t b = z.2 b ∧ ∀ h (e : h < i) a,
        F i t ((past h e).2 a) (z.2 b) = F i t ((past h e).2 a) y
  have can : ∀ i p, ∃ z, Good i p z := by
    intro i p
    let Y (a : K i) := {y : X // Fits i p a y}
    let d (tr : (a : K i) → Y a) (a : K i) (h : I) (e : h < i) (k : K h) :=
      F i (fun c ↦ (tr c).1) ((p h e).2 k) (tr a).1
    obtain ⟨a,old,hit⟩ := row_focus (kwf i) d (high i)
    let kept (b : K i) := if hb : b < a then (old b hb).1 else x₀
    refine ⟨(a,kept),?_⟩
    intro y hy
    obtain ⟨b,hb,tr,eb,ea,ec⟩ := hit ⟨y,hy⟩
    have eold : kept b = (old b hb).1 := by simp [kept,hb]
    have etb : (tr b).1 = kept b := (congrArg Subtype.val eb).trans eold.symm
    have eta : (tr a).1 = y := congrArg Subtype.val ea
    have hfit : Fits i p b (kept b) := by rw [← etb]; exact (tr b).2
    refine ⟨b,fun c ↦ (tr c).1,hb,hfit,fun c ↦ (tr c).2,eta,etb,?_⟩
    intro h e k
    have eq : F i (fun c ↦ (tr c).1) ((p h e).2 k) (tr b).1 =
        F i (fun c ↦ (tr c).1) ((p h e).2 k) (tr a).1 :=
      congrFun (congrFun (congrFun ec h) e) k
    rwa [etb,eta] at eq
  obtain ⟨f,hf⟩ := play wf Good can
  let x (i : I) := (f i).1
  have allHit (i : I) := hf i x ⟨rfl,fun _ _ ↦ rfl⟩
  choose b t spec using allHit
  let v (i : I) := (f i).2 (b i)
  have vi (i : I) : v i i = b i := (spec i).2.1.1
  refine ⟨x,v,t,fun i ↦ ⟨vi i ▸ (spec i).1,(spec i).2.1.2,(spec i).2.2.1,
    (spec i).2.2.2.1,vi i ▸ (spec i).2.2.2.2.1⟩,?_⟩
  intro h i e
  exact (spec i).2.2.2.2.2 h e (b h)

end E595TaggedFocus

/-! ## E595TaggedSizes -/

namespace E595TaggedFocus

/-- Construct the growing row alphabets by powerset on the entire type of earlier profiles. -/
theorem row_sizes {I : Type} [LinearOrder I] (wf : WellFounded ((· < ·) : I → I → Prop))
    (D : Type) : ∃ (K : I → Type) (o : (i : I) → LinearOrder (K i)),
      (∀ i, WellFounded ((o i).lt)) ∧ Nonempty ((i : I) → K i) ∧
      ∀ i (c : K i → (h : I) → h < i → K h → D), ∃ a b, (o i).lt a b ∧ c a = c b := by
  classical
  let next (i : I) (k : (h : I) → h < i → Type) : Type := Set ((h : I) → (e : h < i) → k h e → D)
  let K := wf.fix next
  have eq (i : I) : K i = Set ((h : I) → h < i → K h → D) := wf.fix_eq next i
  let o (i : I) := (exists_wellFoundedLT (K i)).choose
  let (i : I) : LinearOrder (K i) := o i
  refine ⟨K,o,fun i ↦ (exists_wellFoundedLT (K i)).choose_spec.wf,⟨fun i ↦ cast (eq i).symm ∅⟩,?_⟩
  intro i c
  by_contra no
  apply Function.cantor_injective (fun S ↦ c (cast (eq i).symm S))
  suffices Function.Injective c from this.comp (Equiv.cast (eq i).symm).injective
  intro a b e
  rcases lt_trichotomy a b with h|h|h
  · exact (no ⟨a,b,h,e⟩).elim
  · exact h
  · exact (no ⟨b,a,h,e.symm⟩).elim

/-- Physical profile slots can be the profile type itself, by well-founded recursion. -/
theorem profile_sizes {I : Type} [LinearOrder I] (wf : WellFounded ((· < ·) : I → I → Prop))
    (T : I → Type) (X D : Type) : ∃ P : I → Type,
      Nonempty ((i : I) → ((h : I) → h < i → T h → P h → X → X → D) ↪ P i) := by
  let next (i : I) (k : (h : I) → h < i → Type) : Type :=
    (h : I) → (e : h < i) → T h → k h e → X → X → D
  let P := wf.fix next
  have eq (i : I) : P i = ((h : I) → h < i → T h → P h → X → X → D) := wf.fix_eq next i
  exact ⟨P,⟨fun i ↦ (Equiv.cast (eq i).symm).toEmbedding⟩⟩

structure Box (Y : Type) where
  val : Y

theorem largeBox (D : Type) (f : Box (Set (Set D)) → Set D) : ¬ Function.Injective f := by
  intro hf
  exact Function.cantor_injective (fun S ↦ f ⟨S⟩) (fun _ _ e ↦ congrArg Box.val (hf e))

/-- Ordered shift roles with enough chromatic number simultaneously for all tag/profile alphabets. -/
theorem roles {I : Type} (T P : I → Type) : ∃ (A : Type) (r : A → A → Prop),
    Nonempty A ∧ WellFounded r ∧ (∀ a, ¬r a a) ∧ (∀ a b, r a b → ¬r b a) ∧
    (∀ a b c, (r a b ∨ r b a) → (r a c ∨ r c a) → ¬(r b c ∨ r c b)) ∧
    ∀ i (col : A → T i × P i), ∃ a b, r a b ∧ col a = col b := by
  classical
  let L := (i : I) × T i × P i
  let J := Box (Set (Set L))
  obtain ⟨o,hw⟩ := exists_wellFoundedLT J
  let : LinearOrder J := o
  let r (a b : J × J) := a.1 < a.2 ∧ a.2 = b.1 ∧ b.1 < b.2
  have lt' {a b : J × J} (h : r a b) : a.2 < b.2 := h.2.1 ▸ h.2.2
  have tri {a b c : J × J} (ab : r a b) (bc : r b c) (ac : r a c) : False := by
    have e : b.1 = b.2 := ab.2.1.symm.trans (ac.2.1.trans bc.2.1.symm)
    exact (lt_irrefl _ (e ▸ ab.2.2))
  refine ⟨J × J,r,⟨(⟨∅⟩,⟨∅⟩)⟩,(InvImage.wf Prod.snd hw.wf).mono (fun _ _ h ↦ lt' h),
    fun _ h ↦ (lt_irrefl _ (lt' h)),fun _ _ h g ↦ (lt' h).not_gt (lt' g),?_,?_⟩
  · rintro a b c (ab|ba) (ac|ca) (bc|cb)
    · exact tri ab bc ac
    · exact tri ac cb ab
    · exact (lt' ab).not_gt ((lt' bc).trans (lt' ca))
    · exact tri ca ab cb
    · exact tri ba ac bc
    · exact (lt' ac).not_gt ((lt' cb).trans (lt' ba))
    · exact tri bc ca ba
    · exact tri cb ba ca
  · intro i col
    let d (a b : J) : L := ⟨i,col (a,b)⟩
    obtain ⟨h,a,b,ha,ab,e⟩ := shift_collision (largeBox L) d
    exact ⟨(h,a),(a,b),⟨ha,rfl,ab⟩,Sigma.mk.inj_iff.mp e |>.2 |> eq_of_heq⟩

end E595TaggedFocus

/-! ## E595TaggedHost -/

namespace E595TaggedFocus

abbrev Rows {I : Type} (K : I → Type) := (i : I) → K i
abbrev Tags {I : Type} (K : I → Type) (i : I) := K i → Rows K
abbrev Vert {I : Type} (K : I → Type) (C : Type) := (I → C) × Rows K

def Valid {I : Type} [LT I] {K : I → Type} (i : I) (t : Tags K i) :=
  (∀ a, t a i = a) ∧ ∀ a b h, h < i → t a h = t b h

structure Data (I : Type) (K : I → Type) (C A : Type) where
  role : C → A
  step : A → A → Prop
  ir : ∀ a, ¬ step a a
  asym : ∀ a b, step a b → ¬ step b a
  tf : ∀ a b c, (step a b ∨ step b a) → (step a c ∨ step c a) → ¬ (step b c ∨ step c b)
  ptr : I → C → A → I → C
  tag : (i : I) → C → A → Tags K i

namespace Data
variable {I : Type} [LinearOrder I] {K : I → Type} {C A : Type} (M : Data I K C A)

structure Dir (i : I) (v w : Vert K C) : Prop where
  pre : ∀ h < i, v.1 h = w.1 h
  rel : M.step (M.role (v.1 i)) (M.role (w.1 i))
  point : M.ptr i (w.1 i) (M.role (v.1 i)) = v.1
  valid : Valid i (M.tag i (w.1 i) (M.role (v.1 i)))
  mem : w.2 ∈ Set.range (M.tag i (w.1 i) (M.role (v.1 i)))
  neRow : v.2 ≠ w.2

def graph : SimpleGraph (Vert K C) where
  Adj v w := (∃ i, M.Dir i v w) ∨ (∃ i, M.Dir i w v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_,d⟩|⟨_,d⟩ <;> exact d.neRow rfl⟩

theorem code_ne {i} {v w : Vert K C} (d : M.Dir i v w) : v.1 i ≠ w.1 i := by
  intro e
  exact M.ir _ (e ▸ d.rel)

theorem branches_ne {v w : Vert K C} (e : M.graph.Adj v w) : v.1 ≠ w.1 := by
  intro eq
  rcases e with ⟨i,d⟩|⟨i,d⟩
  · exact M.code_ne d (congrFun eq i)
  · exact M.code_ne d (congrFun eq.symm i)

theorem rows_ne {v w : Vert K C} (e : M.graph.Adj v w) : v.2 ≠ w.2 := by
  rcases e with ⟨_,d⟩|⟨_,d⟩
  · exact d.neRow
  · exact d.neRow.symm

theorem at_split {i : I} {v w : Vert K C} (e : M.graph.Adj v w)
    (pre : ∀ h < i, v.1 h = w.1 h) (ne : v.1 i ≠ w.1 i) : M.Dir i v w ∨ M.Dir i w v := by
  have uni {j} {x y : Vert K C} (d : M.Dir j x y) (p : ∀ h < i, x.1 h = y.1 h)
      (n : x.1 i ≠ y.1 i) : j = i := by
    rcases lt_trichotomy j i with h|h|h
    · exact (M.code_ne d (p j h)).elim
    · exact h
    · exact (n (d.pre i h)).elim
  rcases e with ⟨j,d⟩|⟨j,d⟩
  · exact Or.inl (uni d pre ne ▸ d)
  · exact Or.inr (uni d (fun _ h ↦ (pre _ h).symm) ne.symm ▸ d)

/-- At the earliest split of any nontrivial clique, remove one vertex.
The remaining vertices use the same physical child and all belong to one tag. -/
theorem peel (wf : WellFounded ((· < ·) : I → I → Prop)) {L : Type} (f : L → Vert K C)
    (pair : ∀ a b, a ≠ b → M.graph.Adj (f a) (f b)) (nt : ∃ a b : L, a ≠ b) :
    ∃ (i : I) (a : L) (u : C) (t : Tags K i),
      (∃ x y, (f x).1 i ≠ (f y).1 i) ∧ (∀ x y h, h < i → (f x).1 h = (f y).1 h) ∧
      Valid i t ∧ ∀ b, b ≠ a → (f b).1 i = u ∧ (f b).2 ∈ Set.range t := by
  classical
  let W : Set I := {h | ∃ a b, (f a).1 h ≠ (f b).1 h}
  obtain ⟨a₀,b₀,n₀⟩ := nt
  have non : W.Nonempty := by
    have n := M.branches_ne (pair a₀ b₀ n₀)
    obtain ⟨h,ne⟩ := Classical.not_forall.mp (fun eq ↦ n (funext eq))
    exact ⟨h,a₀,b₀,ne⟩
  let i := wf.min W non
  obtain ⟨x,y,split⟩ : i ∈ W := wf.min_mem W non
  have pre (a b : L) (h : I) (e : h < i) : (f a).1 h = (f b).1 h :=
    by_contra fun n ↦ wf.not_lt_min W (show h ∈ W from ⟨a,b,n⟩) e
  have orient (a b : L) (n : (f a).1 i ≠ (f b).1 i) :=
    M.at_split (pair a b (fun eq ↦ n (eq ▸ rfl))) (pre a b) n
  have ordered (a b : L) (d : M.Dir i (f a) (f b)) :
      ∀ c, c ≠ a → (f c).1 i = (f b).1 i ∧
        (f c).2 ∈ Set.range (M.tag i ((f b).1 i) (M.role ((f a).1 i))) := by
    intro c nca
    have nac : (f a).1 i ≠ (f c).1 i := by
      intro ac
      have ncb : (f c).1 i ≠ (f b).1 i := ac ▸ M.code_ne d
      rcases orient c b ncb with g|g
      · have pb := g.point
        rw [← ac,d.point] at pb
        exact M.branches_ne (pair c a nca) pb.symm
      · exact M.asym _ _ d.rel (ac ▸ g.rel)
    have cb : (f c).1 i = (f b).1 i := by
      by_contra ncb
      have und {l k : L} (n : (f l).1 i ≠ (f k).1 i) :=
        (orient l k n).imp Dir.rel Dir.rel
      exact M.tf _ _ _ (Or.inl d.rel) (und nac) (und (Ne.symm ncb))
    refine ⟨cb, ?_⟩
    rcases orient a c nac with g|g
    · exact cb ▸ g.mem
    · exact (M.asym _ _ d.rel (cb ▸ g.rel)).elim
  rcases orient x y split with d|d
  · exact ⟨i,x,_,_,⟨x,y,split⟩,pre,d.valid,ordered x y d⟩
  · exact ⟨i,y,_,_,⟨x,y,split⟩,pre,d.valid,ordered y x d⟩

theorem no_four (wf : WellFounded ((· < ·) : I → I → Prop)) : M.graph.CliqueFree 4 := by
  classical
  by_contra hn
  let e := M.graph.topEmbeddingOfNotCliqueFree hn
  let f : Fin 4 → Vert K C := fun k ↦ e k
  have fe (a b : Fin 4) (ne : a ≠ b) : M.graph.Adj (f a) (f b) := e.map_adj_iff.mpr ne
  obtain ⟨i,a,u,t,_,pre,vt,one⟩ := M.peel wf f fe ⟨0,1,by decide⟩
  let f' : Fin 3 → Vert K C := fun k ↦ f (a.succAbove k)
  have fe' (k l : Fin 3) (ne : k ≠ l) : M.graph.Adj (f' k) (f' l) := fe (a.succAbove k) (a.succAbove l) (Fin.succAbove_right_injective.ne ne)
  have one' (k : Fin 3) : (f' k).1 i = u ∧ (f' k).2 ∈ Set.range t :=
    one _ (a.succAbove_ne k)
  obtain ⟨j,b,_,t',⟨x,y,split⟩,_,vt',two⟩ := M.peel wf f' fe' ⟨0,1,by decide⟩
  have hij : i < j := by
    rcases lt_trichotomy j i with h|h|h
    · exact (split (pre _ _ _ h)).elim
    · subst j; exact (split ((one' x).1.trans (one' y).1.symm)).elim
    · exact h
  let c := b.succAbove (0 : Fin 2)
  let d := b.succAbove (1 : Fin 2)
  obtain ⟨k,ek⟩ := (one' c).2
  obtain ⟨l,el⟩ := (one' d).2
  obtain ⟨k',ek'⟩ := (two c (b.succAbove_ne _)).2
  obtain ⟨l',el'⟩ := (two d (b.succAbove_ne _)).2
  have eq : (f' c).2 i = (f' d).2 i := by rw [← ek',← el']; exact vt'.2 k' l' i hij
  have kl : k = l := by rw [← vt.1 k, ← vt.1 l,ek,el]; exact eq
  exact M.rows_ne (fe' c d (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1)))
    (ek.symm.trans (kl ▸ el))

end Data
end E595TaggedFocus

/-! ## E595TaggedCoding -/

namespace E595TaggedFocus

/-- Pack **full** physical branches with independent transversal tags, without a
recursive code datatype: the first letter of a finite word selects a subtable. -/
theorem coded {I : Type} [LinearOrder I] (i₀ : I) (K : I → Type) (x₀ : Rows K)
    {A : Type} (a₀ : A) (r : A → A → Prop) (ir : ∀ a, ¬r a a) (asym : ∀ a b, r a b → ¬r b a)
    (tf : ∀ a b c, (r a b ∨ r b a) → (r a c ∨ r c a) → ¬ (r b c ∨ r c b)) :
    ∃ (C : Type) (M : Data I K C A) (_ : C), Infinite (Vert K C) ∧ M.step = r ∧
      ∀ i α (w : A → (I → C) × Tags K i), ∃ c, M.role c = α ∧
        ∀ β, M.ptr i c β = (w β).1 ∧ M.tag i c β = (w β).2 := by
  classical
  let Key := (A × I) ⊕ A
  let U := ℕ × A × ((i : I) → Tags K i)
  let C := List Key → U
  let t₀ (i : I) : Tags K i := fun _ ↦ x₀
  let M : Data I K C A := {
    role := fun c ↦ (c []).2.1, step := r, ir, asym, tf
    ptr := fun _ c β j l ↦ c (Sum.inl (β,j) :: l)
    tag := fun i c β ↦ (c [Sum.inr β]).2.2 i }
  let vert (n : ℕ) : Vert K C := (fun _ _ ↦ (n,a₀,t₀),x₀)
  have inj : Function.Injective vert := fun _ _ e ↦ congrArg (fun v : Vert K C ↦ (v.1 i₀ []).1) e
  refine ⟨C,M,fun _ ↦ (0,a₀,t₀),Infinite.of_injective vert inj,rfl,?_⟩
  intro i α w
  let code : C
    | [] => (0,α,t₀)
    | Sum.inr β :: _ => (0,α,Function.update t₀ i (w β).2)
    | Sum.inl (β,j) :: l => (w β).1 j l
  exact ⟨code,rfl,fun β ↦ ⟨rfl,by simp [M,code]⟩⟩

namespace Data
variable {I : Type} [LinearOrder I] {K : I → Type} {C A : Type} (M : Data I K C A)

def PtrTag (i : I) (c : C) (a : I → C) (g : Tags K i) :=
  M.step (M.role (a i)) (M.role c) ∧ M.ptr i c (M.role (a i)) = a ∧ M.tag i c (M.role (a i)) = g

/-- Instantiate the abstract tagged-child selection in the coded host. -/
theorem reflector (c₀ : C) (x₀ : Rows K) (wf : WellFounded M.step)
    (pack : ∀ i α (w : A → (I → C) × Tags K i), ∃ c, M.role c = α ∧
        ∀ β, M.ptr i c β = (w β).1 ∧ M.tag i c β = (w β).2)
    (P : I → Type) (high : ∀ i (col : A → Tags K i × P i), ∃ a b, M.step a b ∧ col a = col b) :
    ∀ i (p : (h : I) → h < i → C) (φ : (I → C) → P i), ∃ c,
      ∀ y, y i = c → (∀ h (e : h < i), y h = p h e) → ∀ g : Tags K i,
        ∃ r : I → C, r i ≠ c ∧ (∀ h (e : h < i), r h = p h e) ∧ M.PtrTag i c r g ∧ φ r = φ y := by
  classical
  intro i p φ
  let U (a : A) := {c : C // M.role c = a}
  let Y (a : A) (u : U a) := {y : I → C // y i = u.1 ∧ ∀ h (e : h < i), y h = p h e}
  let pt (a : A) (u : U a) (b : A) (y : Sigma (Y b)) (g : Tags K i) :=
    M.ptr i u.1 b = y.2.1 ∧ M.tag i u.1 b = g
  have prescribe (a : A) (w : (b : A) → M.step b a → Sigma (Y b) × Tags K i) :
      ∃ u : U a, ∀ b (h : M.step b a), pt a u b (w b h).1 (w b h).2 := by
    let table (b : A) : (I → C) × Tags K i :=
      if h : M.step b a then ((w b h).1.2.1,(w b h).2) else (fun _ ↦ c₀,fun _ ↦ x₀)
    obtain ⟨c,hc,hw⟩ := pack i a table
    exact ⟨⟨c,hc⟩,fun b h ↦ by simpa [table,pt,h] using hw b⟩
  obtain ⟨a,u,good⟩ := tagged_focus wf pt prescribe (fun _ y ↦ φ y.2.1) (high i)
  refine ⟨u.1,?_⟩
  intro y hy hp g
  obtain ⟨b,ba,w,hw,eq⟩ := good ⟨y,hy,hp⟩ g
  let z := w.2.1
  have rb : M.role (z i) = b := (congrArg M.role w.2.2.1).trans w.1.2
  have ab : M.step (M.role (z i)) (M.role u.1) := by rw [rb,u.2]; exact ba
  refine ⟨z,fun e ↦ M.ir _ (e ▸ ab),w.2.2.2,⟨ab,?_,?_⟩,eq⟩ <;> rw [rb]
  · exact hw.1
  · exact hw.2

end Data
end E595TaggedFocus

/-! ## E595TaggedArrow -/

namespace E595TaggedFocus.Data
variable {I : Type} [LinearOrder I] {K : I → Type} [∀ i, LinearOrder (K i)] {C A : Type}

/-- Assemble the two independently selected full branches and their actual
spokes and shift edges. q is unrestricted (even symmetry is not needed). -/
theorem arrow (M : Data I K C A) {D : Type} (large : ∀ f : I → Set D, ¬ Function.Injective f)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (c₀ : C) (x₀ : Rows K)
    (kwf : ∀ i, WellFounded ((· < ·) : K i → K i → Prop))
    (high : ∀ i (c : K i → (h : I) → h < i → K h → D), ∃ a b, a < b ∧ c a = c b)
    (P : I → Type) (enc : (i : I) → ((h : I) → h < i → Tags K h → P h → Rows K → Rows K → D) ↪ P i)
    (localPick : ∀ i (p : (h : I) → h < i → C) (φ : (I → C) → P i), ∃ c,
      ∀ y, y i = c → (∀ h (e : h < i), y h = p h e) → ∀ g : Tags K i,
        ∃ r : I → C, r i ≠ c ∧ (∀ h (e : h < i), r h = p h e) ∧
          (M.step (M.role (r i)) (M.role c) ∧ M.ptr i c (M.role (r i)) = r ∧ M.tag i c (M.role (r i)) = g) ∧ φ r = φ y)
    (q : Vert K C → Vert K C → D) :
    ∃ u v z, M.graph.Adj u v ∧ M.graph.Adj v z ∧ M.graph.Adj u z ∧ q u v = q u z ∧ q v z = q u z := by
  classical
  obtain ⟨b,r₀,phys,stab⟩ := physical_spine wf c₀ (Tags K) P
    (fun i c r g ↦ M.step (M.role (r i)) (M.role c) ∧ M.ptr i c (M.role (r i)) = r ∧ M.tag i c (M.role (r i)) = g)
    enc localPick (fun a s b t ↦ q (a,s) (b,t))
  let F (i : I) (T : Tags K i) (s t : Rows K) := q (r₀ i T,s) (b,t)
  obtain ⟨x,v,T,row,eq⟩ := row_path wf K kwf x₀ high F
  let r (i : I) := r₀ i (T i)
  have valid (i : I) : Valid i (T i) :=
    ⟨fun a ↦ ((row i).2.2.1 a).1,fun a b h e ↦
      (((row i).2.2.1 a).2 h e).trans (((row i).2.2.1 b).2 h e).symm⟩
  have dir (i : I) (y : I → C) (same : ∀ h ≤ i, y h = b h) (s t : Rows K)
      (ne : s ≠ t) (mem : t ∈ Set.range (T i)) : M.Dir i (r i,s) (y,t) := by
    obtain ⟨st,pt,tg⟩ := (phys i (T i)).2.2
    have e := same i le_rfl
    refine ⟨fun h hh ↦ ((phys i (T i)).2.1 h hh).trans (same h hh.le).symm,?_,?_,?_,?_,ne⟩
    · change M.step (M.role (r i i)) (M.role (y i)); rw [e]; exact st
    · change M.ptr i (y i) (M.role (r i i)) = r i; rw [e]; exact pt
    · change Valid i (M.tag i (y i) (M.role (r i i))); rw [e,tg]; exact valid i
    · change t ∈ Set.range (M.tag i (y i) (M.role (r i i))); rw [e,tg]; exact mem
  let z : Vert K C := (b,x)
  let xx (i j : I) : Vert K C := (r j,v i)
  have sp (i j : I) : M.graph.Adj (xx i j) z := by
    refine Or.inl ⟨j,dir j b (fun _ _ ↦ rfl) (v i) x ?_ ⟨x j,(row j).2.2.2.1⟩⟩
    exact fun e ↦ (row i).1.ne (congrFun e i)
  have sh (h i j : I) (hi : h < i) (ij : i < j) : M.graph.Adj (xx h i) (xx i j) := by
    refine Or.inl ⟨i,dir i (r j) (fun k hk ↦ (phys j (T j)).2.1 k (hk.trans_lt ij))
      (v h) (v i) ?_ ⟨v i i,(row i).2.2.2.2⟩⟩
    exact fun e ↦ (row h).1.ne ((congrFun e h).trans ((row i).2.1 h hi))
  obtain ⟨h,i,j,hi,ij,ec⟩ := shift_collision large (fun i j ↦ q (xx i j) z)
  exact ⟨xx h i,xx i j,z,sh h i j hi ij,sp i j,sp h i,
    (stab i j ij (T i) (T j) (v h) (v i)).trans (eq h i hi),ec.symm⟩

end E595TaggedFocus.Data

/-! ## E595TaggedResult -/

namespace E595TaggedFocus

/-- A K₄-free infinite host for every palette, even when q gives independent
values to the two orientations (the monochromatic triple is coherently ordered). -/
theorem tagged_arrow (D : Type) :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ q : V → V → D, ∃ u v z, G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧
        q u v = q u z ∧ q v z = q u z := by
  classical
  let I := Box (Set (Set D))
  let i₀ : I := ⟨∅⟩
  obtain ⟨io,iw⟩ := exists_wellFoundedLT I
  let : LinearOrder I := io
  obtain ⟨K,o,kw,⟨x₀⟩,kh⟩ := row_sizes (I := I) iw.wf D
  let (i : I) : LinearOrder (K i) := o i
  obtain ⟨P,⟨enc⟩⟩ := profile_sizes (I := I) iw.wf (Tags K) (Rows K) D
  obtain ⟨A,r,⟨a₀⟩,rwf,ir,asym,tf,hh⟩ := roles (Tags K) P
  obtain ⟨C,M,c₀,inf,eq,pack⟩ := coded i₀ K x₀ a₀ r ir asym tf
  have refl := M.reflector c₀ x₀ (eq ▸ rwf) pack P (eq ▸ hh)
  exact ⟨Vert K C,inf,M.graph,M.no_four iw.wf,M.arrow (largeBox D) iw.wf c₀ x₀ kw kh P enc refl⟩

/-- Erdős 595 with the countable-cover definition written out, and no
imports from Submission. -/
theorem tagged_not_cover.{z} :
    ∃ (V : Type z) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  obtain ⟨V,inf,G,k4,mono⟩ := tagged_arrow ℕ
  let : Infinite V := inf
  let W := ULift.{z} V
  let e : W ≃ V := Equiv.ulift
  let G' := G.comap e
  have k4' : G'.CliqueFree 4 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Iso.comap e G).toEmbedding.isContained k4
  have arrow (q : W → W → ℕ) : ∃ u v z, G'.Adj u v ∧ G'.Adj v z ∧ G'.Adj u z ∧
      q u v = q u z ∧ q v z = q u z := by
    obtain ⟨u,v,z,hu,hv,hz,eq₁,eq₂⟩ := mono (fun u v ↦ q ⟨u⟩ ⟨v⟩)
    exact ⟨⟨u⟩,⟨v⟩,⟨z⟩,hu,hv,hz,eq₁,eq₂⟩
  refine ⟨W,inferInstance,G',k4',?_⟩
  rintro ⟨H,h3,eg⟩
  have covered (u v : W) (e : G'.Adj u v) : ∃ i, (H i).Adj u v := by
    rwa [eg,SimpleGraph.iSup_adj] at e
  let q (u v : W) := if e : G'.Adj u v then (covered u v e).choose else 0
  have hit {u v : W} (e : G'.Adj u v) : (H (q u v)).Adj u v := by
    simpa [q,e] using (covered u v e).choose_spec
  obtain ⟨u,v,z,euv,evz,euz,cuv,cvz⟩ := arrow q
  exact h3 (q u z) {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨cuv ▸ hit euv,hit euz,cvz ▸ hit evz⟩)

end E595TaggedFocus

#print axioms E595TaggedFocus.tagged_arrow
#print axioms E595TaggedFocus.tagged_not_cover
