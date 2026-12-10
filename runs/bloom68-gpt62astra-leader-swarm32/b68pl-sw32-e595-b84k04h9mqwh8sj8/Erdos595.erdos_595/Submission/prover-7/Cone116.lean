import Mathlib

/-!
# A cone Ramsey lemma for a lexicographic product

For any size of hue palette there is an unrestricted graph whose every edge
coloring gives a monochromatic star on a vertex set inducing a triangle-free
graph, on which the edges of that same hue are uncountably chromatic.
-/
namespace E595Cone116
open Set SimpleGraph
universe u

private structure Alphabet where
  X : Type u
  T : SimpleGraph X
  x0 : X
  tf : ∀ a b c, T.Adj a b → T.Adj a c → ¬ T.Adj b c

private structure Arc (L : Type u) [LinearOrder L] where
  lo : L
  hi : L
  lt : lo < hi

private structure Carrier (C : Type u) where
  val : Set (Set C)

private theorem largeAlph (C : Type u) :
    ∃ A : Alphabet.{u}, ∀ f : A.X → C, ∃ a b, A.T.Adj a b ∧ f a = f b := by
  classical
  let L := Carrier C
  let o := (exists_wellFoundedLT L).choose
  letI : LinearOrder L := o
  let T : SimpleGraph (Arc L) := {
    Adj := fun x y => x.hi = y.lo ∨ y.hi = x.lo
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => x.lt.ne' (h.elim id id)⟩ }
  have h01 : (⟨∅⟩ : Carrier C) ≠ ⟨{∅}⟩ := by
    intro he; have : (∅ : Set (Set C)) = {∅} := congrArg Carrier.val he; simpa using this
  obtain ⟨w₀⟩ : Nonempty (Arc L) := by
    rcases lt_or_gt_of_ne h01 with p|p <;> exact ⟨⟨_,_,p⟩⟩
  let A : Alphabet.{u} := {
    X := Arc L
    T := T
    x0 := w₀
    tf := by
      intro x y z
      change _ ∨ _ → _ ∨ _ → ¬ (_ ∨ _)
      have := x.lt; have := y.lt; have := z.lt
      grind }
  refine ⟨A, ?_⟩
  intro f
  let F (j : L) : Set C := {s | ∃ (i : L) (h : i < j), f ⟨i,j,h⟩ = s}
  by_contra! hh
  apply Function.cantor_injective (fun s => F ⟨s⟩)
  suffices hi : Function.Injective F by exact hi.comp (fun _ _ h => congrArg Carrier.val h)
  intro i j eq
  have key (i j : L) (hij : i < j) : F i ≠ F j := by
    intro e
    let b : Arc L := ⟨i,j,hij⟩
    have hb : f b ∈ F j := ⟨i,hij,rfl⟩
    rw [←e] at hb
    obtain ⟨k,hki,he⟩ := hb
    exact (hh ⟨k,i,hki⟩ b (Or.inl rfl)) he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (key _ _ h eq)
  · exact h
  · exact False.elim (key _ _ h eq.symm)

private def Branch {I : Type u} (A : I → Alphabet.{u}) := (i : I) → (A i).X

private def lexG {I : Type u} [LT I] (A : I → Alphabet.{u}) : SimpleGraph (Branch A) where
  Adj x y := ∃ i : I, (∀ j < i, x j = y j) ∧ (A i).T.Adj (x i) (y i)
  symm := ⟨by rintro x y ⟨i,hs,ht⟩; exact ⟨i,fun j h => (hs _ h).symm, ht.symm⟩⟩
  loopless := ⟨by rintro x ⟨i,-,ht⟩; exact ht.ne rfl⟩

private theorem slot_adj {I : Type u} [LinearOrder I] {A : I → Alphabet.{u}} {i : I}
    (v : (A i).X → Branch A) (hs : ∀ p q j, j < i → v p j = v q j) (hslot : ∀ p, v p i=p)
    {p q : (A i).X} : (lexG A).Adj (v p) (v q) ↔ (A i).T.Adj p q := by
  constructor
  · rintro ⟨j,hj,h⟩
    rcases lt_trichotomy j i with hji|rfl|hij
    · exact False.elim (h.ne (hs p q j hji))
    · simpa only [hslot] using h
    · have he : p=q := by simpa only [hslot] using hj i hij
      exact False.elim (h.ne <| he ▸ rfl)
  · exact fun h => ⟨i,hs _ _,by simpa only [hslot] using h⟩

private def Rich {V K Y : Type u} (G : SimpleGraph V) (h : V → V → K)
    (C : Set V) (trace : V → Y) (g : Y) (n : K) : Prop :=
  ∃ S : Set V, (∀ x∈S, x∈C ∧ trace x=g) ∧
    (∀ a∈S, ∀ b∈S, ∀ c∈S, G.Adj a b → G.Adj a c → ¬ G.Adj b c) ∧
    (∀ f : V→ℕ, ∃ a∈S, ∃ b∈S, G.Adj a b ∧ h a b=n ∧ f a=f b)

private theorem library {I K Y : Type u} [LinearOrder I] {A : I→Alphabet.{u}} (i : I)
    (h : Branch A → Branch A → K) (hsymm : ∀ x y, h x y=h y x)
    (C : Set (Branch A)) (hs : ∀ x∈C, ∀ y∈C, ∀ j < i, x j=y j)
    (trace : Branch A→Y)
    (hbig : ∀ f : (A i).X → Y × (K→ℕ), ∃ a b, (A i).T.Adj a b ∧ f a=f b) :
    ∃ p : (A i).X, ∃ D : (A i).X → Branch A, ∀ b∈C, b i=p →
      ∃ q, (lexG A).Adj (D q) b ∧ Rich (lexG A) h C trace (trace b) (h (D q) b) := by
  classical
  let X := (A i).X
  obtain ⟨o,w⟩ := exists_wellFoundedLT X
  letI : LinearOrder X := o
  letI : WellFoundedLT X := w
  let Good (x y : Branch A) := (lexG A).Adj x y ∧ Rich (lexG A) h C trace (trace y) (h x y)
  change ∃ (p : X) (D : X→Branch A), ∀ b∈C, b i=p → ∃ q, Good (D q) b
  by_contra hn
  push Not at hn
  have bad (p : X) (D : X→Branch A) : ∃ b∈C, b i=p ∧ ∀ q, ¬Good (D q) b := hn p D
  let step (p : X) (rec : ∀ q : X, q<p → Branch A) :=
    (bad p (fun q => if h : q<p then rec q h else fun j => (A j).x0)).choose
  let v : X → Branch A := wellFounded_lt.fix step
  have hv (p : X) : v p ∈ C ∧ v p i=p ∧ ∀ q < p, ¬Good (v q) (v p) := by
    let D : X → Branch A := fun q => if h : q<p then v q else fun j => (A j).x0
    have hd (q : X) (hq : q<p) : D q = v q := by simp [D,hq]
    have hvp : v p=(bad p D).choose := wellFounded_lt.fix_eq step p
    obtain ⟨hb,he,hnot⟩ := (bad p D).choose_spec
    refine ⟨hvp ▸ hb,hvp ▸ he,fun q hq => ?_⟩
    simpa only [hd q hq,hvp] using hnot q
  have hvadj (p q : X) : (lexG A).Adj (v p) (v q) ↔ (A i).T.Adj p q :=
    slot_adj _ (fun p q => hs _ (hv p).1 _ (hv q).1) (fun p => (hv p).2.1)
  let S (g : Y) : Set (Branch A) := {x | ∃ p : X, x=v p ∧ trace x=g}
  have hcover (g : Y) (n : K) (hbad : ¬Rich (lexG A) h C trace g n) :
      ∃ f : Branch A→ℕ, ∀ a∈S g, ∀ b∈S g, (lexG A).Adj a b → h a b=n → f a≠f b := by
    by_contra! hno
    apply hbad
    refine ⟨S g,?_,?_,?_⟩
    · rintro _ ⟨p,rfl,he⟩; exact ⟨(hv p).1,he⟩
    · rintro _ ⟨a,rfl,-⟩ _ ⟨b,rfl,-⟩ _ ⟨c,rfl,-⟩ hab hac hbc
      exact (A i).tf a b c ((hvadj _ _).1 hab) ((hvadj _ _).1 hac) ((hvadj _ _).1 hbc)
    · exact hno
  let tag (g : Y) (n : K) : Branch A → ℕ := if h : ¬ Rich (lexG A) h C trace g n then (hcover g n h).choose else fun _ => 0
  let encode (p : X) := (trace (v p), fun n => tag (trace (v p)) n (v p))
  obtain ⟨a,b,hab,he⟩ := hbig encode
  have pair (a b : X) (hlt : a<b) (hab : (A i).T.Adj a b) (he : encode a=encode b) : False := by
    have hg : trace (v a)=trace (v b) := congrArg Prod.fst he
    let n := h (v a) (v b)
    have ht : tag (trace (v a)) n (v a) = tag (trace (v b)) n (v b) := congrFun (congrArg Prod.snd he) n
    have hnR : ¬Rich (lexG A) h C trace (trace (v b)) n :=
      fun hr => (hv b).2.2 a hlt ⟨(hvadj a b).2 hab,hr⟩
    rw [hg] at ht
    simp only [tag, dif_pos hnR] at ht
    exact (hcover _ _ hnR).choose_spec _ ⟨a,rfl,hg⟩ _ ⟨b,rfl,rfl⟩ ((hvadj a b).2 hab) rfl ht
  rcases lt_or_gt_of_ne hab.ne with h|h
  · exact pair _ _ h hab he
  · exact pair _ _ h hab.symm he.symm

private abbrev Profile {I : Type u} [LT I] (K : Type u) (i : I)
    (rec : ∀ j, j < i → Alphabet.{u}) := (j : {j // j < i}) → (rec j j.2).X → Option K

private abbrev CoordColors {I : Type u} [LT I] (K : Type u) (i : I)
    (rec : ∀ j, j < i → Alphabet.{u}) := Profile K i rec × (K → ℕ)

private theorem alphs {I : Type u} [LT I] [WellFoundedLT I] (K : Type u) :
    ∃ A : I → Alphabet.{u}, ∀ i, ∀ f : (A i).X → CoordColors K i (fun j _ => A j),
      ∃ a b, (A i).T.Adj a b ∧ f a=f b := by
  classical
  let mk (i : I) (rec : ∀ j, j < i → Alphabet.{u}) := (largeAlph (CoordColors K i rec)).choose
  let A : I → Alphabet.{u} := wellFounded_lt.fix mk
  refine ⟨A, ?_⟩
  intro i
  have hEq : A i = mk i (fun j _ => A j) := wellFounded_lt.fix_eq mk i
  rw [hEq]; exact (largeAlph _).choose_spec

private abbrev Move {I : Type u} (A : I → Alphabet.{u}) (i : I) := (A i).X × ((A i).X → Branch A)
private abbrev Hist {I : Type u} [LT I] (A : I → Alphabet.{u}) (i : I) := ∀ j, j < i → Move A j

private def Cyl {I : Type u} [LT I] {A : I → Alphabet.{u}} (i : I) (rec : Hist A i) : Set (Branch A) :=
  {b | ∀ j (hj : j < i), b j=(rec j hj).1}

private noncomputable def trc {I K : Type u} [LT I] {A : I → Alphabet.{u}}
    (h : Branch A → Branch A → K) (i : I) (rec : Hist A i) (b : Branch A) :
    Profile K i (fun j _ => A j) := by
  classical
  exact fun j q => if (lexG A).Adj ((rec j j.2).2 q) b then some (h ((rec j j.2).2 q) b) else none

private theorem getMove {I K : Type u} [LinearOrder I] {A : I → Alphabet.{u}}
    (hb : ∀ i, ∀ f : (A i).X → CoordColors K i (fun j _ => A j), ∃ a b, (A i).T.Adj a b ∧ f a=f b)
    (h : Branch A → Branch A → K) (hsym : ∀ a b, h a b=h b a) (i : I) (rec : Hist A i) :
    ∃ m : Move A i, ∀ b∈Cyl i rec, b i=m.1 →
      ∃ q, (lexG A).Adj (m.2 q) b ∧ Rich (lexG A) h (Cyl i rec)
        (trc h i rec) (trc h i rec b) (h (m.2 q) b) := by
  have hs : ∀ x∈Cyl i rec, ∀ y∈Cyl i rec, ∀ j < i, x j=y j := by
    intro x hx y hy j hj
    exact (hx _ hj).trans (hy _ hj).symm
  obtain ⟨p,D,hm⟩ := library i h hsym (Cyl i rec) hs (trc h i rec) (hb i)
  exact ⟨(p,D),hm⟩

def ConeOutcome {V K : Type u} (G : SimpleGraph V) (h : V → V → K) : Prop :=
  ∃ (t : V) (S : Set V) (n : K),
    (∀ x ∈ S, G.Adj t x ∧ h t x=n) ∧
    (∀ a∈S, ∀ b∈S, ∀ c∈S, G.Adj a b → G.Adj a c → ¬ G.Adj b c) ∧
    (∀ f : V → ℕ, ∃ a∈S, ∃ b∈S, G.Adj a b ∧ h a b=n ∧ f a=f b)

private theorem cone_aux {I K : Type u} [LinearOrder I] [WellFoundedLT I] {A : I → Alphabet.{u}}
    (hb : ∀ i, ∀ f : (A i).X → CoordColors K i (fun j _ => A j), ∃ a b, (A i).T.Adj a b ∧ f a=f b)
    (hI : ∀ f : I → K, ¬ Function.Injective f)
    (h : Branch A → Branch A → K) (hsym : ∀ a b, h a b=h b a) : ConeOutcome (lexG A) h := by
  classical
  let step (i:I) (rec:Hist A i) := (getMove hb h hsym i rec).choose
  let run : ∀ i, Move A i := wellFounded_lt.fix step
  let bstar : Branch A := fun i => (run i).1
  have hit (i : I) : ∃ q, (lexG A).Adj ((run i).2 q) bstar ∧
      Rich (lexG A) h (Cyl i (fun j _ => run j)) (trc h i (fun j _ => run j))
        (trc h i (fun j _ => run j) bstar) (h ((run i).2 q) bstar) := by
    have he : run i=step i (fun j _ => run j) := wellFounded_lt.fix_eq step i
    have hs : bstar ∈ Cyl i (fun j _ => run j) := fun _ _ => rfl
    exact (getMove hb h hsym i (fun j _ => run j)).choose_spec bstar hs (congrArg Prod.fst he) |>.imp fun q hq => by simpa only [he] using hq
  choose q hadj hr using hit
  let n (i : I) := h ((run i).2 (q i)) bstar
  have dup : ∃ i j, i < j ∧ n i=n j := by
    by_contra! hh
    apply hI n; intro a b he
    rcases lt_trichotomy a b with hab | heq | hba
    · exact False.elim (hh a b hab he)
    · exact heq
    · exact False.elim (hh b a hba he.symm)
  obtain ⟨i,j,hij,hc⟩ := dup
  obtain ⟨S,hS,htf,hχ⟩ := hr j
  refine ⟨(run i).2 (q i),S,n j,?_,htf,hχ⟩
  intro x hx
  have he := congrFun (congrFun (hS x hx).2 (⟨i,hij⟩ : {i':I // i' < j})) (q i)
  simp only [trc, if_pos (hadj i)] at he
  split at he
  · exact ⟨by assumption,(Option.some.inj he).trans hc⟩
  · contradiction

private structure Idx (K : Type u) where
  vals : Set K

theorem exists_cone (K : Type u) : ∃ (V : Type u) (G : SimpleGraph V),
    ∀ h : V → V → K, (∀ a b, h a b=h b a) → ConeOutcome G h := by
  classical
  let I := Idx K
  obtain ⟨o,w⟩ := exists_wellFoundedLT I
  let _ := o
  let _ := w
  obtain ⟨A,hb⟩ := alphs (I := I) K
  refine ⟨Branch A,lexG A,fun h hs => cone_aux hb ?_ h hs⟩
  intro f hi
  exact Function.cantor_injective (fun S => f ⟨S⟩) (hi.comp (fun _ _ hh => congrArg Idx.vals hh))

end E595Cone116
