import Submission.ProgrammableFlags

/-!
# Realizing the flags by edges of one graph

A vertex carries a time, a history of assignments at earlier times, a row, and a
name. An assignment injectively encodes tokens as names for each row. On an edge,
the later endpoint extends the earlier history and decodes the earlier name to a
legal flag. Thus in a clique each earlier vertex supplies *one and the same token*
to all its successors. A four-clique would give the six flags excluded in part I.

For a given coloring we construct a single compatible history (`catRun`). At a time
and row, the available names outnumber the possible color reports on earlier
representatives: choose a packet of names with identical reports, then assign the
tokens to distinct names in it. The resulting color of an edge between representatives
does not depend on the upper token. Three times with identical flag-color tables
therefore turn the three flags of `flag_arrow` into an actual monochromatic triangle.
-/
namespace Programmable595
open Set Function SimpleGraph
noncomputable section

/-- The generalized Erdős--Rado triangle argument via a set of well-founded trees. -/
private abbrev Code (P : Type) := WType (fun s : Set P => s)
private def choosePoint {V P : Type} [Nonempty V] (c : V → V → P) (s : Set P) (g : s → V) : V := by
  classical
  exact if h : ∃ y, ∀ a : s, g a ≠ y ∧ c (g a) y = a.val then h.choose else Classical.arbitrary V
private def evaluate {V P : Type} [Nonempty V] (c : V → V → P) : Code P → V :=
  WType.elim V (fun p => choosePoint c p.1 p.2)
private theorem choosePoint_spec {V P} [Nonempty V] {c : V → V → P} {s : Set P} {g : s → V}
    (hy : ∃ y, ∀ a : s, g a ≠ y ∧ c (g a) y = a.val) (a : s) :
    g a ≠ choosePoint c s g ∧ c (g a) (choosePoint c s g) = a.val := by
  rw [choosePoint,dif_pos hy]; exact hy.choose_spec a
private theorem threeUnordered {P : Type} (c : Set (Code P) → Set (Code P) → P) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x z = c y z := by
  classical
  obtain ⟨z,hz⟩ : ∃ z, ∀ t, evaluate c t ≠ z := by simpa [Surjective] using cantor_surjective (evaluate c)
  let s := range (fun t => c (evaluate c t) z)
  have hi (a : s) : ∃ t, c (evaluate c t) z = a.val := a.2
  choose g hg using hi
  let t : Code P := WType.mk s g
  let m : s := ⟨c (evaluate c t) z,t,rfl⟩
  obtain ⟨ne,eq⟩ := choosePoint_spec (c := c) (g := fun a => evaluate c (g a))
    ⟨z,fun a => ⟨hz _,hg a⟩⟩ m
  exact ⟨evaluate c (g m),evaluate c t,z,ne,hz _,hz _,eq.trans (hg m).symm,hg m⟩

def Clock (P : Type) := Set (Code (Bool × P))
theorem three_times {P : Type} [LinearOrder (Clock P)] (g : Clock P → Clock P → P) :
    ∃ i j k, i < j ∧ j < k ∧ g i j = g i k ∧ g i k = g j k := by
  classical
  let c (x y : Clock P) := (decide (x < y), if x < y then g x y else g y x)
  obtain ⟨x,y,z,nxy,_nxz,nyz,e₁,e₂⟩ : ∃ x y z : Clock P, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x z = c y z := threeUnordered c
  have d₁ := congrArg Prod.fst e₁
  have d₂ := congrArg Prod.fst e₂
  have s₁ := congrArg Prod.snd e₁
  have s₂ := congrArg Prod.snd e₂
  by_cases xy : x < y
  · have xz : x < z := by simpa [c,xy] using d₁.symm
    have yz : y < z := by simpa [c,xz] using d₂.symm
    exact ⟨x,y,z,xy,yz,by simpa [c,xy,xz] using s₁,by simpa [c,xz,yz] using s₂⟩
  · have xz : ¬x < z := by simpa [c,xy] using d₁.symm
    have yz : ¬y < z := by simpa [c,xz] using d₂.symm
    exact ⟨z,y,x,(lt_or_gt_of_ne nyz).resolve_left yz,(lt_or_gt_of_ne nxy).resolve_left xy,
      by simpa [c,xz,yz] using s₂.symm,by simpa [c,xy,xz] using s₁.symm⟩

/-- A type of names with a large constant fiber for each report; the extra ℕ gives an
explicit infinite set of vertices regardless of other parameters. -/
abbrev Names (S T : Type) := Set ((Σ _ : S, T) ⊕ ℕ)
theorem packet {T S : Type} (f : Names S T → S) : ∃ e : T ↪ Names S T, ∀ t v, f (e t) = f (e v) := by
  classical
  have hex : ∃ s, Nonempty (T ↪ {m // f m = s}) := by
    by_contra hf
    let b (s : S) : {m // f m = s} ↪ T := ((Embedding.total T _).resolve_left (fun he => hf ⟨s,he⟩)).some
    let e : Names S T ↪ Σ s : S, {m // f m = s} :=
      ⟨fun m => ⟨f m,⟨m,rfl⟩⟩,fun x y eq => congrArg (fun (p : Σ s : S, {m // f m = s}) => p.2.val) eq⟩
    let d : Names S T ↪ ((Σ _ : S, T) ⊕ ℕ) := (e.trans ((Function.Embedding.refl _).sigmaMap b)).trans (.inl)
    exact cantor_injective d d.injective
  obtain ⟨s,⟨b⟩⟩ := hex
  exact ⟨b.trans (Embedding.subtype _),fun t v => (b t).2.trans (b v).2.symm⟩

abbrev Assign (R T M : Type) := R → (T ↪ M)
structure Vertex (B R T M : Type) [LT B] where
  time : B
  hist : (k : B) → k < time → Assign R T M
  row : R
  name : M

section Host
variable {B R T M : Type} [LinearOrder B] (rel : R → R → T → Prop)
local notation "V" => Vertex B R T M

def Arc (x y : V) := ∃ xy : x.time < y.time,
    (∀ k (kx : k < x.time), y.hist k (kx.trans xy) = x.hist k kx) ∧
    ∃ t, (y.hist x.time xy x.row) t = x.name ∧ rel x.row y.row t

def host : SimpleGraph V where
  Adj x y := Arc rel x y ∨ Arc rel y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro x (⟨lt,_⟩|⟨lt,_⟩) <;> exact lt.false⟩

private theorem arcUp {x y : V} (adj : (host rel).Adj x y) (xy : x.time < y.time) : Arc rel x y :=
  adj.resolve_right (fun ⟨yx,_⟩ => lt_asymm xy yx)
private theorem time_ne {x y : V} (adj : (host rel).Adj x y) : x.time ≠ y.time := by
  rcases adj with ⟨xy,_⟩|⟨yx,_⟩; exact xy.ne; exact yx.ne.symm

def NoSix {R T : Type} (rel : R → R → T → Prop) := ∀ a b c d t v w, rel a b t → rel a c t →
  rel a d t → rel b c v → rel b d v → rel c d w → False

private theorem six_arcs (n6 : NoSix rel) (a b c d : V)
    (ab' : Arc rel a b) (ac' : Arc rel a c) (ad' : Arc rel a d)
    (bc' : Arc rel b c) (bd' : Arc rel b d) (cd' : Arc rel c d) : False := by
  obtain ⟨ab,_,t₀,hab,fab⟩ := ab'
  obtain ⟨ac,_,t₁,hac,fac⟩ := ac'
  obtain ⟨ad,_,t,had,fad⟩ := ad'
  obtain ⟨bc,_,v₀,hbc,fbc⟩ := bc'
  obtain ⟨bd,copyB,v,hbd,fbd⟩ := bd'
  obtain ⟨cd,copyC,w,_,fcd⟩ := cd'
  have eq₀ : t₀ = t := (d.hist a.time ad a.row).injective (by rw [had,copyB a.time ab,hab])
  have eq₁ : t₁ = t := (d.hist a.time ad a.row).injective (by rw [had,copyC a.time ac,hac])
  have eqv : v₀ = v := (d.hist b.time bd b.row).injective (by rw [hbd,copyC b.time bc,hbc])
  exact n6 _ _ _ _ _ _ _ (eq₀ ▸ fab) (eq₁ ▸ fac) fad (eqv ▸ fbc) fbd fcd

theorem host_free (n6 : NoSix rel) : (host (B := B) (M := M) rel).CliqueFree 4 := by
  classical
  by_contra hn
  let e := topEmbeddingOfNotCliqueFree hn
  have adj {i j : Fin 4} (ne : i ≠ j) : (host rel).Adj (e i) (e j) := e.map_adj_iff.mpr ne
  let g (i : Fin 4) := (e i).time
  have inj : Injective g := by
    intro i j eq; by_contra ne; exact time_ne rel (adj ne) eq
  let f := Tuple.sort g
  have strict : StrictMono (g ∘ f) := (Tuple.monotone_sort g).strictMono_of_injective (inj.comp f.injective)
  have ar {i j : Fin 4} (lt : i < j) : Arc rel (e (f i)) (e (f j)) :=
    arcUp rel (adj (f.injective.ne lt.ne)) (strict lt)
  exact six_arcs rel n6 _ _ _ _ (ar (by decide : (0:Fin 4)<1)) (ar (by decide : (0:Fin 4)<2))
    (ar (by decide : (0:Fin 4)<3)) (ar (by decide : (1:Fin 4)<2)) (ar (by decide : (1:Fin 4)<3)) (ar (by decide : (2:Fin 4)<3))
end Host

section Catalog
variable {B R T K : Type} [LinearOrder B] [WellFoundedLT B] [Inhabited K]
local notation "S" => B → R → T → K
local notation "M" => Names S T
local notation "V" => Vertex B R T M
local notation "As" => Assign R T M

private def report (c : V → V → K) (i : B) (p : (j : B) → j < i → As) (r : R) (m : M) : S :=
  fun j a t => if hj : j < i then
    c ⟨j,(fun k hk => p k (hk.trans hj)),a,(p j hj a) t⟩ ⟨i,p,r,m⟩ else default

private def catRun (c : V → V → K) : B → As := wellFounded_lt.fix
  (fun i p r => (packet (report c i p r)).choose)
private theorem uniform (c : V → V → K) (i : B) (r : R) :
    let p := fun (j : B) (_ : j < i) => catRun c j
    ∀ t v, report c i p r (catRun c i r t) = report c i p r (catRun c i r v) := by
  let p := fun (j : B) (_ : j < i) => catRun c j
  have he : catRun c i r = (packet (report c i p r)).choose := by
    conv in catRun c i => rw [catRun,WellFounded.fix_eq]
    rfl
  dsimp only
  rw [he]; exact (packet (report c i p r)).choose_spec
private def rep (c : V → V → K) (i : B) (a : R) (t : T) : V :=
  ⟨i,(fun j _ => catRun c j),a,catRun c i a t⟩

theorem rep_const (c : V → V → K) {i j : B} (ij : i < j) (a r : R) (t v w : T) :
    c (rep c i a t) (rep c j r v) = c (rep c i a t) (rep c j r w) := by
  have eq := congrFun (congrFun (congrFun (uniform c j r v w) i) a) t
  simpa [rep,report,ij] using eq

theorem rep_adj (rel : R → R → T → Prop) (c : V → V → K) {i j : B} (ij : i < j)
    {a r : R} {t : T} (flag : rel a r t) (v : T) : (host rel).Adj (rep c i a t) (rep c j r v) :=
  Or.inl ⟨ij,(fun _ _ => rfl),t,rfl,flag⟩
end Catalog

def TriangleArrow {V : Type*} (G : SimpleGraph V) (K : Type*) := ∀ c : V → V → K,
  ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ c x y = c x z ∧ c x z = c y z

theorem realize {R T K : Type} [Nonempty R] [Inhabited T] [Inhabited K]
    (rel : R → R → T → Prop) (n6 : NoSix rel)
    (force : ∀ f : R → R → T → K, ∃ a b z t v, rel a b t ∧ rel a z t ∧ rel b z v ∧
       f a b t = f a z t ∧ f a z t = f b z v) :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧ TriangleArrow G K := by
  classical
  let B := Clock (R → R → T → K)
  obtain ⟨lo,hwf⟩ := exists_wellFoundedLT B
  let := lo
  let : WellFoundedLT B := hwf
  let S := B → R → T → K
  let M := Names S T
  let V := Vertex B R T M
  let e := (packet (fun _ : M => (default : S))).choose
  let y (n : ℕ) : V := ⟨(∅ : Set _),fun _ _ _ => e,Classical.arbitrary R,{Sum.inr n}⟩
  have inf : Infinite V := Infinite.of_injective y (by
    intro n m eq
    have hom := congrArg Vertex.name eq
    exact Sum.inr.inj (Set.singleton_injective hom))
  refine ⟨V,inf,host rel,host_free rel n6,?_⟩
  intro c
  let tab (i j : B) (a r : R) (t : T) := c (rep c i a t) (rep c j r default)
  obtain ⟨i,j,k,ij,jk,eq₁,eq₂⟩ := three_times tab
  obtain ⟨a,b,z,t,v,ab,az,bz,one,two⟩ := force (tab i j)
  refine ⟨rep c i a t,rep c j b v,rep c k z default,rep_adj rel c ij ab v,
    rep_adj rel c (ij.trans jk) az default,rep_adj rel c jk bz default,?_,?_⟩
  · calc
      _ = tab i j a b t := rep_const c ij a b t v default
      _ = tab i j a z t := one
      _ = tab i k a z t := by rw [eq₁]
  · change tab i k a z t = tab j k b z v
    rwa [← eq₂,← eq₁]

private def Heights (K : Type) := Set (Set K)

/-- The unrestricted graph partition theorem, for any given (inhabited) small palette. -/
theorem programmable_arrow (K : Type) [Inhabited K] :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧ TriangleArrow G K := by
  classical
  let I := Heights K
  obtain ⟨lo,hwf⟩ := exists_wellFoundedLT I
  let := lo
  let : WellFoundedLT I := hwf
  let D := Alph K I
  let : Nonempty (Row I D) := ⟨⟨fun _ => ∅,∅⟩⟩
  let : Inhabited (Token I D) := ⟨⟨(∅ : Set (Set K)),fun _ => ∅,fun _ => ∅⟩⟩
  exact realize (F (I := I) (D := D)) (flag_no_four (I := I) (D := D)) (flag_arrow (K := K) (fun f => cantor_injective f))

def CountableTriangleCover {V : Type*} (G : SimpleGraph V) :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

theorem noCover {V : Type*} {G : SimpleGraph V} (ar : TriangleArrow G ℕ) : ¬ CountableTriangleCover G := by
  classical
  rintro ⟨H,free,rfl⟩
  let c (x y : V) := if h : ∃ i, (H i).Adj x y then h.choose else 0
  have useEdge {x y : V} (h : (⨆ i, H i).Adj x y) : (H (c x y)).Adj x y := by
    have he := SimpleGraph.iSup_adj.mp h
    simpa only [c,dif_pos he] using he.choose_spec
  obtain ⟨x,y,z,xy,xz,yz,eq₁,eq₂⟩ := ar c
  exact free (c x z) {x,y,z} (is3Clique_triple_iff.mpr
    ⟨eq₁ ▸ useEdge xy,useEdge xz,eq₂.symm ▸ useEdge yz⟩)

universe u
/-- The universe-polymorphic Erdős 595 statement. Does not import Submission. -/
theorem erdos_595 : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬ CountableTriangleCover G := by
  classical
  obtain ⟨A,hi,G,h4,ha⟩ := programmable_arrow ℕ
  let e : A ↪ ULift.{u} A := Equiv.ulift.symm.toEmbedding
  refine ⟨ULift.{u} A,Infinite.of_injective e e.injective,G.map e,(cliqueFree_map_iff).2 h4,?_⟩
  rintro ⟨H,hH,eq⟩
  apply noCover ha
  refine ⟨fun i => (H i).comap e,fun i => (hH i).comap (SimpleGraph.Embedding.comap e (H i)).isContained,?_⟩
  rw [← comap_map_eq e G,eq]
  ext x y; simp only [comap_adj,iSup_adj]

end
end Programmable595
