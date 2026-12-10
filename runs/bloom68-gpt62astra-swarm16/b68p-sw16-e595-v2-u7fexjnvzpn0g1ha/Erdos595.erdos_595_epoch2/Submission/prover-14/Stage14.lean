import FormalConjecturesUtil

/-! # All-arcs virtual clique schedule -/

open Set Function
namespace Erdos595.Fusion14
noncomputable section
universe u

variable {I J K V : Type u} [LinearOrder I] [LinearOrder J]

abbrev Arc (I : Type*) [LT I] := {t : I × I // t.1 < t.2}

def first (e : Arc I) : I := e.1.1
def last (e : Arc I) : I := e.1.2

theorem first_lt_last (e : Arc I) : first e < last e := e.2

/-- No three increasing arcs are pairwise shift-related. -/
private theorem shiftNo3 (a b c : Arc I)
    (hab : last a = first b ∨ last b = first a) (hac : last a = first c ∨ last c = first a)
    (hbc : last b = first c ∨ last c = first b) : False := by
  have ha := first_lt_last a; have hb := first_lt_last b; have hc := first_lt_last c
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc|hbc <;> order

/-- A table of clones, all born at the same virtual sort, and the main/spare spoke apices. -/
structure Entry (I J K V : Type u) [LT I] where
  key : I → K
  clone : Arc I → (J → K) → V
  sp : I → V
  main : V

abbrev Past (I K V : Type u) [LT I] {J : Type u} [Preorder J] (z : J) := (x : Set.Iio z) → Entry I J K V

/-- Keys of a clone born at `x` have already been committed in the open interval `(x,z)`. -/
def Live {z : J} (h : Past I K V z) (x : Set.Iio z) (s : I) (k : J → K) : Prop :=
  ∀ (y : Set.Iio z), x.1 < y.1 → k y.1 = (h y).key s

private def prefixHist {z : J} (h : Past I K V z) (y : Set.Iio z) : Past I K V y.1 :=
  fun x => h ⟨x.1,x.2.trans y.2⟩

/-- Profile at a specified earlier sort; padded with 0 after the current stage. -/
def prevRow (d : V → V → ℕ) {z : J} (h : Past I K V z) (e : Arc I) (x : Set.Iio z) (k : J → K) (y : J) : ℕ :=
  if hy : y < z then d ((h x).clone e k) ((h ⟨y,hy⟩).sp (last e)) else 0

/-- Invariant proved at birth. Transfer of one old clone from the elected spare apex
to the main test cone respects its prior row and its final ray color. -/
structure Good (G : SimpleGraph V) (lev : V → J) (d : V → V → ℕ) (z : J) (h : Past I K V z) (g : Entry I J K V) : Prop where
  level : ∀ e k, lev (g.clone e k) = z
  inj : ∀ e k e' k', g.clone e k = g.clone e' k' → e=e' ∧ k=k'
  link : ∀ (x : Set.Iio z) (e f : Arc I) (k l : J → K), Live h x (last e) k → k z = g.key (last e) →
    (G.Adj ((h x).clone e k) (g.clone f l) ↔ last e = first f)
  row : ∀ (x : Set.Iio z) (e f : Arc I) (k l : J → K), last e = first f →
    d ((h x).clone e k) (g.clone f l) = d ((h x).clone e k) (g.sp (last e))
  transfer : ∀ (x : Set.Iio z) (e : Arc I) (k : J → K), Live h x (last e) k → k z = g.key (last e) →
    ∃ k' : J → K, Live h x (last e) k' ∧ k' z = g.key (last e) ∧
      prevRow d h e x k' = prevRow d h e x k ∧ G.Adj ((h x).clone e k') g.main ∧
      d ((h x).clone e k') g.main = d ((h x).clone e k) (g.sp (last e))

/-- Type used for the unary mask/spare lemma (independent of `K` and the host size). -/
abbrev Reports (I J : Type u) [LT I] := Arc I → J → Set ((J → ℕ) × ℕ)

def MaskLaw (I C K : Type u) := ∀ (p : I → (I → K) → C), ∃ v : I → K,
  ∀ i : I, ∃ b : I → K, (∀ j, b j = v j ↔ j = i) ∧ p i b = p i v

/-- Existence of enough homogeneous copies in one fresh level. No simultaneous-masks or
disjoint-batches hypothesis. -/
def Realize (G : SimpleGraph V) (lev : V → J) (d : V → V → ℕ) (D : Type u) :=
  ∀ z (S : Set V), (∀ a ∈ S, lev a < z) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c → False) →
    ∃ f : D ↪ V, (∀ b, lev (f b) = z) ∧
      (∀ b v, lev v < z → (G.Adj v (f b) ↔ v ∈ S)) ∧
      ∀ v : V, lev v < z → ∀ b b', d v (f b)=d v (f b')

/-- Indexing set of a cone batch. One default apex is reserved for spoke queries. -/
inductive Batch (I J K : Type u) [LT I]
| apex
| clone (e : Arc I) (k : J → K)

private def raySet {z : J} (h : Past I K V z) (u : I → K) : Set V :=
  {a | ∃ (x : Set.Iio z) (e : Arc I) (k : J → K), Live h x (last e) k ∧ k z=u (last e) ∧ a=(h x).clone e k}

private theorem rayLevel {z : J} {G : SimpleGraph V} {d : V → V → ℕ} {lev : V → J} {h : Past I K V z}
    (ok : ∀ y : Set.Iio z, Good G lev d y.1 (prefixHist h y) (h y))
    (u : I → K) : ∀ a∈raySet h u, lev a < z := by
  rintro a ⟨x,e,k,_,_,rfl⟩; rw [(ok x).level]; exact x.2

private theorem ray_iff {z : J} {G : SimpleGraph V} {d : V → V → ℕ} {lev : V → J} {h : Past I K V z}
    (ok : ∀ y : Set.Iio z, Good G lev d y.1 (prefixHist h y) (h y)) (u : I → K)
    (x : Set.Iio z) (e : Arc I) (k : J → K) :
    (h x).clone e k ∈ raySet h u ↔ Live h x (last e) k ∧ k z = u (last e) := by
  constructor
  · rintro ⟨y,f,l,hl,he,hh⟩
    have hxy : x.1 = y.1 := by simpa only [(ok _).level] using congrArg lev hh
    obtain rfl : x=y := Subtype.ext hxy
    obtain ⟨rfl,rfl⟩ := (ok x).inj _ _ _ _ hh
    exact ⟨hl,he⟩
  · exact fun t => ⟨x,e,k,t.1,t.2,rfl⟩

private theorem crossArc {z : J} {G : SimpleGraph V} {d : V → V → ℕ} {lev : V → J} {h : Past I K V z}
    (ok : ∀ y : Set.Iio z, Good G lev d y.1 (prefixHist h y) (h y))
    (nolev : ∀ a b, lev a = lev b → ¬G.Adj a b)
    (x y : Set.Iio z) (e f : Arc I) (k l : J → K) (hk : Live h x (last e) k) (hl : Live h y (last f) l)
    (H : G.Adj ((h x).clone e k) ((h y).clone f l)) : last e = first f ∨ last f = first e := by
  have aux {x y : Set.Iio z} {e f : Arc I} {k l : J → K} (xy : x.1 < y.1) (hk : Live h x (last e) k)
      (H : G.Adj ((h x).clone e k) ((h y).clone f l)) : last e = first f := by
    exact ((ok y).link ⟨x.1,xy⟩ e f k l (fun i hi => hk ⟨i.1,i.2.trans y.2⟩ hi) (hk y xy)).mp H
  rcases lt_trichotomy x.1 y.1 with t|t|t
  · exact Or.inl (aux t hk H)
  · exact (nolev _ _ (((ok x).level e k).trans (t.trans ((ok y).level f l).symm)) H).elim
  · exact Or.inr (aux t hl H.symm)

private theorem rayNo3 {z : J} {G : SimpleGraph V} {d : V → V → ℕ} {lev : V → J} {h : Past I K V z}
    (ok : ∀ y : Set.Iio z, Good G lev d y.1 (prefixHist h y) (h y))
    (nolev : ∀ a b, lev a = lev b → ¬ G.Adj a b) (u : I → K) :
    ∀ a ∈ raySet h u, ∀ b ∈ raySet h u, ∀ c ∈ raySet h u, G.Adj a b → G.Adj a c → G.Adj b c → False := by
  rintro a ⟨x,e,k,hk,_,rfl⟩ b ⟨y,f,l,hl,_,rfl⟩ c ⟨w,g,m,hm,_,rfl⟩ hab hac hbc
  exact shiftNo3 e f g (crossArc ok nolev _ _ _ _ _ _ hk hl hab) (crossArc ok nolev _ _ _ _ _ _ hk hm hac)
    (crossArc ok nolev _ _ _ _ _ _ hl hm hbc)

private theorem grow {G : SimpleGraph V} {lev : V → J} {d : V → V → ℕ}
    (hm : MaskLaw I (Reports I J) K) (hr : Realize G lev d (Batch I J K))
    (nolev : ∀ a b, lev a=lev b → ¬ G.Adj a b) (z : J) (h : Past I K V z)
    (ok : ∀ y : Set.Iio z, Good G lev d y.1 (prefixHist h y) (h y)) : ∃ g, Good G lev d z h g := by
  classical
  let masks := raySet h
  have rr (S : range masks) := hr z S.1 (by rcases S with ⟨_,u,rfl⟩; exact rayLevel ok u)
    (by rcases S with ⟨_,u,rfl⟩; exact rayNo3 ok nolev u)
  choose batch hlev hadj hd using rr
  let idx (u : I→K) : range masks := ⟨masks u,mem_range_self u⟩
  let F (u : I→K) := batch (idx u)
  have adjF (u : I→K) (b) {v} (hv : lev v<z) : G.Adj v (F u b) ↔ v∈raySet h u := hadj (idx u) b v hv
  have ovF {u v : I→K} {a b} (he : F u a=F v b) : F u = F v := by
    apply congrArg batch
    apply Subtype.ext
    ext w
    constructor
    · intro hw
      have hz := rayLevel ok u w hw
      exact (adjF v b hz).mp (he ▸ (adjF u a hz).mpr hw)
    · intro hw
      have hz := rayLevel ok v w hw
      exact (adjF u a hz).mp (he.symm ▸ (adjF v b hz).mpr hw)
  let tab (i : I) (u : I → K) : Reports I J := fun e x => if hx : x < z then
    {pn | ∃ k, Live h ⟨x,hx⟩ (last e) k ∧ k z=u i ∧
      prevRow d h e ⟨x,hx⟩ k = pn.1 ∧ d ((h ⟨x,hx⟩).clone e k) (F u .apex) = pn.2} else ∅
  obtain ⟨key,hm'⟩ := hm tab
  choose spare hagree htab using hm'
  let g : Entry I J K V := ⟨key, fun e k => F (spare (first e)) (.clone e k),
    fun s => F (spare s) .apex, F key .apex⟩
  refine ⟨g, ⟨?_,?_,?_,?_,?_⟩⟩
  · exact fun e k => hlev (idx (spare (first e))) (.clone e k)
  · intro e k e' k' he
    change F (spare (first e)) (.clone e k) = F (spare (first e')) (.clone e' k') at he
    rw [ovF he] at he
    exact Batch.clone.inj ((F _).injective he)
  · intro x e f k l hal hkey
    have hz : lev ((h x).clone e k) < z := ((ok x).level _ _) ▸ x.2
    rw [show g.clone f l = F (spare (first f)) (.clone f l) from rfl, adjF _ _ hz, ray_iff ok]
    exact ⟨fun ⟨_,ha⟩ => (hagree (first f) (last e)).1 (ha.symm.trans hkey),
      fun he => ⟨hal,hkey.trans ((hagree (first f) (last e)).2 he).symm⟩⟩
  · intro x e f k l hef
    dsimp only [g]
    rw [hef]
    exact hd (idx (spare (first f))) _ (((ok x).level _ _) ▸ x.2) _ _
  · intro x e k hk hkz
    let s := last e
    let pn := (prevRow d h e x k, d ((h x).clone e k) (F (spare s) .apex))
    have xx : x.1 < z := x.2
    have hp : pn ∈ tab s (spare s) e x.1 := by
      simp only [tab, dif_pos xx, mem_ofPred_eq]
      exact ⟨k,hk,hkz.trans ((hagree s s).2 rfl).symm,rfl,rfl⟩
    change pn ∈ (tab s (spare s)) e x.1 at hp
    rw [htab s] at hp
    simp only [tab, dif_pos xx, mem_ofPred_eq] at hp
    obtain ⟨k',hk',hkz',hrow,hfinal⟩ := hp
    refine ⟨k',hk',hkz',hrow,?_,hfinal⟩
    exact (adjF key .apex (((ok x).level _ _) ▸ x.2)).2 ⟨x,e,k',hk',hkz',rfl⟩

/-- Carry out the construction along an arbitrary well-order of virtual sorts. -/
private theorem construct [WellFoundedLT J] [Inhabited V] [Inhabited K]
    {G : SimpleGraph V} {lev : V → J} {d : V → V → ℕ}
    (hm : MaskLaw I (Reports I J) K) (hr : Realize G lev d (Batch I J K))
    (nolev : ∀ a b, lev a=lev b → ¬ G.Adj a b) :
    ∃ g : J → Entry I J K V, ∀ z, Good G lev d z (fun j => g j.1) (g z) := by
  classical
  let deflt : Entry I J K V := ⟨fun _ => default, fun _ _ => default, fun _ => default, default⟩
  let step (z : J) (ih : (j : J) → j<z → Entry I J K V) : Entry I J K V :=
    if ex : ∃ g, Good G lev d z (fun j => ih j.1 j.2) g then ex.choose else deflt
  let g : J → Entry I J K V := wellFounded_lt.fix step
  refine ⟨g, ?_⟩
  intro z
  refine wellFounded_lt.induction (C := fun t => Good G lev d t (fun j => g j.1) (g t)) z ?_
  intro z ih
  have heq : g z=step z (fun j _ => g j) := WellFounded.fix_eq ..
  have ex := grow hm hr nolev z (fun j => g j.1) (fun y => ih y.1 y.2)
  rw [heq]
  simpa only [step, dif_pos ex] using ex.choose_spec

/-- Complete transfinite stage engine, returning virtual color matrices on the increasing arcs.
The matrix on an arc uses a single realized key-vector, chosen once after all stages. -/
theorem exists_matrices [WellFoundedLT J] [Inhabited V] [Inhabited K]
    {G : SimpleGraph V} {lev : V → J} {d : V → V → ℕ}
    (hm : MaskLaw I (Reports I J) K) (hr : Realize G lev d (Batch I J K))
    (nolev : ∀ a b, lev a=lev b → ¬ G.Adj a b)
    (avoid : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → d a b = d a c → d a b = d b c → False) :
    ∃ D : Arc I → J → J → ℕ, ∀ e f, last e = first f →
      ∀ x y z, x<y → y<z → D e x y=D e x z → D e x y=D f y z → False := by
  obtain ⟨g,ok⟩ := construct hm hr nolev
  let q (e : Arc I) : J → K := fun j => (g j).key (last e)
  let D (e : Arc I) (x y : J) : ℕ := d ((g x).clone e (q e)) ((g y).sp (last e))
  refine ⟨D,?_⟩
  intro e f hef x y z hxy hyz eq₁ eq₂
  have hxz := hxy.trans hyz
  obtain ⟨k,hk,_,hrow,ht,hval⟩ := (ok z).transfer ⟨x,hxz⟩ e (q e) (by intro _ _; rfl) rfl
  obtain ⟨l,_,_,_,ht',hval'⟩ := (ok z).transfer ⟨y,hyz⟩ f (q f) (by intro _ _; rfl) rfl
  let a := (g x).clone e k
  let b := (g y).clone f l
  have hab : G.Adj a b := ((ok y).link ⟨x,hxy⟩ e f k l
    (fun j hj => hk ⟨j.1,j.2.trans hyz⟩ hj) (hk ⟨y,hyz⟩ hxy)).2 hef
  have hc₁ : d a b = D e x y := by
    change d ((g x).clone e k) ((g y).clone f l) = _
    rw [(ok y).row ⟨x,hxy⟩ e f k l hef]
    simpa only [prevRow, dif_pos hyz, D] using congrFun hrow y
  exact avoid a b (g z).main hab ht ht' (hc₁.trans (eq₁.trans hval.symm))
    (hc₁.trans (eq₂.trans hval'.symm))
end
end Erdos595.Fusion14
