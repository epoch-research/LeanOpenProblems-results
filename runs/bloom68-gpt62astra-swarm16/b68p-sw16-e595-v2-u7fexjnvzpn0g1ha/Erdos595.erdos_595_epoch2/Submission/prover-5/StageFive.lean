import Submission.JacobiHost
import Submission.SpareMask

/-! A system of cone tests, constructed recursively. -/
namespace Erdos595.Five
open SimpleGraph Function Set
universe u
variable {I J K V : Type u}
abbrev Mask (I K : Type u) := I → K
abbrev Keys (J K : Type u) := J → K
abbrev Cl (J I K : Type u) := I × I × Keys J K
abbrev Profile (I J : Type u) := I → J → J → ℕ → ℕ → Prop
structure Frame (J I K V : Type u) where
  nodes : (Mask I K × Cl J I K) ↪ V
  main : Mask I K
  spare : I → Mask I K
namespace Frame
variable (F : Frame J I K V)
protected abbrev clone (i j : I) (t : Keys J K) := F.nodes (F.spare i, i,j,t)
protected abbrev rep [Inhabited I] [Inhabited K] (u : Mask I K) := F.nodes (u, default)
end Frame
variable [LinearOrder I] [LinearOrder J] [Inhabited I] [Inhabited K]
abbrev Hist (z : J) (V : Type u) := (x : J) → x < z → Frame J I K V

def Alive {z : J} (h : Hist (I := I) (K := K) z V) (x : J) (j : I) (t : Keys J K) :=
  ∀ y, x < y → ∀ hyz : y < z, t y = (h y hyz).main j

def lower {z : J} (h : Hist (I := I) (K := K) z V) (u : Mask I K) : Set V :=
  {a | ∃ (x : J) (hx : x < z) (i j : I) (t : Keys J K), i < j ∧
       a = (h x hx).clone i j t ∧ Alive h x j t ∧ t z = u j}

def spectrum {z : J} (h : Hist (I := I) (K := K) z V)
    (nodes : (Mask I K × Cl J I K) ↪ V) (c : V → V → ℕ)
    (j : I) (u : Mask I K) : Profile I J := fun i x y m n =>
  ∃ (hx : x < z) (hy : y < z) (t : Keys J K), Alive h x j t ∧ t z = u j ∧
    c ((h x hx).clone i j t) ((h y hy).rep ((h y hy).spare j)) = m ∧
    c ((h x hx).clone i j t) (nodes (u, default)) = n

def Guard (G : SimpleGraph V) (lv : V → J) (z : J) (S : Set V) :=
  (∀ w ∈ S, lv w < z) ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ e ∈ S,
    G.Adj a b → G.Adj a e → G.Adj b e → False

structure Valid (G : SimpleGraph V) (lv : V → J) (c : V → V → ℕ) (z : J)
    (h : Hist (I := I) (K := K) z V) (F : Frame J I K V) : Prop where
  born : ∀ q, lv (F.nodes q) = z
  link : ∀ u b a, lv a < z → (G.Adj a (F.nodes (u,b)) ↔ a ∈ lower h u ∧ Guard G lv z (lower h u))
  twins : ∀ u b b' a, lv a < z → c a (F.nodes (u,b)) = c a (F.nodes (u,b'))
  sparse : ∀ j t, F.spare j t = F.main t ↔ t=j
  transfer : ∀ j, spectrum h F.nodes c j (F.spare j) = spectrum h F.nodes c j F.main

private theorem exists_valid
    (H : Jacobi.Host J (Mask I K) (Cl J I K)) (c : H.V → H.V → ℕ)
    (matchMask : ∀ f : I → Mask I K → Profile I J, ∃ v : Mask I K, ∀ i,
      ∃ w : Mask I K, (∀ j, w j = v j ↔ j=i) ∧ f i w = f i v)
    (z : J) (h : Hist (I := I) (K := K) z H.V) : ∃ F, Valid H.G H.level c z h F := by
  classical
  let S (u : Mask I K) : Set H.V := {a | a ∈ lower h u ∧ Guard H.G H.level z (lower h u)}
  obtain ⟨p,hborn,hlink,htwin⟩ := H.cones c z S (fun _ w hw => hw.2.1 w hw.1)
    (fun _ a b e ha hb he => ha.2.2 a ha.1 b hb.1 e he.1)
  obtain ⟨m,hm⟩ := matchMask (spectrum h p c)
  choose sp hsp hs using hm
  exact ⟨⟨p,m,sp⟩,hborn,hlink,htwin,hsp,hs⟩

theorem frames [WellFoundedLT J]
    (H : Jacobi.Host J (Mask I K) (Cl J I K)) (c : H.V → H.V → ℕ)
    (matchMask : ∀ f : I → Mask I K → Profile I J, ∃ v : Mask I K, ∀ i,
      ∃ w : Mask I K, (∀ j, w j = v j ↔ j=i) ∧ f i w = f i v) :
    ∃ D : J → Frame J I K H.V, ∀ z, Valid H.G H.level c z (fun y _ => D y) (D z) := by
  classical
  let F (z : J) (h : Hist (I := I) (K := K) z H.V) := (exists_valid H c matchMask z h).choose
  let D : J → Frame J I K H.V := wellFounded_lt.fix F
  refine ⟨D, fun z => ?_⟩
  have heq : D z = F z (fun y _ => D y) := WellFounded.fix_eq ..
  rw [heq]
  exact (exists_valid H c matchMask z _).choose_spec

section
variable (G : SimpleGraph V) (lv : V → J) (c : V → V → ℕ)
variable (D : J → Frame J I K V)
variable (ok : ∀ z, Valid G lv c z (fun y _ => D y) (D z))

include ok in
private theorem birth (x : J) (i j : I) (t : Keys J K) : lv ((D x).clone i j t) = x :=
  (ok x).born _

private abbrev act (z x : J) (j : I) (t : Keys J K) :=
  Alive (z := z) (fun y _ => D y) x j t
private abbrev base (z : J) (u : Mask I K) := lower (z := z) (fun y _ => D y) u

include ok
private theorem key_of_mem {x z : J} {i j : I} {t : Keys J K} {u : Mask I K}
    (hm : (D x).clone i j t ∈ base D z u) : t z = u j := by
  rcases hm with ⟨x',hx',i',j',t',_,eq,_,h⟩
  have xx' : x = x' := ((ok x).born _).symm.trans ((congrArg lv eq).trans ((ok x').born _))
  subst x'
  rcases (D x).nodes.injective eq with hq
  have ej : j = j' := congrArg (fun q : Mask I K × Cl J I K => q.2.2.1) hq
  have et : t = t' := congrArg (fun q : Mask I K × Cl J I K => q.2.2.2) hq
  simpa only [ej,et] using h

private theorem shift {β x y : J} {i j r s : I} {t t' : Keys J K}
    (hxy : x < y) (hyβ : y < β) (alive : act D β x j t)
    (edge : G.Adj ((D x).clone i j t) ((D y).clone r s t')) : j = r := by
  have mem := ((ok y).link ((D y).spare r) (r,s,t') _ ((birth G lv c D ok ..) ▸ hxy)).mp edge
  apply ((ok y).sparse r j).mp
  exact (key_of_mem G lv c D ok mem.1).symm.trans (alive y hxy hyβ)

private theorem neighbors {β x y : J} {i j r s : I} {t t' : Keys J K}
    (hxβ : x < β) (hyβ : y < β) (ha : act D β x j t) (hb : act D β y s t')
    (same : ∀ v w : V, lv v = lv w → ¬G.Adj v w)
    (edge : G.Adj ((D x).clone i j t) ((D y).clone r s t')) : j = r ∨ s = i := by
  rcases lt_trichotomy x y with h|h|h
  · exact Or.inl (shift G lv c D ok h hyβ ha edge)
  · apply False.elim
    apply same _ _ (((ok x).born _).trans (h.trans ((ok y).born _).symm)) edge
  · exact Or.inr (shift G lv c D ok h hxβ hb edge.symm)

private theorem guarded (same : ∀ v w : V, lv v = lv w → ¬ G.Adj v w) (z : J) (u : Mask I K) :
    Guard G lv z (base D z u) := by
  constructor
  · rintro v ⟨x,hx,i,j,t,_,rfl,_,_⟩
    exact (birth G lv c D ok ..).symm ▸ hx
  · rintro a ⟨x,hx,i,j,t,hij,rfl,ha,_⟩ b ⟨y,hy,p,q,t',hpq,rfl,hb,_⟩
      e ⟨w,hw,r,s,t'',hrs,rfl,he,_⟩ hab hae hbe
    have h₁ := neighbors G lv c D ok hx hy ha hb same hab
    have h₂ := neighbors G lv c D ok hx hw ha he same hae
    have h₃ := neighbors G lv c D ok hy hw hb he same hbe
    rcases h₁ with h|h <;> rcases h₂ with k|k <;> rcases h₃ with l|l <;> order

omit ok in
private abbrev row (x : J) (i j : I) (t : Keys J K) (y : J) :=
  c ((D x).clone i j t) ((D y).rep ((D y).spare j))
omit ok in
private abbrev ray (x : J) (i j : I) (t : Keys J K) (z : J) :=
  c ((D x).clone i j t) ((D z).rep (D z).main)

private theorem switch {x y z : J} (hx : x < z) (hy : y < z) (i j : I)
    (t : Keys J K) (ha : act D z x j t) (ht : t z = (D z).main j) :
    ∃ t', act D z x j t' ∧ t' z = (D z).main j ∧
      row c D x i j t' y = row c D x i j t y ∧ ray c D x i j t' z = row c D x i j t z := by
  have h : spectrum (z := z) (fun y _ => D y) (D z).nodes c j ((D z).spare j)
      i x y (row c D x i j t y) (row c D x i j t z) :=
    ⟨hx, hy,t,ha,ht.trans (((ok z).sparse j j).mpr rfl).symm, rfl,rfl⟩
  rw [(ok z).transfer j] at h
  rcases h with ⟨_,_,t',ha',ht',hm,hn⟩
  exact ⟨t',ha',ht',hm,hn⟩

private theorem tested (same : ∀ v w : V, lv v = lv w → ¬ G.Adj v w)
    (avoid : ∀ a b e : V, G.Adj a b → G.Adj a e → G.Adj b e →
        c a b = c a e → c a e = c b e → False)
    {x y z : J} (hxy : x < y) (hyz : y < z) {i j k : I} (hij : i < j) (hjk : j < k)
    {t s : Keys J K} (ha : act D z x j t) (hta : t z = (D z).main j)
    (hb : act D z y k s) (htb : s z = (D z).main k)
    (h₁ : row c D x i j t y = ray c D x i j t z)
    (h₂ : ray c D x i j t z = ray c D y j k s z) : False := by
  let a := (D x).clone i j t
  let b := (D y).clone j k s
  have ax : lv a = x := (ok x).born _
  have byy : lv b = y := (ok y).born _
  have ab : G.Adj a b := by
    apply ((ok y).link ((D y).spare j) _ a (ax.trans_lt hxy)).mpr
    refine ⟨⟨x,hxy,i,j,t,hij,rfl,fun l hxl hly => ha _ hxl (hly.trans hyz),?_⟩,
      guarded G lv c D ok same ..⟩
    exact (ha y hxy hyz).trans (((ok y).sparse j j).mpr rfl).symm
  have az : G.Adj a ((D z).rep (D z).main) :=
    ((ok z).link (D z).main _ a (ax.trans_lt (hxy.trans hyz))).mpr
      ⟨⟨x,hxy.trans hyz,i,j,t,hij,rfl,ha,hta⟩,guarded G lv c D ok same ..⟩
  have bz : G.Adj b ((D z).rep (D z).main) :=
    ((ok z).link (D z).main _ b (byy.trans_lt hyz)).mpr
      ⟨⟨y,hyz,j,k,s,hjk,rfl,hb,htb⟩,guarded G lv c D ok same ..⟩
  exact avoid a b _ ab az bz (((ok y).twins ((D y).spare j) _ _ a (ax.trans_lt hxy)).trans h₁) h₂

/-- The extracted table on arcs has no triangular row fork. -/
theorem skew (same : ∀ v w : V, lv v = lv w → ¬ G.Adj v w)
    (avoid : ∀ a b e : V, G.Adj a b → G.Adj a e → G.Adj b e →
        c a b = c a e → c a e = c b e → False) :
    ∃ d : I → I → J → J → ℕ, ∀ i j k x y z, i < j → j < k → x < y → y < z →
      d i j x y = d i j x z → d i j x z = d j k y z → False := by
  let key (j : I) : Keys J K := fun z => (D z).main j
  have ha (x z : J) (j : I) : act D z x j (key j) := fun _ _ _ => rfl
  let d (i j : I) (x y : J) := row c D x i j (key j) y
  refine ⟨d,fun i j k x y z hij hjk hxy hyz h₁ h₂ => ?_⟩
  obtain ⟨t,ht,hk,hm,hn⟩ := switch G lv c D ok (hxy.trans hyz) hyz i j (key j) (ha x z j) rfl
  obtain ⟨s,hs,hl,-,hn'⟩ := switch G lv c D ok hyz hyz j k (key k) (ha y z k) rfl
  exact tested G lv c D ok same avoid hxy hyz hij hjk ht hk hs hl
    (hm.trans (h₁.trans hn.symm)) (hn.trans (h₂.trans hn'.symm))
end
end Erdos595.Five
