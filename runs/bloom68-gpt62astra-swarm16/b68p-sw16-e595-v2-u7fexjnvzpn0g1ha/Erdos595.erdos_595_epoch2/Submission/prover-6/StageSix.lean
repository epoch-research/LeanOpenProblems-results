import FormalConjecturesUtil

/-! # The transfinite frame construction -/
namespace Erdos595.Six
open SimpleGraph Set
noncomputable section
universe u

abbrev Key (J K : Type u) := J → K
abbrev Mask (I K : Type u) := I → K
abbrev Slot (J I K : Type u) := I × I × Key J K
abbrev Ball (J I K V : Type u) := Mask I K → Slot J I K → V
abbrev Label (J I : Type u) := I → J → Set ((J → ℕ) × ℕ)
structure Frame (J I K V : Type u) where
  m : Mask I K
  s : I → Mask I K
  b : Ball J I K V
  deriving Inhabited

variable {J I K V : Type u} [LinearOrder J] [LinearOrder I] [Inhabited K] [Inhabited I]
local notation "Frm" => Frame J I K V
local notation "Hist" => J → Frm

/-- Distinguished real clones indexed by virtual sort, index arc, and full future key. -/
def clone (P : Hist) (x : J) (i j : I) (t : Key J K) : V :=
  (P x).b ((P x).s i) (i,j,t)
def rep (P : Hist) (x : J) (j : I) : V := (P x).b ((P x).s j) default
/-- No ray-color pruning: alive means precisely agreeing with previously committed keys. -/
def Alive (P : Hist) (x z : J) (j : I) (t : Key J K) : Prop :=
  ∀ y, x < y → y < z → t y = (P y).m j
def sect (P : Hist) (z : J) (u : Mask I K) : Set V :=
  {a | ∃ x i j t, x < z ∧ i < j ∧ Alive P x z j t ∧ t z = u j ∧ clone P x i j t = a}

def row (d : V → V → ℕ) (P : Hist) (z x : J) (i j : I) (t : Key J K) (y : J) : ℕ :=
  if y < z then d (clone P x i j t) (rep P y j) else 0

def lbl (d : V → V → ℕ) (P : Hist) (z : J) (b : Ball J I K V) (j : I) (u : Mask I K) : Label J I :=
  fun i x => {a | x < z ∧ ∃ t, Alive P x z j t ∧ t z = u j ∧
    (row d P z x i j t, d (clone P x i j t) (b u default)) = a}

structure Good (G : SimpleGraph V) (level : V → J) (d : V → V → ℕ)
    (P : Hist) (z : J) (f : Frm) : Prop where
  birth : ∀ u b, level (f.b u b) = z
  unique_slot : ∀ {u v b c}, f.b u b = f.b v c → b = c
  adj : ∀ u b a, level a < z → (G.Adj a (f.b u b) ↔ a ∈ sect P z u)
  flat : ∀ u b a, level a < z → d a (f.b u b) = d a (f.b u default)
  exact_mask : ∀ i j, (f.s i j = f.m j ↔ j = i)
  transfer : ∀ j, lbl d P z f.b j (f.s j) = lbl d P z f.b j f.m

/-- Only the earlier frames influence the constraints at a stage. -/
private theorem good_local {P Q : Hist} {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ}
    {z : J} {f : Frm} (ha : ∀ x < z, P x = Q x) (h : Good G level d P z f) :
    Good G level d Q z f := by
  have hc {x : J} (hx : x < z) (i j : I) (t : Key J K) : clone P x i j t = clone Q x i j t := by
    simp only [clone, ha x hx]
  have ht (x : J) (j : I) (t : Key J K) : Alive P x z j t ↔ Alive Q x z j t := by
    constructor <;> intro ht y hxy hyz <;> simpa only [ha y hyz] using ht y hxy hyz
  have hs (u) : sect P z u = sect Q z u := by
    ext a
    constructor <;> rintro ⟨x,i,j,t,hx,hij,hat,htu,hv⟩
    · exact ⟨x,i,j,t,hx,hij,(ht ..).mp hat,htu,(hc hx i j t).symm.trans hv⟩
    · exact ⟨x,i,j,t,hx,hij,(ht ..).mpr hat,htu,(hc hx i j t).trans hv⟩
  have hl (j u) : lbl d P z f.b j u = lbl d Q z f.b j u := by
    ext i x a
    have hr (hx : x < z) (t : Key J K) : row d P z x i j t = row d Q z x i j t := by
      funext y
      by_cases hy : y < z
      · simp [row, hy, hc hx, rep, ha y hy]
      · simp [row, hy]
    constructor <;> rintro ⟨hx,t,hat,htu,hv⟩
    · exact ⟨hx,t,(ht ..).mp hat,htu,by rwa [←hr hx t, ←hc hx]⟩
    · exact ⟨hx,t,(ht ..).mpr hat,htu,by rwa [hr hx t, hc hx]⟩
  exact ⟨h.birth, h.unique_slot, fun u b a hx => by simpa only [←hs u] using h.adj u b a hx,
    h.flat, h.exact_mask, fun j => (hl j _).symm.trans ((h.transfer j).trans (hl j _))⟩

/-- A nonempty mask section consists of earlier clones. -/
private theorem sect_earlier {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ} {P : Hist}
    {z : J} (prev : ∀ x < z, Good G level d P x (P x)) (u : Mask I K) :
    ∀ a ∈ sect P z u, level a < z := by
  rintro _ ⟨x,i,j,t,hx,_,_,_,rfl⟩
  exact ((prev _ hx).birth _ _).trans_lt hx

/-- Two active neighboring clones in increasing virtual sorts are on composable index arcs. -/
private theorem comp_of_adj {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ} {P : Hist}
    {z : J} (prev : ∀ x < z, Good G level d P x (P x)) {x y : J} {i j p q : I}
    {t l : Key J K} (hxy : x < y) (hy : y < z) (hat : Alive P x z j t)
    (hadj : G.Adj (clone P x i j t) (clone P y p q l)) : j = p := by
  have hx := hxy.trans hy
  have hlev := (prev x hx).birth ((P x).s i) (i,j,t)
  obtain ⟨x',i',j',t',hx',_,_,ht',heq⟩ :=
    ((prev y hy).adj _ _ _ (hlev.trans_lt hxy)).mp hadj
  have hlev' := (prev x' (hx'.trans hy)).birth ((P x').s i') (i',j',t')
  have : x' = x := hlev'.symm.trans ((congrArg level heq).trans hlev)
  subst x'
  have heq' := (prev x hx).unique_slot heq
  obtain ⟨rfl,rfl,rfl⟩ : i' = i ∧ j' = j ∧ t' = t := by simpa using heq'
  exact ((prev y hy).exact_mask _ _).mp (ht'.symm.trans (hat y hxy hy))

abbrev TFOn (G : SimpleGraph V) (s : Set V) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, G.Adj a b → G.Adj a c → G.Adj b c → False

/-- Mask sections are triangle-free: all their edges project to shift edges. -/
private theorem sect_free {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ} {P : Hist}
    {z : J} (prev : ∀ x < z, Good G level d P x (P x))
    (sep : ∀ a b, G.Adj a b → level a ≠ level b) (u : Mask I K) : TFOn G (sect P z u) := by
  have hh {x y : J} {i j p q : I} {t l : Key J K} (hx : x < z) (hy : y < z)
      (ht : Alive P x z j t) (hl : Alive P y z q l)
      (h : G.Adj (clone P x i j t) (clone P y p q l)) : j = p ∨ q = i := by
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact Or.inl (comp_of_adj prev hxy hy ht h)
    · apply False.elim (sep _ _ h ?_)
      exact ((prev x hx).birth _ _).trans (hxy.trans ((prev y hy).birth _ _).symm)
    · exact Or.inr (comp_of_adj prev hyx hx hl h.symm)
  rintro a ⟨x,i,j,t,hx,hij,ht,_,rfl⟩ b ⟨y,p,q,l,hy,hpq,hl,_,rfl⟩ c ⟨w,k,r,s,hw,hkr,hs,_,rfl⟩ hab hac hbc
  have ab := hh hx hy ht hl hab
  have ac := hh hx hw ht hs hac
  have bc := hh hy hw hl hs hbc
  rcases ab with h₁|h₁ <;> rcases ac with h₂|h₂ <;> rcases bc with h₃|h₃ <;> grind

/-- Abstract cone realization and spare-mask hypotheses of the stage mechanism. -/
structure Cones (G : SimpleGraph V) (level : V → J) (d : V → V → ℕ) (__I __K : Type u) [Inhabited __I] [Inhabited __K] : Prop where
  sep : ∀ a b, G.Adj a b → level a ≠ level b
  realize : ∀ (z : J) (S : Mask __I __K → Set V), (∀ u a, a ∈ S u → level a < z) →
    (∀ u, TFOn G (S u)) → ∃ b : Ball J __I __K V,
      (∀ u t, level (b u t) = z) ∧
      (∀ {m n t v}, b m t = b n v → t = v) ∧
      (∀ u t a, level a < z → (G.Adj a (b u t) ↔ a ∈ S u)) ∧
      (∀ u t a, level a < z → d a (b u t) = d a (b u default))

abbrev Match (J I K : Type u) : Prop :=
  ∀ h : I → Mask I K → Label J I, ∃ v : Mask I K, ∀ i : I, ∃ w : Mask I K,
    (∀ j, w j = v j ↔ j = i) ∧ h i w = h i v

private theorem frame_exists {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ}
    (cone : Cones G level d I K) (matchM : Match J I K) {P : Hist} (z : J)
    (prev : ∀ x < z, Good G level d P x (P x)) : ∃ f, Good G level d P z f := by
  obtain ⟨b,hb,hslot,hadj,hflat⟩ := cone.realize z (sect P z) (sect_earlier prev) (sect_free prev cone.sep)
  obtain ⟨m,hm⟩ := matchM (lbl d P z b)
  choose s hs htrans using hm
  exact ⟨⟨m,s,b⟩, hb, hslot, hadj, hflat, hs, htrans⟩

set_option linter.unusedSectionVars false in
private theorem family_exists [WellFoundedLT J] [Inhabited V]
    {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ}
    (cone : Cones G level d I K) (matchM : Match J I K) :
    ∃ P : Hist, ∀ z, Good G level d P z (P z) := by
  classical
  let fill (z : J) (rec : (x : J) → x < z → Frm) : Hist := fun x => if h : x < z then rec x h else default
  let chooseFrame (P : Hist) (z : J) : Frm := Classical.epsilon fun f => Good G level d P z f
  let step (z : J) (rec : (x : J) → x < z → Frm) : Frm := chooseFrame (fill z rec) z
  let wf : WellFounded ((· < ·) : J → J → Prop) := wellFounded_lt
  let F : Hist := wf.fix step
  refine ⟨F, fun z => ?_⟩
  apply wf.induction z
  intro z ih
  let P := fill z (fun x _ => F x)
  have ha (x : J) (hx : x < z) : F x = P x := by simp [P, fill, hx]
  have hp (x : J) (hx : x < z) : Good G level d P x (P x) := by
    rw [← ha x hx]
    exact good_local (fun w hw => ha w (hw.trans hx)) (ih x hx)
  have eqz : F z = chooseFrame P z := WellFounded.fix_eq ..
  apply good_local (P := P) (fun x hx => (ha x hx).symm)
  rw [eqz]
  exact Classical.epsilon_spec (frame_exists cone matchM z hp)

/-- The clone selected retrospectively for arc `i→j` uses the committed key at every stage. -/
def key (P : Hist) (j : I) : Key J K := fun z => (P z).m j

def data (d : V → V → ℕ) (P : Hist) (i j : I) (x y : J) : ℕ :=
  d (clone P x i j (key P j)) (rep P y j)

private theorem transfer_row {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ}
    {P : Hist} (hgood : ∀ z, Good G level d P z (P z)) {x z : J} (hx : x < z) (i j : I) :
    ∃ t, Alive P x z j t ∧ t z = (P z).m j ∧
      (∀ y < z, d (clone P x i j t) (rep P y j) = data d P i j x y) ∧
        d (clone P x i j t) ((P z).b (P z).m default) = data d P i j x z := by
  let a := (row d P z x i j (key P j), data d P i j x z)
  have h : a ∈ lbl d P z (P z).b j ((P z).s j) i x :=
    ⟨hx, key P j, fun _ _ _ => rfl, (((hgood z).exact_mask j j).mpr rfl).symm, rfl⟩
  rw [(hgood z).transfer j] at h
  obtain ⟨_, t, ht, hz, hrep⟩ := h
  have hrow := congrArg Prod.fst hrep
  have hcol := congrArg Prod.snd hrep
  refine ⟨t, ht, hz, fun y hy => ?_, hcol⟩
  change row d P z x i j t = row d P z x i j (key P j) at hrow
  simpa [row,hy,data] using congrFun hrow y

/-- The stage mechanism yields an array which cannot contain a monochromatic skew triangle. -/
theorem avoidingRowFork [WellFoundedLT J] [Inhabited V]
    {G : SimpleGraph V} {level : V → J} {d : V → V → ℕ}
    (cone : Cones G level d I K) (matchM : Match J I K)
    (safe : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → d a b = d a c → d a c = d b c → False) :
    ∃ D : I → I → J → J → ℕ, ∀ i j k x y z, i < j → j < k → x < y → y < z →
      D i j x y = D i j x z → D i j x z = D j k y z → False := by
  obtain ⟨P, hg⟩ := family_exists cone matchM
  refine ⟨data d P, ?_⟩
  intro i j k x y z hij hjk hxy hyz heq heq'
  let h := (P z).b (P z).m default
  obtain ⟨tx, htx, hxz, hrowx, hcolx⟩ := transfer_row hg (hxy.trans hyz) i j
  obtain ⟨ty, hty, hyz', _, hcoly⟩ := transfer_row hg hyz j k
  let a := clone P x i j tx
  let b := clone P y j k ty
  have hla : level a = x := (hg x).birth _ _
  have hlb : level b = y := (hg y).birth _ _
  have hab : G.Adj a b := ((hg y).adj _ _ a (hla.trans_lt hxy)).mpr
    ⟨x,i,j,tx,hxy,hij, fun q hq hqy => htx q hq (hqy.trans hyz),
      (htx y hxy hyz).trans (((hg y).exact_mask j j).mpr rfl).symm, rfl⟩
  have hah : G.Adj a h := ((hg z).adj _ _ a (hla.trans_lt (hxy.trans hyz))).mpr
    ⟨x,i,j,tx,hxy.trans hyz,hij,htx,hxz,rfl⟩
  have hbh : G.Adj b h := ((hg z).adj _ _ b (hlb.trans_lt hyz)).mpr
    ⟨y,j,k,ty,hyz,hjk,hty,hyz',rfl⟩
  have hcolab : d a b = data d P i j x y := ((hg y).flat _ _ a (hla.trans_lt hxy)).trans (hrowx y hyz)
  exact safe a b h hab hah hbh (hcolab.trans (heq.trans hcolx.symm)) (hcolx.trans (heq'.trans hcoly.symm))

end
end Erdos595.Six
