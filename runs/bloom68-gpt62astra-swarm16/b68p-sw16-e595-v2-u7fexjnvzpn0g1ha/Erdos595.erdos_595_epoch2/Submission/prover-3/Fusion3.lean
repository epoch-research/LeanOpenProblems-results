import FormalConjecturesUtil

/-! The fusion construction: each incidence clone reserves one full vector of future
keys.  This permits thinning by mask keys at every stage, even limit stages, without
thinning the families of real arcs. -/
namespace Erdos595.Fusion3
open Set SimpleGraph Function
noncomputable section
universe u

structure Arc (I : Type u) [LT I] where
  src : I
  dst : I
  lt : src < dst

variable {J I K V : Type u} [LinearOrder J] [LinearOrder I]

abbrev Msk (I K : Type u) := I → K
abbrev Key (J K : Type u) := J → K
abbrev Tok (J I K : Type u) [LT I] := Arc I × Key J K

structure Frame (J I K V : Type u) [LT I] where
  main : Msk I K
  spare : I → Msk I K
  mkv : Msk I K → Tok J I K → V

abbrev Past (J I K V : Type u) [LinearOrder J] [LT I] (z : J) :=
  (x : J) → x < z → Frame J I K V

def restr {z : J} (L : Past J I K V z) {y : J} (hy : y < z) : Past J I K V y :=
  fun x hx => L x (hx.trans hy)

abbrev copy (f : Frame J I K V) (e : Arc I) (k : Key J K) :=
  f.mkv (f.spare e.src) (e,k)

abbrev rep (tok0 : Tok J I K) (f : Frame J I K V) (u : Msk I K) : V := f.mkv u tok0

/-- The clone keys already fixed before stage `z`. -/
def active {z : J} (L : Past J I K V z) (x : J) (e : Arc I) (k : Key J K) : Prop :=
  ∀ y, x < y → ∀ hy : y < z, k y = (L y hy).main e.dst

private theorem active_restr {z y x : J} {L : Past J I K V z} (hy : y < z)
    {e : Arc I} {k : Key J K} (h : active L x e k) : active (restr L hy) x e k :=
  fun i hxi hi => h i hxi (hi.trans hy)

/-- Proposed earlier-vertex cone for the mask `u`. -/
def cone {z : J} (L : Past J I K V z) (u : Msk I K) : Set V :=
  {v | ∃ (x : J) (hx : x < z) (e : Arc I) (k : Key J K),
    active L x e k ∧ k z = u e.dst ∧ copy (L x hx) e k = v }

abbrev NoTriOn (G : SimpleGraph V) (S : Set V) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c → False

/-- Rays from the slice of an old clone, including its augmented row at `z`. -/
def prefixRow (d : V → V → ℕ) (tok0 : Tok J I K) {z : J}
    (L : Past J I K V z) (x : J) (hx : x < z) (e : Arc I) (k : Key J K) : J → ℕ :=
  fun y => if h : y < z then d (copy (L x hx) e k) (rep tok0 (L y h) ((L y h).spare e.dst)) else 0

/-- Concrete specification of a color-adapted frame at the next level. -/
structure Good (G : SimpleGraph V) (lv : V → J) (d : V → V → ℕ) (tok0 : Tok J I K)
    {z : J} (L : Past J I K V z) (f : Frame J I K V) : Prop where
  level : ∀ u t, lv (f.mkv u t) = z
  inj : Function.Injective (fun p : Msk I K × Tok J I K => f.mkv p.1 p.2)
  neigh : ∀ u t v, lv v < z → (G.Adj v (f.mkv u t) ↔ v ∈ cone L u)
  twin : ∀ u t v, lv v < z → d v (f.mkv u t) = d v (rep tok0 f u)
  mask : ∀ i j, f.spare i j = f.main j ↔ j = i
  transfer : ∀ x (hx : x < z) e k, active L x e k → k z = f.main e.dst →
    ∃ k' : Key J K, active L x e k' ∧ k' z = f.main e.dst ∧
      prefixRow d tok0 L x hx e k' = prefixRow d tok0 L x hx e k ∧
      d (copy (L x hx) e k') (rep tok0 f f.main) =
      d (copy (L x hx) e k) (rep tok0 f (f.spare e.dst))

abbrev GoodPast (G : SimpleGraph V) (lv : V → J) (d : V → V → ℕ) (tok0 : Tok J I K)
    {z : J} (L : Past J I K V z) :=
  ∀ x (hx : x < z), Good G lv d tok0 (restr L hx) (L x hx)

/-- Realize any family of triangle-free cones in distinct clone batches. -/
abbrev Spawn (G : SimpleGraph V) (lv : V → J) (d : V → V → ℕ) (I K : Type u) [LT I] :=
  ∀ (z : J) (S : Msk I K → Set V),
    (∀ u v, v ∈ S u → lv v < z) → (∀u, NoTriOn G (S u)) →
    ∃ g : Msk I K → Tok J I K → V,
      Function.Injective (fun p : Msk I K × Tok J I K => g p.1 p.2) ∧
      (∀u t, lv (g u t) = z) ∧
      (∀u t v, lv v < z → (G.Adj v (g u t) ↔ v ∈ S u)) ∧
      (∀u t t' v, lv v < z → d v (g u t) = d v (g u t'))

/-- Profile size only involves the sorts and real arcs, not `K`. -/
abbrev Profile (J I : Type u) [LT I] := Arc I → J → Set ((J → ℕ) × ℕ)

abbrev CanMatch (I K P : Type u) :=
  ∀ prof : I → Msk I K → P, ∃ v : Msk I K,
    ∀ i, ∃ u : Msk I K, (∀j, u j = v j ↔ j = i) ∧ prof i u = prof i v

private theorem cone_level {z : J} {G : SimpleGraph V} {lv : V → J} {d : V → V → ℕ}
    {tok0 : Tok J I K} {L : Past J I K V z} (hL : GoodPast G lv d tok0 L)
    (u : Msk I K) (v : V) (h : v ∈ cone L u) : lv v < z := by
  rcases h with ⟨x,hx,e,k,_,_,rfl⟩
  rw [(hL x hx).level]
  exact hx

/-- Between surviving panels one has exactly the shift edges. -/
private theorem shift_iff {z : J} {G : SimpleGraph V} {lv : V → J} {d : V → V → ℕ}
    {tok0 : Tok J I K} {L : Past J I K V z} (hL : GoodPast G lv d tok0 L)
    {x y : J} (hxy : x < y) (hy : y < z) {e f : Arc I} {k l : Key J K}
    (hk : active L x e k) :
    G.Adj (copy (L x (hxy.trans hy)) e k) (copy (L y hy) f l) ↔ e.dst = f.src := by
  let hx := hxy.trans hy
  have hlvx : lv (copy (L x hx) e k) = x := (hL x hx).level ..
  change G.Adj _ ((L y hy).mkv _ _) ↔ _
  rw [(hL y hy).neigh _ _ _ (hlvx.trans_lt hxy)]
  constructor
  · rintro ⟨x',hx',e',k',_,heq,hh⟩
    have hlev := congrArg lv hh
    change lv (copy (L x' _) e' k') = lv (copy (L x _) e k) at hlev
    rw [(hL x' _).level,hlvx] at hlev
    subst x'
    have hpair := (hL x hx).inj (a₁ := ((L x hx).spare e'.src, (e',k'))) (a₂ := ((L x hx).spare e.src, (e,k))) hh
    have htok := congrArg Prod.snd hpair
    have : (e',k') = (e,k) := htok
    cases this
    exact ((hL y hy).mask f.src e.dst).mp (heq.symm.trans (hk y hxy hy))
  · intro hef
    refine ⟨x,hxy,e,k,active_restr hy hk,?_,rfl⟩
    exact (hk y hxy hy).trans (((hL y hy).mask f.src e.dst).mpr hef).symm

private theorem arcs_tri {a b c : Arc I}
    (hab : a.dst = b.src ∨ b.dst = a.src) (hac : a.dst = c.src ∨ c.dst = a.src)
    (hbc : b.dst = c.src ∨ c.dst = b.src) : False := by
  have ha := a.lt; have hb := b.lt; have hc := c.lt
  grind

private theorem edge_or_shift {z : J} {G : SimpleGraph V} {lv : V → J} {d : V → V → ℕ}
    (hsame : ∀ a b, lv a = lv b → ¬ G.Adj a b)
    {tok0 : Tok J I K} {L : Past J I K V z} (hL : GoodPast G lv d tok0 L)
    {x y : J} (hx : x < z) (hy : y < z) {e f : Arc I} {k l : Key J K}
    (hk : active L x e k) (hl : active L y f l)
    (hadj : G.Adj (copy (L x hx) e k) (copy (L y hy) f l)) : e.dst = f.src ∨ f.dst = e.src := by
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl ((shift_iff hL h hy hk).mp hadj)
  · apply False.elim ((hsame _ _ ?_) hadj)
    exact ((hL x hx).level ..).trans (h.trans ((hL y hy).level ..).symm)
  · exact Or.inr ((shift_iff hL h hx hl).mp hadj.symm)

private theorem cone_tri {z : J} {G : SimpleGraph V} {lv : V → J} {d : V → V → ℕ}
    (hsame : ∀ a b, lv a = lv b → ¬ G.Adj a b)
    {tok0 : Tok J I K} {L : Past J I K V z} (hL : GoodPast G lv d tok0 L)
    (u : Msk I K) : NoTriOn G (cone L u) := by
  rintro _ ⟨x,hx,e,k,ha,_,rfl⟩ _ ⟨y,hy,f,l,hb,_,rfl⟩ _ ⟨w,hw,t,m,hc,_,rfl⟩ h1 h2 h3
  exact arcs_tri (edge_or_shift hsame hL hx hy ha hb h1) (edge_or_shift hsame hL hx hw ha hc h2) (edge_or_shift hsame hL hy hw hb hc h3)

private theorem makeFrame {z : J} {G : SimpleGraph V} {lv : V → J} {d : V → V → ℕ}
    (hsame : ∀ a b, lv a = lv b → ¬ G.Adj a b) (hsp : Spawn G lv d I K)
    (hm : CanMatch I K (Profile J I)) (tok0 : Tok J I K)
    {L : Past J I K V z} (hL : GoodPast G lv d tok0 L) :
    ∃ f : Frame J I K V, Good G lv d tok0 L f := by
  classical
  obtain ⟨g,hginj,hlevel,hneigh,htwin⟩ := hsp z (cone L) (cone_level hL) (cone_tri hsame hL)
  let D (i : I) (u : Msk I K) : Profile J I := fun e x =>
    {p | ∃ hx : x < z, ∃ k : Key J K, active L x e k ∧ k z = u i ∧
      prefixRow d tok0 L x hx e k = p.1 ∧ d (copy (L x hx) e k) (g u tok0) = p.2}
  obtain ⟨v,hv⟩ := hm D
  choose w hw hD using hv
  refine ⟨⟨v,w,g⟩, hlevel,hginj,hneigh,fun u t a ha => htwin u t tok0 a ha, hw, ?_⟩
  intro x hx e k hk hk'
  let p := (prefixRow d tok0 L x hx e k, d (copy (L x hx) e k) (g (w e.dst) tok0))
  have hspare : p ∈ D e.dst (w e.dst) e x :=
    ⟨hx,k,hk,hk'.trans (((hw e.dst e.dst).mpr rfl).symm),rfl,rfl⟩
  rw [hD e.dst] at hspare
  rcases hspare with ⟨_,k',hak,heq,hrow,hray⟩
  exact ⟨k',hak,heq,hrow,hray⟩

private theorem allFrames [WellFoundedLT J] [Nonempty V] [Nonempty K] {G : SimpleGraph V}
    {lv : V → J} {d : V → V → ℕ} (hsame : ∀ a b, lv a = lv b → ¬ G.Adj a b)
    (hsp : Spawn G lv d I K) (hm : CanMatch I K (Profile J I)) (tok0 : Tok J I K) :
    ∃ F : J → Frame J I K V, ∀ z, Good G lv d tok0 (fun x _ => F x) (z := z) (F z) := by
  classical
  let F0 : Frame J I K V := ⟨fun _ => Classical.ofNonempty, fun _ _ => Classical.ofNonempty,
    fun _ _ => Classical.ofNonempty⟩
  let bld (z : J) (L : Past J I K V z) : Frame J I K V :=
    if h : GoodPast G lv d tok0 L then (makeFrame hsame hsp hm tok0 h).choose else F0
  let F := wellFounded_lt.fix bld
  have defF (z : J) : F z = bld z (fun x _ => F x) := WellFounded.fix_eq ..
  refine ⟨F, ?_⟩
  intro z
  apply (wellFounded_lt : WellFounded ((· < ·) : J → J → Prop)).induction z
  intro z ih
  have hL : GoodPast G lv d tok0 (z := z) (fun x _ => F x) := fun x hx => ih x hx
  have hNew := (makeFrame hsame hsp hm tok0 hL).choose_spec
  conv => rhs; rw [defF z]
  simpa only [bld,dif_pos hL] using hNew

/-- Given the colored host, consecutive base arcs induce rows on the virtual vertices.
Three entries in a skew triangle: two from the first row's arc, one from its successor,
cannot be the same color. -/
theorem skew [WellFoundedLT J] [Nonempty V] [Nonempty K] {G : SimpleGraph V}
    (lv : V → J) (d : V → V → ℕ) (hsame : ∀ a b, lv a = lv b → ¬ G.Adj a b)
    (hsp : Spawn G lv d I K) (hm : CanMatch I K (Profile J I)) (tok0 : Tok J I K)
    (hc : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → d a b = d a c → d a c = d b c → False) :
    ∃ D : Arc I → J → J → ℕ, ∀ e f, e.dst = f.src → ∀ x y z, x < y → y < z →
        D e x y = D e x z → D e x z = D f y z → False := by
  classical
  obtain ⟨F,hF⟩ := allFrames hsame hsp hm tok0
  let key (e : Arc I) : Key J K := fun y => (F y).main e.dst
  let D (e : Arc I) (x y : J) := d (copy (F x) e (key e)) (rep tok0 (F y) ((F y).spare e.dst))
  refine ⟨D, ?_⟩
  intro e f hef x y z hxy hyz h₁ h₂
  let hxz := lt_trans hxy hyz
  obtain ⟨k,hk,hkz,hr,hp⟩ := (hF z).transfer x hxz e (key e) (fun _ _ _ => rfl) rfl
  obtain ⟨l,hl,hlz,_,hq⟩ := (hF z).transfer y hyz f (key f) (fun _ _ _ => rfl) rfl
  let a := copy (F x) e k
  let b := copy (F y) f l
  let c := rep tok0 (F z) (F z).main
  have hlva : lv a = x := (hF x).level ..
  have hlvb : lv b = y := (hF y).level ..
  have hL : GoodPast G lv d tok0 (z := z) (fun x _ => F x) := fun i _ => hF i
  have hab : G.Adj a b := (shift_iff hL hxy hyz hk).mpr hef
  have hac : G.Adj a c := ((hF z).neigh (F z).main tok0 a (hlva.trans_lt hxz)).mpr (by exact ⟨x,hxz,e,k,hk,hkz,rfl⟩)
  have hbc : G.Adj b c := ((hF z).neigh (F z).main tok0 b (hlvb.trans_lt hyz)).mpr (by exact ⟨y,hyz,f,l,hl,hlz,rfl⟩)
  have hrow := congrFun hr y
  simp only [prefixRow,dif_pos hyz] at hrow
  have ht : d a b = D e x y := by
    calc
      _ = d a (rep tok0 (F y) ((F y).spare f.src)) := (hF y).twin _ _ _ (hlva.trans_lt hxy)
      _ = D e x y := by simpa only [← hef] using hrow
  exact hc a b c hab hac hbc (ht.trans (h₁.trans hp.symm)) (hp.trans (h₂.trans hq.symm))

end
end Erdos595.Fusion3
