import Submission.PartitionTools
import Submission.Twins
import Submission.Host

/-! Transfinite tagged cohorts. No restriction of an old cohort by any spoke color
is made in this recursion: each step pins one coordinate of each old address. -/
namespace Erdos595Construction
open Erdos595Partition Erdos595Twins Function Set
noncomputable section

local instance roleOrd : LinearOrder Role := IsWellOrder.linearOrder WellOrderingRel
local instance coordOrd : LinearOrder Coord := IsWellOrder.linearOrder WellOrderingRel
local instance roleWf : WellFoundedLT Role := ⟨WellOrderingRel.isWellOrder.wf⟩

structure Site where
  a : Coord
  b : Coord
  lt : a < b

def Shift (s u : Site) : Prop := s.b = u.a

def Close (s u : Site) : Prop := Shift s u ∨ Shift u s

lemma no_site_triangle {s u v : Site} (h : Close s u) (h' : Close s v) (h'' : Close u v) : False := by
  rcases s with ⟨a,b,ab⟩; rcases u with ⟨c,d,cd⟩; rcases v with ⟨e,f,ef⟩
  simp only [Close,Shift] at *
  rcases h with h|h <;> rcases h' with h'|h' <;> rcases h'' with h''|h'' <;> subst_vars <;> order

abbrev Record := Role → Site → Set ℕ
abbrev Tag := Large Record Coord
abbrev Addr := Role → Tag
structure Slot where
  site : Site
  addr : Addr
structure Key where
  birth : Role
  slot : Slot
abbrev Key.site (d : Key) := d.slot.site
abbrev Key.addr (d : Key) := d.slot.addr
abbrev Twin := Large (Key → ℕ) Slot

/-- Extension property of the fixed host; prescribed neighborhoods may be given
by indexed lists with empty entries. -/
def Ext {V : Type} (G : SimpleGraph V) (level : V → Role) : Prop :=
  ∀ (k : Role) (f : Tag → Key → Option V),
    (∀ t d v, f t d = some v → level v < k) →
    (∀ t, ¬ ∃ x y z : V, some x ∈ range (f t) ∧ some y ∈ range (f t) ∧ some z ∈ range (f t) ∧
         G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) →
    ∃ Z : Tag → Twin → V, Injective (uncurry Z) ∧ (∀ t q, level (Z t q) = k) ∧
        (∀ t q x, level x < k → (G.Adj x (Z t q) ↔ some x ∈ range (f t)))

def NoMono {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → c x y = c x z → c x z = c y z → False

structure Sheet (V : Type) where
  tag : Coord → Tag
  v : Slot → V
  p : Key → ℕ

abbrev Hist (V : Type) (k : Role) := ∀ i : Role, i < k → Sheet V
variable {V : Type} {k : Role}

def cut (H : Hist V k) {j : Role} (hj : j < k) : Hist V j :=
  fun i hi ↦ H i (hi.trans hj)

def vertex (H : Hist V k) (d : Key) (hd : d.birth < k) : V := (H _ hd).v d.slot

/-- Precise activity criterion just before step `k`. -/
def Alive (H : Hist V k) (d : Key) : Prop :=
  ∀ (j : Role) (hj : j < k), d.birth < j → d.addr j = (H j hj).tag d.site.b

lemma Alive.cut {H : Hist V k} {d : Key} (h : Alive H d) {j : Role} (hj : j < k) :
    Alive (cut H hj) d := fun l hl ↦ h l (hl.trans hj)

/-- The local invariants certified by one sheet at the instant it is built. -/
structure Good (G : SimpleGraph V) (level : V → Role) (c : V → V → ℕ)
    (k : Role) (H : Hist V k) (B : Sheet V) : Prop where
  inj : Injective B.v
  lev : ∀ q, level (B.v q) = k
  link : ∀ (d : Key) (hd : d.birth < k), Alive H d → d.addr k = B.tag d.site.b → ∀ q : Slot,
    (G.Adj (vertex H d hd) (B.v q) ↔ Shift d.site q.site) ∧
    (Shift d.site q.site → c (vertex H d hd) (B.v q) = B.p d)
  guard : ∀ (d e : Key) (_de : d.birth < e.birth) (ek : e.birth < k),
    Alive H d → d.addr k = B.tag d.site.b → Alive H e → e.addr k = B.tag e.site.b →
    Shift d.site e.site → (H e.birth ek).p d = B.p d → B.p d = B.p e → False

variable {G : SimpleGraph V} {level : V → Role} {c : V → V → ℕ}

def GoodPast (G : SimpleGraph V) (level : V → Role) (c : V → V → ℕ) (H : Hist V k) : Prop :=
  ∀ (j : Role) (hj : j < k), Good G level c j (cut H hj) (H j hj)

variable {H : Hist V k}
lemma GoodPast.level_eq (hH : GoodPast G level c H) {d : Key} (hd : d.birth < k) :
    level (vertex H d hd) = d.birth := (hH _ hd).lev d.slot

lemma GoodPast.key_eq (hH : GoodPast G level c H) {d e : Key} (hd : d.birth < k) (he : e.birth < k)
    (eq : vertex H d hd = vertex H e he) : d = e := by
  have B := ((hH.level_eq hd).symm.trans (congrArg level eq)).trans (hH.level_eq he)
  rcases d with ⟨i,q⟩; rcases e with ⟨j,r⟩; dsimp only at B; subst j
  exact congrArg (Key.mk i) ((hH i hd).inj eq)

lemma GoodPast.old_link (hH : GoodPast G level c H) {d e : Key} (de : d.birth < e.birth) (he : e.birth < k)
    (a : Alive H d) :
    (G.Adj (vertex H d (de.trans he)) (vertex H e he) ↔ Shift d.site e.site) ∧
    (Shift d.site e.site → c (vertex H d (de.trans he)) (vertex H e he) = (H e.birth he).p d) :=
  (hH _ he).link d de (a.cut he) (a e.birth he de) e.slot

lemma GoodPast.close (hH : GoodPast G level c H) (heq : ∀ x y, level x = level y → ¬G.Adj x y)
    {d e : Key} (hd : d.birth < k) (he : e.birth < k) (ad : Alive H d) (ae : Alive H e)
    (h : G.Adj (vertex H d hd) (vertex H e he)) : Close d.site e.site := by
  rcases lt_trichotomy d.birth e.birth with de|de|ed
  · exact Or.inl ((hH.old_link de he ad).1.mp h)
  · exact False.elim ((heq _ _ ((hH.level_eq hd).trans (de.trans (hH.level_eq he).symm))) h)
  · exact Or.inr ((hH.old_link ed hd ae).1.mp h.symm)

/-- Proposed earlier neighbors of the family of tag `t`. -/
def offer (H : Hist V k) (t : Tag) (d : Key) : Option V := by
  classical
  exact if hd : d.birth < k then
    if Alive H d ∧ d.addr k = t then some (vertex H d hd) else none
    else none

lemma offer_spec {t : Tag} {x : V} {d : Key} :
    offer H t d = some x ↔ ∃ hd : d.birth < k, Alive H d ∧ d.addr k = t ∧ vertex H d hd = x := by
  classical
  by_cases hd : d.birth < k <;> simp only [offer, hd, ↓reduceDIte]
  · split_ifs <;> simp_all
  · simp

lemma range_offer {t : Tag} {x : V} :
    some x ∈ range (offer H t) ↔ ∃ (d : Key) (hd : d.birth < k), Alive H d ∧ d.addr k = t ∧ vertex H d hd = x := by
  simp only [mem_range, offer_spec]

lemma GoodPast.range_iff (hH : GoodPast G level c H) {t : Tag} {d : Key} (hd : d.birth < k) (ad : Alive H d) :
    some (vertex H d hd) ∈ range (offer H t) ↔ d.addr k = t := by
  constructor
  · rintro h; obtain ⟨e,he,_,ht,hv⟩ := range_offer.mp h
    obtain rfl := hH.key_eq he hd hv
    exact ht
  · exact fun ht ↦ range_offer.mpr ⟨d,hd,ad,ht,rfl⟩

local instance nonemptyRole : Nonempty Role := ⟨(∅ : Set HullTerm)⟩
local instance nontrivialCoord : Nontrivial Coord := inferInstanceAs (Nontrivial (Set (Set Matrix)))
local instance nonemptySite : Nonempty Site := by
  obtain ⟨a,b,h⟩ := exists_pair_lt Coord
  exact ⟨⟨a,b,h⟩⟩
local instance nonemptySlot : Nonempty Slot := ⟨⟨Classical.arbitrary Site, fun _ ↦ Classical.arbitrary Tag⟩⟩

/-- Attach one layer, simultaneously recording a guard for every old pair.
`records` retains only a range of colors, allowing a discarded address to
serve as the test witness. -/
lemma build_sheet (ex : Ext G level) (heq : ∀ x y, level x = level y → ¬G.Adj x y)
    (hc : NoMono G c) (hH : GoodPast G level c H) : ∃ B, Good G level c k H B := by
  classical
  obtain ⟨Z,hZ,lZ,edgeZ⟩ := ex k (offer H) (by
    intro t d v h
    obtain ⟨hd,_,_,rfl⟩ := offer_spec.mp h
    exact (hH.level_eq hd).trans_lt hd) (by
    intro t h
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := h
    obtain ⟨d,hd,ad,_,rfl⟩ := range_offer.mp hx
    obtain ⟨e,he,ae,_,rfl⟩ := range_offer.mp hy
    obtain ⟨f,hf,af,_,rfl⟩ := range_offer.mp hz
    exact no_site_triangle (hH.close heq hd he ad ae xy) (hH.close heq hd hf ad af xz) (hH.close heq he hf ae af yz))
  let F (t : Tag) (z : Twin) (d : Key) := if hd : d.birth < k then c (vertex H d hd) (Z t z) else 0
  choose u hu eu using fun t : Tag ↦ uniform (Key → ℕ) Slot (F t)
  let q₀ : Slot := Classical.arbitrary Slot
  let col (t : Tag) : Key → ℕ := F t (u t q₀)
  have eqcol (d : Key) (hd : d.birth < k) (t : Tag) (q : Slot) :
      c (vertex H d hd) (Z t (u t q)) = col t d := by
    simpa only [col,F,hd,dif_pos] using congrFun (eu t q q₀) d
  let records (t : Tag) (i : Role) (s : Site) : Set ℕ :=
    {n | ∃ h : Addr, Alive H ⟨i,⟨s,h⟩⟩ ∧ h k = t ∧ col t ⟨i,⟨s,h⟩⟩ = n}
  obtain ⟨tag,hTag,eTag⟩ := uniform Record Coord records
  let B : Sheet V := ⟨tag,fun q ↦ Z (tag q.site.a) (u (tag q.site.a) q),fun d ↦ col (tag d.site.b) d⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro q r h
    obtain e : (tag q.site.a, u (tag q.site.a) q) = (tag r.site.a, u (tag r.site.a) r) := hZ h
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    dsimp only at e₁ e₂
    rw [←e₁] at e₂
    exact hu _ e₂
  · intro q
    exact lZ _ _
  · intro d hd ad ret q
    change d.addr k = tag d.site.b at ret
    have ec := (edgeZ (tag q.site.a) (u (tag q.site.a) q) _ ((hH.level_eq hd).trans_lt hd)).trans (hH.range_iff hd ad)
    constructor
    · change G.Adj _ (Z _ _) ↔ d.site.b = q.site.a
      rw [ec, ret, hTag.eq_iff]
    · intro sh
      change d.site.b = q.site.a at sh
      change c _ (Z _ _) = col (tag d.site.b) d
      rw [eqcol, sh]
  · intro d e de ek ad td ae te sh h₁ h₂
    let t := tag d.site.b
    let w := col (tag e.site.b) e
    have hw : w ∈ records (tag e.site.b) e.birth e.site := ⟨e.addr,ae,te,rfl⟩
    have hw' : w ∈ records t e.birth e.site := by rw [show records t = records (tag e.site.b) from eTag _ _]; exact hw
    obtain ⟨h,ah,th,wh⟩ := hw'
    let e' : Key := ⟨e.birth,⟨e.site,h⟩⟩
    have dk := de.trans ek
    let x := vertex H d dk
    let y := vertex H e' ek
    let z := Z t (u t q₀)
    have hh := hH.old_link (d := d) (e := e') de ek ad
    have dx : G.Adj x z := (edgeZ t _ x ((hH.level_eq dk).trans_lt dk)).mpr ((hH.range_iff dk ad).mpr td)
    have ey : G.Adj y z := (edgeZ t _ y ((hH.level_eq (d := e') ek).trans_lt ek)).mpr ((hH.range_iff (d := e') ek ah).mpr th)
    exact hc x y z (hh.1.mpr sh) dx ey ((hh.2 sh).trans (h₁.trans (eqcol d dk t q₀).symm))
      ((eqcol d dk t q₀).trans (h₂.trans (wh.symm.trans (eqcol e' ek t q₀).symm)))

/-- Well-founded dependent choice of the sheets. Only data strictly earlier
than the chosen role occur in its requirements. -/
lemma good_sequence [Nonempty V] (ex : Ext G level) (heq : ∀ x y, level x = level y → ¬G.Adj x y)
    (hc : NoMono G c) : ∃ S : Role → Sheet V, ∀ k, Good G level c k (fun i _ ↦ S i) (S k) := by
  classical
  let back : Sheet V := ⟨fun _ ↦ Classical.arbitrary Tag, fun _ ↦ Classical.arbitrary V,fun _ ↦ 0⟩
  let step (k : Role) (p : Hist V k) : Sheet V :=
    if h : ∃ B, Good G level c k p B then h.choose else back
  let S := wellFounded_lt.fix (C := fun _ : Role ↦ Sheet V) step
  refine ⟨S,fun k ↦ wellFounded_lt.induction (C := fun j ↦ Good G level c j (fun i _ ↦ S i) (S j)) k ?_⟩
  intro j ih
  let p : Hist V j := fun i _ ↦ S i
  have gp : GoodPast G level c p := fun i hi ↦ ih i hi
  have h := build_sheet ex heq hc gp
  have ee : S j = step j p := WellFounded.fix_eq wellFounded_lt step j
  change Good G level c j p (S j)
  rw [ee,show step j p = h.choose by simp only [step,dif_pos h]]
  exact h.choose_spec

/-- The full products of tags provide survivors through all stages. Their
matrices would otherwise be a forbidden coloring of consecutive sites. -/
lemma no_good_sequence (S : Role → Sheet V) (good : ∀ k, Good G level c k (fun i _ ↦ S i) (S k)) : False := by
  let key (i : Role) (s : Site) : Key := ⟨i,⟨s,fun l ↦ (S l).tag s.b⟩⟩
  let m (a b : Coord) (h : a < b) (i j : Role) : ℕ := (S j).p (key i ⟨a,b,h⟩)
  obtain ⟨a,b,d,ab,bd,i,j,k,ij,jk,h₁,h₂⟩ := unavoidable_matrix m
  exact (good k).guard (key i ⟨a,b,ab⟩) (key j ⟨b,d,bd⟩) ij jk (fun _ _ _ ↦ rfl) rfl (fun _ _ _ ↦ rfl) rfl rfl h₁ h₂

/-- A K₄-free graph in which even an ordered pair-coloring `c` cannot
avoid all of the tested monochromatic triangles. -/
theorem witness : ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ∀ c : V → V → ℕ, ¬ NoMono G c := by
  obtain ⟨V,I,G,level,free,ex,heq⟩ := Erdos595Host.exists_host Role Tag Key Twin
  refine ⟨V,I,G,free,fun c hc ↦ ?_⟩
  obtain ⟨S,g⟩ := good_sequence (show Ext G level from ex) heq hc
  exact no_good_sequence S g

end
end Erdos595Construction
