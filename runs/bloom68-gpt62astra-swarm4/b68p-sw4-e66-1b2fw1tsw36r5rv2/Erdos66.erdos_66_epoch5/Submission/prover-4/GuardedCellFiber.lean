import Submission.GuardedCellBase

/-! Exact, multiplicity-preserving parametrization of the physical cell fiber. -/
noncomputable section
namespace Erdos66.GuardedCell
open Finset

variable {p K R L EB : ℕ} {ED : ℝ} [Fact p.Prime]

/-- The four indices of a candidate: middle carry, root slot, first x/y repeats. -/
abbrev Ticket (R : ℕ) := (Bit × Bit) × (Fin R × Fin R)

/-- Fixed labels, target limbs, and incoming carry. -/
structure Query (p K R : ℕ) where
  i : Fin K
  j : Fin K
  T : Dig p R
  c : Bit

lemma field_eq_of_limb {a b H : ZMod p} {c k : Bit}
    (h : a.val+b.val+c.val = H.val+p*k.val) : a+b+(c.val : ZMod p) = H := by
  simpa using congrArg (Nat.cast : ℕ → ZMod p) h

lemma limb_eq_of_field {a b H : ZMod p} (c : Bit) (h : a+b+(c.val : ZMod p) = H) :
    a.val+b.val+c.val = H.val+p*(bitQuot (ZMod.val_lt a) (ZMod.val_lt b) c).val := by
  have hh : ((a.val+b.val+c.val : ℕ) : ZMod p) = H := by simpa using h
  have hval := congrArg ZMod.val hh
  rw [ZMod.val_natCast] at hval
  rw [←hval]; exact (Nat.mod_add_div _ _).symm

lemma quot_eq_of_limb {n a b H : ℕ} {c k : Bit} (ha : a<n) (hb : b<n) (hH : H<n)
    (h : a+b+c.val = H+n*k.val) : bitQuot ha hb c = k := by
  apply Fin.ext
  change (a+b+c.val)/n = _
  rw [h]; exact join_div hH _

variable (Q : Query p K R) (S : RawMask.Seed p K L EB ED)
namespace Query

def X := Q.T.x - (Q.c.val : ZMod p)
def Y (g : Bit) := Q.T.y - (g.val : ZMod p)
def roots (g : Bit) := RawMask.roots S.off Q.i Q.j Q.X (Q.Y g)

def rawX (g s : Bit) : ZMod p :=
  if h : s.val < (Q.roots S g).card then
    ((Q.roots S g).equivFin.symm ⟨s,h⟩).val else 0

lemma rawX_mem {g s : Bit} (hs : s.val < (Q.roots S g).card) : Q.rawX S g s ∈ Q.roots S g := by
  rw [rawX, dif_pos hs]; exact Subtype.property _

lemma rawX_inj {g s u : Bit} (hs : s.val < (Q.roots S g).card) (hu : u.val < (Q.roots S g).card)
    (eq : Q.rawX S g s = Q.rawX S g u) : s = u := by
  rw [rawX, dif_pos hs, rawX, dif_pos hu] at eq
  have e := (Q.roots S g).equivFin.symm.injective (Subtype.ext eq)
  exact Fin.ext (congrArg (fun k : Fin (Q.roots S g).card => k.val) e)

lemma rawX_surj {g : Bit} {x : ZMod p} (hx : x ∈ Q.roots S g) :
    ∃ s : Bit, s.val < (Q.roots S g).card ∧ Q.rawX S g s = x := by
  let n := (Q.roots S g).equivFin ⟨x,hx⟩
  have hn := n.isLt
  let s : Bit := ⟨n.val, lt_of_lt_of_le hn (S.few _ _ _ _)⟩
  refine ⟨s, hn, ?_⟩
  rw [rawX, dif_pos hn]
  exact congrArg Subtype.val ((Q.roots S g).equivFin.symm_apply_apply ⟨x,hx⟩)

/-- The raw field pair in a given slot (dummy if that slot is unused). -/
def x₁ (s : Bit × Bit) := Q.rawX S s.1 s.2
def x₂ (s : Bit × Bit) := Q.X - Q.x₁ S s
def y₁ (s : Bit × Bit) := ordinate S Q.i (Q.x₁ S s)
def y₂ (s : Bit × Bit) := ordinate S Q.j (Q.x₂ S s)
def k (s : Bit × Bit) := bitQuot (ZMod.val_lt (Q.x₁ S s)) (ZMod.val_lt (Q.x₂ S s)) Q.c
def l (s : Bit × Bit) := bitQuot (ZMod.val_lt (Q.y₁ S s)) (ZMod.val_lt (Q.y₂ S s)) s.1

def valid (w : Ticket R) : Prop :=
  w.1.2.val < (Q.roots S w.1.1).card ∧ bump Q.T.hx w.2.1 (Q.k S w.1) = w.1.1

def tickets : Finset (Ticket R) := by classical exact univ.filter (Q.valid S)
@[simp] lemma mem_tickets {w : Ticket R} : w ∈ Q.tickets S ↔ Q.valid S w := by classical simp [tickets]

def a (w : Ticket R) : Dig p R := ⟨Q.x₁ S w.1, w.2.1, Q.y₁ S w.1, w.2.2⟩
def b (w : Ticket R) : Dig p R :=
  ⟨Q.x₂ S w.1, mate Q.T.hx w.2.1 (Q.k S w.1), Q.y₂ S w.1, mate Q.T.hy w.2.2 (Q.l S w.1)⟩
def out (w : Ticket R) := bump Q.T.hy w.2.2 (Q.l S w.1)
def values (w : Ticket R) : ℕ × ℕ := ((Q.a S w).pack,(Q.b S w).pack)

def link (w : Ticket R) (hw : Q.valid S w) : Link Q.T (Q.a S w) (Q.b S w) Q.c where
  k := Q.k S w.1
  g := w.1.1
  l := Q.l S w.1
  o := Q.out S w
  ex := limb_eq_of_field Q.c (by dsimp [a,b,x₂,X]; abel)
  eh := hw.2 ▸ mate_eq Q.T.hx w.2.1 (Q.k S w.1)
  ey := limb_eq_of_field w.1.1 (by
    have hm := Q.rawX_mem S hw.1
    have hh := (mem_filter.mp hm).2
    change Q.y₁ S w.1 + Q.y₂ S w.1 = Q.Y w.1.1 at hh
    change Q.y₁ S w.1 + Q.y₂ S w.1 + _ = _
    rw [hh,Y]; abel)
  ev := mate_eq Q.T.hy w.2.2 (Q.l S w.1)

/-- All accepted field/repeat solutions occur, including boundary repeats. -/
lemma complete {d e : Dig p R} (hd : mask S Q.i d) (he : mask S Q.j e)
    (v : Link Q.T d e Q.c) : ∃ w : Ticket R, Q.valid S w ∧ Q.a S w = d ∧ Q.b S w = e := by
  have he₁ : e.x = Q.X - d.x := by
    have := field_eq_of_limb v.ex
    unfold X; linear_combination this
  have hy : d.y+e.y = Q.Y v.g := by
    have := field_eq_of_limb v.ey
    unfold Y; linear_combination this
  have hx : d.x ∈ Q.roots S v.g := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change ordinate S Q.i d.x + ordinate S Q.j (Q.X-d.x) = Q.Y v.g
    rw [←he₁, ←hd, ←he, hy]
  obtain ⟨s,hs,hx'⟩ := Q.rawX_surj S hx
  let u : Bit × Bit := (v.g,s)
  have hx₁ : Q.x₁ S u = d.x := hx'
  have hx₂ : Q.x₂ S u = e.x := by rw [x₂,hx₁,he₁]
  have hy₁ : Q.y₁ S u = d.y := by rw [y₁,hx₁,hd]
  have hy₂ : Q.y₂ S u = e.y := by rw [y₂,hx₂,he]
  have hk : Q.k S u = v.k := by
    unfold k; apply quot_eq_of_limb _ _ (ZMod.val_lt Q.T.x); simpa [hx₁,hx₂] using v.ex
  have hl : Q.l S u = v.l := by
    unfold l; apply quot_eq_of_limb _ _ (ZMod.val_lt Q.T.y); simpa [hy₁,hy₂,u] using v.ey
  obtain ⟨hmat, hmid⟩ := mate_unique v.eh
  obtain ⟨hmat', _⟩ := mate_unique v.ev
  refine ⟨(u,d.hx,d.hy), ⟨hs, ?_⟩, ?_, ?_⟩
  · change bump Q.T.hx d.hx (Q.k S u) = v.g
    rw [hk, ←hmid]
  · exact Dig.ext hx₁ rfl hy₁ rfl
  · exact Dig.ext hx₂ (by change mate _ _ (Q.k S u) = _; rw [hk,←hmat]) hy₂
      (by change mate _ _ (Q.l S u) = _; rw [hl,←hmat'])

lemma values_inj (hR : 0<R) : Set.InjOn (Q.values S) ↑(Q.tickets S) := by
  rintro w hw v hv eq
  change w ∈ Q.tickets S at hw; change v ∈ Q.tickets S at hv
  rw [mem_tickets] at hw hv
  have ha : Q.a S w = Q.a S v := by
    simpa [values, unpack_pack] using congrArg (fun z : ℕ × ℕ => unpack p R hR z.1) eq
  have hb : Q.b S w = Q.b S v := by
    simpa [values, unpack_pack] using congrArg (fun z : ℕ × ℕ => unpack p R hR z.2) eq
  have ex := congrArg Dig.x ha
  have ex' := congrArg Dig.x hb
  change Q.x₁ S w.1 = Q.x₁ S v.1 at ex
  change Q.x₂ S w.1 = Q.x₂ S v.1 at ex'
  have hk : Q.k S w.1 = Q.k S v.1 := by apply Fin.ext; simp [k, bitQuot, ex,ex']
  have erh := congrArg Dig.hx ha
  have erv := congrArg Dig.hy ha
  change w.2.1 = v.2.1 at erh
  have hg : w.1.1 = v.1.1 := by rw [←hw.2,←hv.2,hk,erh]
  refine Prod.ext (Prod.ext hg ?_) (Prod.ext erh erv)
  apply Q.rawX_inj S hw.1 (hg ▸ hv.1)
  simpa only [x₁, hg] using ex

end Query

variable (F : Family) (lo hi stage : ℕ → ℕ)

/-- Equality as finsets, with an injective parameter map on the accepted tickets. -/
theorem fiber_eq (f i j : ℕ) (T : Dig (F.p f) (F.R f)) (c : Bit) :
    let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,c⟩
    (layout F lo hi stage).fiber f i j T.pack c = (Q.tickets (F.seed f)).image (Q.values (F.seed f)) := by
  classical
  intro Q
  let S := F.seed f
  ext ⟨d,e⟩
  rw [Geom.Layout.mem_fiber, mem_image]
  constructor
  · rintro ⟨hd,he,ht,hm,hn⟩
    change d < (F.p f*F.R f)^2 at hd
    change e < (F.p f*F.R f)^2 at he
    let a := unpack (F.p f) (F.R f) (F.hR f) d
    let b := unpack (F.p f) (F.R f) (F.hR f) e
    have ha : a.pack = d := pack_unpack _ hd
    have hb : b.pack = e := pack_unpack _ he
    obtain ⟨v⟩ : Nonempty (Link T a b c) := link_exists (by rw [ha,hb]; exact ht)
    obtain ⟨w,hw,hw₁,hw₂⟩ := Q.complete S hm hn v
    exact ⟨w, (Q.mem_tickets S).mpr hw, by change ((Q.a S w).pack,(Q.b S w).pack) = _; rw [hw₁,hw₂,ha,hb]⟩
  · rintro ⟨w,hw,eq⟩
    have hw' := (Q.mem_tickets S).mp hw
    have ht := (Q.link S w hw').total
    have heq := Prod.ext_iff.mp eq
    change (Q.a S w).pack = d ∧ (Q.b S w).pack = e at heq
    rw [←heq.1, ←heq.2]
    refine ⟨(Q.a S w).pack_lt, (Q.b S w).pack_lt, ?_, ?_, ?_⟩
    · change (_+_+Q.c.val) % (F.p f * F.R f)^2 = Q.T.pack
      rw [ht]; exact join_mod Q.T.pack_lt _
    · change mask S Q.i (unpack _ _ _ _)
      rw [unpack_pack]; rfl
    · change mask S Q.j (unpack _ _ _ _)
      rw [unpack_pack]; rfl

end Erdos66.GuardedCell
