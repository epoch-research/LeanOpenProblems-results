import Submission.E66ProfileAtlas
import Submission.E66ProfilePredicate

/-! Assemble one transported pair and recover native observations on both
snapshots. In particular a raw graph query keeps its old *own* index. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66Cohort E66CarryProduct E66PrimeChart Finset
open scoped Classical
namespace Atlas
variable (A : Atlas)

structure Rebuilt (τ : Shift) (m a b c d : ℕ) : Prop where
  sum : c+d=m
  lOff : Off A.slots a c
  rOff : Off A.slots b d
  carries : ∀ j∈boundaries (tiles A.topBits A.slots) A.topBits, trueBit c d j=trueBit a b j
  colored : ∀ e∈A.stable, ColoredStep A.P e τ A.l A.r (A.P.tag A.l a) (A.P.tag A.r b) m a b
    (e.xs.value c) (e.xs.value d) (e.ys.value c) (e.ys.value d)

theorem rebuild {τ : Shift} {n m a b : ℕ} (reg : (A.P.layout A.l).Regular) (hab : a+b=n)
    (hi : n/2^A.topBits=m/2^A.topBits) (raw : ∀ j∈A.raw, (one j).value n=(one j).value m)
    (hs : ∀ e : A.stable, ∃ vx wx vy wy, ColoredStep A.P e τ A.l A.r (A.P.tag A.l a) (A.P.tag A.r b) m a b vx wx vy wy) :
    ∃ c d, A.Rebuilt τ m a b c d := by
  choose vx wx vy wy hh using hs
  let val (p : A.stable × Bool) := if p.2 then (vy p.1,wy p.1) else (vx p.1,wx p.1)
  have HV (p : A.stable × Bool) : Step A.P.toNative (A.port p) m a b (val p).1 (val p).2 := by
    obtain ⟨e,i⟩ := p; cases i; exacts [(hh e).xs,(hh e).ys]
  let f := Function.extend A.port val (fun u => (u.value a,u.value b))
  have pf (p) : f (A.port p)=val p := (A.port_injective reg).extend_apply ..
  have rf (j) (hj : j∈A.raw) : f (one j)=((one j).value a,(one j).value b) := by
    apply Function.extend_apply'; rintro ⟨p,hp⟩
    exact (mem_filter.mp hj).2 (A.port p) (A.port_mem p) (hp ▸ (one_contains j j).mpr rfl)
  have check (u : Slot) (hu : u∈tiles A.topBits A.slots) :
      (f u).1<u.radix ∧ (f u).2<u.radix ∧ (f u).1+(f u).2+(trueBit a b u.start).val=u.value m+u.radix*(trueBit a b u.stop).val := by
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hu; rw [pf]; exact ⟨(HV p).fit.1,(HV p).fit.2,(HV p).bal⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hu; rw [rf j hj,←raw j hj]
      exact ⟨Slot.value_lt ..,Slot.value_lt ..,slot_sum hab _⟩
  obtain ⟨c,d,hsum,lo,ro,reads,carries⟩ := splice (A.tiling reg) hab hi (fun u => (f u.val).1) (fun u => (f u.val).2)
    (fun u => ⟨(check _ u.property).1,(check _ u.property).2.1⟩) (fun u => (check _ u.property).2.2)
    (fun j hj => ⟨congrArg Prod.fst (rf j hj),congrArg Prod.snd (rf j hj)⟩)
  refine ⟨c,d,hsum,lo,ro,carries,?_⟩
  intro e he
  have read (p : A.stable × Bool) : (A.port p).value c=(val p).1 ∧ (A.port p).value d=(val p).2 := by
    have eq := reads ⟨A.port p,mem_union_left _ (A.port_mem p)⟩
    exact ⟨eq.1.trans (congrArg Prod.fst (pf p)), eq.2.trans (congrArg Prod.snd (pf p))⟩
  have x := read (⟨e,he⟩,false); have y := read (⟨e,he⟩,true)
  change e.xs.value c=vx ⟨e,he⟩ ∧ e.xs.value d=wx ⟨e,he⟩ at x
  change e.ys.value c=vy ⟨e,he⟩ ∧ e.ys.value d=wy ⟨e,he⟩ at y
  rw [x.1,x.2,y.1,y.2]; exact hh ⟨e,he⟩

variable {A} {τ : Shift} {a b c d m : ℕ}
namespace Rebuilt
variable (H : A.Rebuilt τ m a b c d)
include H

theorem stable_slot {u : Slot} (hu : u∈A.slots) : Step A.P.toNative u m a b (u.value c) (u.value d) := by
  obtain ⟨⟨⟨e,he⟩,i⟩,_,rfl⟩ := mem_image.mp hu; cases i; exacts [(H.colored e he).xs,(H.colored e he).ys]

theorem wrappers {s : ℕ} (reg : (A.P.layout s).Regular) (hL : A.stable ⊆ (A.P.layout s).links)
    {u : Slot} (hu : u∈(A.P.layout s).slots) :
    (A.P.pad u c=A.P.pad u a ∧ A.P.pad u d=A.P.pad u b) ∧ (A.P.rep u c=A.P.rep u a ∧ A.P.rep u d=A.P.rep u b) := by
  by_cases h : u∈A.slots
  · exact ⟨(H.stable_slot h).pad,(H.stable_slot h).rep⟩
  have hr : ∀ j, u.contains j → ∀ v∈A.slots, ¬v.contains j := by
    intro j hj v hv hvj
    have htil := reg.slots_tiling
    have eq := (htil.2 j (Nat.zero_le _) (hj.2.trans_le (htil.1 u hu).2.2)).unique ⟨A.slots_in hL hv,hvj⟩ ⟨hu,hj⟩
    exact h (eq ▸ hv)
  have x := H.lOff.value u hr; have y := H.rOff.value u hr
  simp only [Native.pad,Native.rep,←x,←y,and_self]

theorem tags {s t : ℕ} (hl : A.P.tagMod s ∣ A.M) (hr : A.P.tagMod t ∣ A.M) : A.P.tag s c=A.P.tag s a ∧ A.P.tag t d=A.P.tag t b := by
  have h₁ := congrArg (·%A.P.tagMod s) (A.wide_eq H.lOff)
  have h₂ := congrArg (·%A.P.tagMod t) (A.wide_eq H.rOff)
  exact ⟨by simpa only [SitePlan.tag,Nat.mod_mod_of_dvd _ hl] using h₁.symm, by simpa only [SitePlan.tag,Nat.mod_mod_of_dvd _ hr] using h₂.symm⟩

theorem poses_eq {s : ℕ} (regL : (A.P.layout A.l).Regular) (reg : (A.P.layout s).Regular)
    (hL : A.stable ⊆ (A.P.layout s).links) (hs : A.lg s≤A.topBits) {u : Slot} (hu : u∈(A.P.layout s).slots) :
    poses A.P.toNative u c d=poses A.P.toNative u a b := by
  apply Prod.ext
  · exact H.carries _ (A.own_boundaries hL hs regL reg hu).2
  · apply Fin.ext
    change (A.P.pad u c+A.P.pad u d+(trueBit c d u.start).val)/_= _
    rw [(H.wrappers reg hL hu).1.1,(H.wrappers reg hL hu).1.2,H.carries _ (A.own_boundaries hL hs regL reg hu).1]; rfl

omit H in
theorem pass_colors {s : ℕ} {v w : ℕ} (reg : (A.P.layout s).Regular) (hL : A.stable ⊆ (A.P.layout s).links)
    (off : Off A.slots v w) (htag : A.P.tag s w=A.P.tag s v)
    (lift : ∀ e∈A.stable, A.P.curve τ s (A.P.idx s w) (A.P.tag s v) e (A.P.dat e.xs w) (A.P.dat e.ys w) ∧
       A.P.color e (A.P.tag s v) (A.P.dat e.xs w)=A.P.color e (A.P.tag s v) (A.P.dat e.xs v))
    (allow : A.P.allowedAt τ s v) : A.P.allowedAt τ s w ∧ ∀ e∈(A.P.layout s).links,
       A.P.color e (A.P.tag s w) (A.P.dat e.xs w)=A.P.color e (A.P.tag s v) (A.P.dat e.xs v) := by
  have hidx := A.idx_eq off reg hL
  have chk (e : Link) (he : e∈(A.P.layout s).links) : A.P.curve τ s (A.P.idx s w) (A.P.tag s w) e (A.P.dat e.xs w) (A.P.dat e.ys w) ∧ A.P.color e (A.P.tag s w) (A.P.dat e.xs w)=A.P.color e (A.P.tag s v) (A.P.dat e.xs v) := by
    rw [htag]; by_cases h : e∈A.stable
    · exact lift e h
    · obtain ⟨hx,hy⟩ := A.raw_values reg hL he h off
      exact ⟨by simpa only [←hidx,Native.dat,←hx,←hy] using allow e he,by simp only [Native.dat,←hx]⟩
  exact ⟨fun e he => (chk e he).1,fun e he => (chk e he).2⟩

end Rebuilt

/-- Equality of actual named slot/link sets, with the exact raw extra reads
and with no dependence on any ordering of natural key IDs. -/
theorem eq_keyAt {P : SitePlan} {s v w : ℕ} (idx : P.idx s w=P.idx s v) (tag : P.tag s w=P.tag s v)
    (pr : ∀ u∈(P.layout s).slots, P.pad u w=P.pad u v ∧ P.rep u w=P.rep u v)
    (col : ∀ e∈(P.layout s).links, P.color e (P.tag s w) (P.dat e.xs w)=P.color e (P.tag s v) (P.dat e.xs v))
    (raw : ∀ u∈P.extra s, u.value w=u.value v) : P.keyAt s w=P.keyAt s v := by
  apply (P.keyAt_eq_iff ..).mpr
  unfold SitePlan.obsAt
  congr 1; apply Prod.ext idx; apply Prod.ext tag; apply Prod.ext; · exact image_congr fun u hu => by rw [(pr u hu).1,(pr u hu).2]
  apply Prod.ext
  · exact image_congr fun e he => by rw [col e he]
  · exact image_congr fun u hu => by rw [raw u hu]

end Atlas
end E66ProfilePhysical
