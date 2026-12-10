import Submission.Proof.HeightCalibrateCore
import Submission.Proof.FollowForceFrame

/-! Physical input/output adapters. In `MesoPack.Table` the site and pin
keys ARE ordinary points. Slot color is fixed, and no pin height is present in
`Physical.parent`. `Good.ordinary` uses the *final* ordinary positions, which
need not coincide with the old keys. -/
namespace HeightCalibrate
open Finset Reading Slots Audit104.FollowLocal Audit104.FollowForce
noncomputable section
open scoped Classical ComplexConjugate

namespace Physical
variable (U : MesoPack.Table)
structure Slotted where
  color : ℂ → Fin 3
  role : ∀ h ∈ U.sites, ∀ i, color (U.w h i) = i
  linear : ∀ i j : Fin 3, i ≠ j → Set.InjOn (fun h => (U.w h i,U.w h j)) ↑U.sites

variable {U} (A : Slotted U)
namespace Slotted
def pool (i : Fin 3) := U.pins.filter (A.color · = i)
theorem pool_dis {i j : Fin 3} (h : i ≠ j) : Disjoint (A.pool i) (A.pool j) :=
  disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

def slots : Slots ℂ U.sites where
  hubs := A.pool 2; lefts := A.pool 0; rights := A.pool 1
  hl := A.pool_dis (by decide); hr := A.pool_dis (by decide); lr := A.pool_dis (by decide)
  p e := U.w e 2; q e := U.w e 0; r e := U.w e 1
  p_mem e := mem_filter.mpr ⟨U.pin_mem _ e.2 _,A.role _ e.2 _⟩
  q_mem e := mem_filter.mpr ⟨U.pin_mem _ e.2 _,A.role _ e.2 _⟩
  r_mem e := mem_filter.mpr ⟨U.pin_mem _ e.2 _,A.role _ e.2 _⟩
  pq_inj := fun e f h => Subtype.ext (A.linear 2 0 (by decide) e.2 f.2 h)
  pr_inj := fun e f h => Subtype.ext (A.linear 2 1 (by decide) e.2 f.2 h)
  qr_inj := fun e f h => Subtype.ext (A.linear 0 1 (by decide) e.2 f.2 h)

@[simp] theorem ambient : A.slots.pins = U.pins := by
  ext v; simp only [slots,Audit104.PoleLayer.Table.pins,Audit104.PoleLayer.Table.ends,pool,mem_union,mem_filter]
  generalize A.color v = i; fin_cases i <;> simp

/-- Original dense slotted mark table. This particular parent can be passed to
a physical seed algorithm without supplying any data of the eventual field. -/
theorem parent {B : ℕ} (hb : 0 < B) (large : largeAt B ≤ U.pins.card) (den : U.pins.card^2 ≤ B*U.sites.card) :
    Nonempty (Active A.slots univ B) := parent_first _ _ hb (by simpa using large) (by simpa using den)

end Slotted
open Slotted

/-- Actual restricted table usable by an ordinary (pre-slice) seed algorithm. -/
def restrictSites (s : Finset U.sites) : MesoPack.Table :=
  U.restrict (s.image Subtype.val) (by rintro v hv; obtain ⟨e,_,rfl⟩ := mem_image.mp hv; exact e.property)

@[simp] theorem restrict_count (s : Finset U.sites) : (restrictSites s).sites.card = s.card :=
  card_image_of_injective _ Subtype.val_injective

@[simp] theorem restrict_pins (s : Finset U.sites) : (restrictSites s).pins = used A.slots s := by
  ext i; simp only [restrictSites,MesoPack.Table.restrict,MesoPack.used,mem_biUnion,mem_image,MesoPack.Table.key,
    used,slots,mem_union]; constructor
  · rintro ⟨h,⟨e,he,rfl⟩,j,_,rfl⟩; fin_cases j
    · exact Or.inl (Or.inr ⟨e,he,rfl⟩)
    · exact Or.inr ⟨e,he,rfl⟩
    · exact Or.inl (Or.inl ⟨e,he,rfl⟩)
  · rintro ((⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · exact ⟨e,⟨e,he,rfl⟩,2,mem_univ _,rfl⟩
    · exact ⟨e,⟨e,he,rfl⟩,0,mem_univ _,rfl⟩
    · exact ⟨e,⟨e,he,rfl⟩,1,mem_univ _,rfl⟩
end Physical

namespace Reading
variable {I E F : Type*} [Field F] {G : Reading I E F} {T : Slots I E} {C : Finset E}

/-- Proper split unit readings specialize to ordinary Euclidean unit bars. -/
theorem Good.distance (good : G.Good T C) {e : E} (he : e ∈ C) (i : Fin 3) :
    dist (G.center e) (G.pos (marks T e i)) = 1 := by
  let v := marks T e i
  have id : ((G.pinR v).x-(G.siteR e).x)*((G.pinR v).y-(G.siteR e).y) = 1 := Subtype.ext (good.bars e he i)
  have eq := congrArg G.atMark id
  simp only [map_mul,map_sub,map_one,G.pin_real,G.site_real] at eq
  rw [← map_sub (starRingEnd ℂ),Complex.mul_conj] at eq
  have real : Complex.normSq (G.pos v-G.center e) = 1 := Complex.ofReal_injective eq
  rw [Complex.normSq_eq_norm_sq] at real
  rw [dist_comm,Complex.dist_eq]; change ‖G.pos v-G.center e‖ = 1; nlinarith [norm_nonneg (G.pos v-G.center e)]

private def ordinaryW (G : Reading I E F) (T : Slots I E) (C : Finset E) (z : ℂ) (i : Fin 3) :=
  if h : ∃ e ∈ C, G.center e = z then G.pos (marks T h.choose i) else 0
private theorem wire_eq (good : G.Good T C) {e : E} (he : e ∈ C) (i : Fin 3) : ordinaryW G T C (G.center e) i = G.pos (marks T e i) := by
  have ex : ∃ f ∈ C, G.center f = G.center e := ⟨e,he,rfl⟩
  rw [ordinaryW,dif_pos ex,good.sites ex.choose_spec.1 he ex.choose_spec.2]

theorem marks_inj (T : Slots I E) (e : E) : Function.Injective (marks T e) := by
  have pq : T.p e ≠ T.q e := fun h => disjoint_left.mp T.hl (T.p_mem e) (h ▸ T.q_mem e)
  have pr : T.p e ≠ T.r e := fun h => disjoint_left.mp T.hr (T.p_mem e) (h ▸ T.r_mem e)
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact (pq h).elim | exact (pq h.symm).elim | exact (pr h).elim | exact (pr h.symm).elim | exact (T.qr_ne e h).elim | exact (T.qr_ne e h.symm).elim

/-- No virtual coordinates in a physical wall test: this is a table with
numerical site keys and an actual ordered triple of distinct unit neighbours. -/
def Good.ordinary (good : G.Good T C) : MesoPack.Table where
  sites := C.image G.center
  pins := (used T C).image G.pos
  w := ordinaryW G T C
  pin_mem z hz i := by obtain ⟨e,he,rfl⟩ := mem_image.mp hz; rw [wire_eq good he]; exact mem_image_of_mem _ (marks_used he _)
  distinct z hz := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz; intro i j eq; rw [wire_eq good he,wire_eq good he] at eq
    exact marks_inj T e (good.pins (marks_used he i) (marks_used he j) eq)
  incident z hz i := by obtain ⟨e,he,rfl⟩ := mem_image.mp hz; rw [wire_eq good he]; exact good.distance he _

theorem Good.wires (good : G.Good T C) {e : E} (he : e ∈ C) (i : Fin 3) :
    good.ordinary.w (G.center e) i = G.pos (marks T e i) := wire_eq good he i

theorem Good.site_count (good : G.Good T C) : good.ordinary.sites.card = C.card := card_image_of_injOn good.sites

/-- Export to the native pole-layer API. The roles are trimmed to used pins;
the actual site functions, not anonymous copies of the three bars, are kept. -/
def Good.frame (good : G.Good T C) : Audit104.FollowForce.Frame I C F where
  T := {
    hubs := C.image T.p, lefts := C.image T.q, rights := C.image T.r
    hl := T.hl.mono (by intro _ h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact T.p_mem e) (by intro _ h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact T.q_mem e)
    hr := T.hr.mono (by intro _ h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact T.p_mem e) (by intro _ h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact T.r_mem e)
    lr := T.lr.mono (by intro _ h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact T.q_mem e) (by intro _ h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact T.r_mem e)
    p := T.p ∘ Subtype.val, q := T.q ∘ Subtype.val, r := T.r ∘ Subtype.val
    p_mem := fun e => mem_image_of_mem _ e.property, q_mem := fun e => mem_image_of_mem _ e.property, r_mem := fun e => mem_image_of_mem _ e.property
    pq_inj := fun _ _ eq => Subtype.ext (T.pq_inj eq), pr_inj := fun _ _ eq => Subtype.ext (T.pr_inj eq), qr_inj := fun _ _ eq => Subtype.ext (T.qr_inj eq) }
  pool := used T C
  pin := G.pin
  site := G.site ∘ Subtype.val
  within := by simp [Audit104.PoleLayer.Table.pins,Audit104.PoleLayer.Table.ends,used,union_assoc]
  sep := by
    intro a i hi j hj eq; by_contra ne
    have h := mul_ne_zero_iff.mp (good.pin_sep hi hj ne); cases a
    · exact h.1 (sub_eq_zero.mpr eq)
    · exact h.2 (sub_eq_zero.mpr eq)
  bars := ⟨fun e => good.bars e e.2 2,fun e => good.bars e e.2 0,fun e => good.bars e e.2 1⟩
end Reading
end
end HeightCalibrate
