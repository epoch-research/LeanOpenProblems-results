import Submission.Proof.PlaceEqualFrame
import Submission.Proof.PlaceOrderFork
import Submission.Proof.PlaceOrderLevel
import Submission.Proof.PlaceShortRectangle

/-! # Exact antipodal tables and balls
The independent physical site labels are never replaced by residue labels. Only
injectivity of the *pair* of exact site coordinates is needed. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {T : Table}

structure Raw (K : Type*) [Field K] (T : Table) where
  site : ℂ → Point K
  pin : ℂ → Point K
  inj : Set.InjOn site T.sites
  bar : ∀ h∈T.sites, ∀ i, Bar (site h) (pin (T.w h i))
namespace Raw
variable (B : Raw K T)
def ofBars (b : Bars (K:=K) T) : Raw K T := ⟨b.site,b.pin,fun _ hi _ hj e => b.sx hi hj (congrArg Prod.fst e),b.bar⟩
def cut {S : Finset ℂ} (hs : S⊆T.sites) : Raw K (T.restrict S hs) := ⟨B.site,B.pin,B.inj.mono hs,fun h hh => B.bar h (hs hh)⟩
abbrev z (h : ℂ) := (B.site h).1
abbrev w (h : ℂ) := (B.site h).2
abbrev s (p : ℂ) := (B.pin p).1
abbrev pole (h : ℂ) (i : Fin 3) := B.s (T.w h i)
abbrev sp (h : ℂ) (i : Fin 3) := B.z h-B.pole h i
abbrev defect (h : ℂ) := 2*B.z h-B.pole h 0-B.pole h 1
abbrev depth (C : Clock K) (h : ℂ) := C.ord (B.defect h)
theorem apart {f g} (hf : f∈T.sites) (hg : g∈T.sites) (ne : f≠g) {i : Fin 3} (same : T.w f i=T.w g i) : B.z f≠B.z g := by
  intro e; apply ne (B.inj hf hg (Prod.ext e ?_)); rw [← (B.bar f hf i).read,← (B.bar g hg i).read,same]; exact congrArg _ e

def scaleBy (r : K) (hr : r≠0) : Raw K T where
  site := scale r ∘ B.site
  pin := scale r ∘ B.pin
  inj := fun _ hf _ hg e => B.inj hf hg (Prod.ext ((div_left_inj' hr).mp (congrArg Prod.fst e)) (mul_right_cancel₀ hr (congrArg Prod.snd e)))
  bar h hh i := by have e := B.bar h hh i; dsimp [Bar,scale] at *; rw [← sub_div,← sub_mul]; field_simp; exact e

def map (φ : K →+* L) : Raw L T := ⟨mapPt φ ∘ B.site,mapPt φ ∘ B.pin,fun _ hf _ hg e => B.inj hf hg (Prod.ext (φ.injective (congrArg Prod.fst e)) (φ.injective (congrArg Prod.snd e))),fun h hh i => by simpa [Bar,mapPt,←map_sub,←map_mul] using congrArg φ (B.bar h hh i)⟩
end Raw

variable {D : Gauge K Γ} {C : Clock K} {B : Raw K T} {n d : ℤ} {x y z : K}
theorem near_sub (h : D.Near n x) (j : D.Near n y) : D.Near n (x-y) := D.v.map_sub_le h j
theorem near_chain (h : D.Near n (x-y)) (j : D.Near n (y-z)) : D.Near n (x-z) := by simpa only [sub_add_sub_cancel] using near_add h j
theorem deep_chain (h : D.Deep n (x-y)) (j : D.Deep n (y-z)) : D.Deep n (x-z) := by simpa only [Gauge.Deep,sub_add_sub_cancel] using D.v.map_add_lt h j

def ballRel (D : Gauge K Γ) (d : ℤ) : Setoid K where
  r x y := D.Near d (x-y)
  iseqv := ⟨fun x => by rw [sub_self]; exact (deep_zero D d).le,fun h => near_flip h, fun h j => near_chain h j⟩
def ballKey (D : Gauge K Γ) (d : ℤ) (x : K) := Quotient.mk (ballRel D d) x
theorem key_eq : ballKey D d x=ballKey D d y ↔ D.Near d (x-y) := Quotient.eq

theorem two_res (C : Clock K) : Res C 2 2 := by simpa only [one_add_one_eq_two] using res_add (show Res C 1 1 from ⟨one_mem _,map_one _⟩) (show Res C 1 1 from ⟨one_mem _,map_one _⟩)
theorem two_at (C : Clock K) [CharZero C.k] : (G C).At 0 2 := at_res (two_res C) (by norm_num)
theorem rd_near (h : (G C).Near 0 (x-y)) : Res C (x-y) (rd C x-rd C y) :=
  rd_sub C ((Audit104.Height.Valuation.mem_valuationSubring_iff_ord_nonneg C.v).mp (by simpa [Gauge.Near,G,clockGauge] using h))
theorem rd_same (h : (G C).Near 0 (x-y)) : rd C x=rd C y ↔ (G C).Deep 0 (x-y) := by
  have r := rd_near h; rw [deep_res]; exact ⟨fun e => by simpa [e] using r,fun e => sub_eq_zero.mp (r.unique e)⟩

structure AntiAt (D : Gauge K Γ) (B : Raw K T) (a : ℤ) (h : ℂ) : Prop where
  left : D.At a (B.sp h 0)
  right : D.At a (B.sp h 1)
  high : ∃ b : ℤ, a<b ∧ D.At b (B.sp h 2)
  opp : D.Deep a (B.defect h)

theorem AntiAt.sep {xh : ℂ} (H : AntiAt D B n xh) (two : D.At 0 2) {i j : Fin 3} (ij : i≠j) : D.At n (B.pole xh i-B.pole xh j) := by
  obtain ⟨b,gt,hi⟩ := H.high
  have ab := (show D.At n (2*B.sp xh 0) by simpa using two.mul H.left).sub_small H.opp
  rw [show 2*B.sp xh 0-B.defect xh=B.pole xh 1-B.pole xh 0 by unfold Raw.defect Raw.sp; ring] at ab
  have ac := H.left.sub_small (hi.deep gt); have bc := H.right.sub_small (hi.deep gt)
  change D.At n ((_ - _) - (_ - _)) at ac bc
  rw [sub_sub_sub_cancel_left] at ac bc
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | exact ab | exact ab.flip | exact ac | exact ac.flip | exact bc | exact bc.flip

structure Packet (C : Clock K) (B : Raw K T) : Prop where
  mark : ∀ h∈T.sites, AntiAt (G C) B 0 h
  zx : ∀ f∈T.sites, ∀ g∈T.sites, (G C).Deep 0 (B.z f-B.z g)
  wy : ∀ f∈T.sites, ∀ g∈T.sites, (G C).Deep 0 (B.w f-B.w g)
  pa : ∀ f∈T.sites, ∀ g∈T.sites, (G C).Deep 0 (B.pole f 0-B.pole g 0)
  pb : ∀ f∈T.sites, ∀ g∈T.sites, (G C).Deep 0 (B.pole f 1-B.pole g 1)

theorem Packet.cut (P : Packet C B) {S} (hs : S⊆T.sites) : Packet C (B.cut hs) :=
  ⟨fun h hh => ⟨(P.mark h (hs hh)).left,(P.mark h (hs hh)).right,(P.mark h (hs hh)).high,(P.mark h (hs hh)).opp⟩,fun _ hf _ hg => P.zx _ (hs hf) _ (hs hg),fun _ hf _ hg => P.wy _ (hs hf) _ (hs hg),fun _ hf _ hg => P.pa _ (hs hf) _ (hs hg),fun _ hf _ hg => P.pb _ (hs hf) _ (hs hg)⟩

end
end PlaceAnti
