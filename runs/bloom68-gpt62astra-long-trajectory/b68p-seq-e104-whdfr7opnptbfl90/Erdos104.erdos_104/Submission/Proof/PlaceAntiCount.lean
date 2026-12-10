import Submission.Proof.PlaceAntiSupplies
import Submission.Proof.PlaceAntiStars
import Submission.Proof.PlaceOrderStrict

/-! # Prescribed depth, common-root readout, and the two reference laws -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Raw K T} {s : K}
set_option backward.isDefEq.respectTransparency false

def Fixed (C : Clock K) (B : Raw K T) := ∃ s d, Anchor C B s d

theorem fixed_law (H : Supplies.{u}) : Law (Model (@Fixed.{u})) := by
  apply split_law H.boxed.relative 1; intro η hp
  refine ⟨1/η,by positivity,fun T ⟨K,inst,C,cz,B,s,d,A⟩ => ?_⟩
  let : DecidableEq (Quotient (ballRel (G C) d) × Quotient (ballRel (G C) (d+d))) := Classical.decEq _
  let z := boxKey C B s d; have ex := A.boxes
  refine ⟨_,z,ex.1,ex.2.1,ex.2.2.1,fun u hu => ?_,?_⟩
  · obtain ⟨f,hf,eq⟩ := mem_image.mp hu; have hh := fiber_mem (z:=z) hf eq
    let S := fiber T z u; have hs : S⊆T.sites := fiber_sub ..
    exact ⟨K,inst,C,cz,B.cut hs,s,d,f,A.cut hs,hh,fun h hR => (fiber_eq (T:=T) (z:=z) hR).trans eq.symm⟩
  · apply (Nat.cast_le (α:=ℝ).mpr ex.2.2.2).trans; by_cases e : 1/η≤size T
    · nlinarith only [(div_le_iff₀ hp).mp e,mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp e) (Nat.cast_nonneg T.pins.card),show 0≤1/η by positivity]
    · linarith only [not_le.mp e,mul_nonneg hp.le (sq_nonneg (size T))]

/-- Freeze *inside one child*. `d` need not be chosen independently of the
table. The empty fiber has no depth requirement. -/
theorem freeze (P : Packet C B) {S} (hs:S⊆T.sites) {d : ℤ} (nz:∀ f∈S,B.defect f≠0)
    (eq:∀ f∈S,B.depth C f=d) (anc:∀ f∈S,(G C).Near (B.depth C f) (B.pole f 0-s)) : Fixed C (B.cut hs) := by
  rcases S.eq_empty_or_nonempty with z|⟨f,hf⟩
  · exact ⟨s,1,P.cut hs,by decide,fun h hh => False.elim (by simpa [z] using (show h∈S from hh)),fun h hh => False.elim (by simpa [z] using (show h∈S from hh))⟩
  · have v := clock_at C _ (nz f hf); have gt := (G C).anti.lt_iff_gt.mp (v.symm.trans_lt (P.mark _ (hs hf)).opp)
    exact ⟨s,d,P.cut hs,(eq f hf) ▸ gt,fun h hh => (eq h hh) ▸ clock_at C _ (nz h hh),fun h hh => (eq h hh) ▸ anc h hh⟩

def Balanced (C : Clock K) (B : Raw K T) := ∃ s t : K, Packet C B ∧ ∀ f∈T.sites,
    B.defect f≠0 ∧ (G C).At (B.depth C f) (B.pole f 0-s) ∧ (G C).At (B.depth C f) (B.pole f 1-t)

theorem balanced_law (H : Supplies.{u}) : Law (Model (@Balanced.{u})) := by
  apply matched_law (fixed_law.{u} H); rintro T ⟨K,inst,C,cz,B,s,t,P,ok⟩
  let z := B.depth C
  refine ⟨ℤ,z,fun p => C.ord (B.s p-s),fun p => C.ord (B.s p-t),0,1,by decide,fun h hh => (clock_ord (ok h hh).2.1).symm,fun h hh => (clock_ord (ok h hh).2.2).symm,fun r => ?_⟩
  let S := fiber T z r; have hs : S⊆T.sites := fiber_sub ..
  exact ⟨K,inst,C,cz,B.cut hs,freeze P hs (fun h hh => (ok h (hs hh)).1) (fun _ hh => fiber_eq (z:=z) hh) (fun h hh => (ok h (hs hh)).2.1.le)⟩

theorem hfreeze (P : StrictRef C B s) {S} (hs:S⊆T.sites) {d : ℤ} (eq : ∀ h∈S,B.depth C h=d) : HFixed C (B.cut hs) := by
  rcases S.eq_empty_or_nonempty with z|⟨f,hf⟩
  · refine ⟨s,1,⟨P.packet.cut hs,by decide,?_,?_⟩,?_⟩ <;> intro h hh <;> exact False.elim (by simpa [z] using (show h∈S from hh))
  · exact ⟨s,d,⟨P.packet.cut hs,(eq f hf) ▸ (P.base (hs hf)).1,fun h hh => (eq h hh) ▸ clock_at C _ (P.nz _ (hs hh)),fun h hh => (eq h hh) ▸ (P.strict _ (hs hh)).le⟩,fun h hh => (eq h hh) ▸ P.strict _ (hs hh)⟩

def VTest (C : Clock K) (B : Raw K T) := ∃ s x y, StrictRef C B s ∧ ∀ h∈T.sites,VTag T (B.depth C) x y h

theorem v_law (H : Law Horizontal) (sec : Law FlatSec.{u}) : Law (Model (@VTest.{u})) := by
  apply matched_law (hfixed_law H sec); rintro T ⟨K,inst,C,cz,B,s,x,y,S,ok⟩
  let z := B.depth C
  refine ⟨ℤ,z,fun p => y p/2,x,0,2,by decide,fun f hf => ?_,fun f hf => (ok f hf).1.symm,fun r => ?_⟩
  · have e := (ok f hf).2; change B.depth C f=y (T.w f 0)/2; omega
  · have sub := fiber_sub T z r; exact ⟨K,inst,C,cz,B.cut sub,hfreeze S sub (fun _ hh => fiber_eq (z:=z) hh)⟩

theorem e_cells [CharZero C.k] (P : StrictRef C B s) {x y μ : ℂ → ℤ} {S} (hs:S⊆T.sites) (ok : ∀ f∈S, ETag T (B.depth C) μ x y f) : AdditiveCells (Model (@HFixed.{u})) (T.restrict S hs) := by
  let T' := T.restrict S hs; let z f := (x (T.w f 2),y (T.w f 0))
  refine ⟨x,y,fun p => -μ p,fun f hf => ?_,fun r _ => ?_⟩
  · obtain ⟨a,b⟩ := ok f hf; change x (T.w f 2)=y (T.w f 0) + -μ (T.w f 1); omega
  · have sub := fiber_sub T' z r; have p := P.cut hs; refine ⟨K,inferInstance,C,inferInstance,(B.cut hs).cut sub,hfreeze p sub (d:=r.2-r.1) ?_⟩
    intro f hf; have e := fiber_eq (T:=T') (z:=z) hf; have a := congrArg Prod.fst e; have b := congrArg Prod.snd e; dsimp only [z] at a b; have rd := (ok f (sub hf)).2; change B.depth C f=r.2-r.1; omega

theorem root_bill (H : Law Horizontal) (sec : Law FlatSec.{u}) {η : ℝ} (hp:0<η) : ∃ M : ℝ,0≤M ∧ ∀ {K : Type u} [Field K] {T : Table} {C : Clock K} [CharZero C.k] {B : Raw K T} {s : K}, StrictRef C B s → ∀ x y μ S (_hs:S⊆T.sites),
    (∀ h∈S,ETag T (B.depth C) μ x y h ∨ VTag T (B.depth C) x y h) → (S.card:ℝ)≤η*(size T)^2+M := by
  obtain ⟨L,hL,ec⟩ := horizontal_add H (hfixed_law H sec) (η/2) (half_pos hp); obtain ⟨M,hM,vc⟩ := v_law H sec (η/2) (half_pos hp)
  refine ⟨L+M,by positivity,fun {K} inst {T C} cz {B s} st x y μ S hs ok => ?_⟩
  let E := ETag T (B.depth C) μ x y; let A := S.filter E; let D := S.filter (fun f => ¬E f)
  have a : A⊆S := filter_subset ..; have b : D⊆S := filter_subset ..; have as' := a.trans hs; have bs := b.trans hs
  have le := cut_bill (half_pos hp).le ec as' (e_cells st as' (fun _ hh => (mem_filter.mp hh).2))
  have lv := cut_bill (half_pos hp).le vc bs ⟨K,inst,C,cz,B.cut bs,s,x,y,st.cut bs,fun f hf => (ok f (b hf)).resolve_left (mem_filter.mp hf).2⟩
  have eq : (A.card:ℝ)+D.card=S.card := by exact_mod_cast card_filter_add_card_filter_not (s:=S) E
  linarith

def Signed (C : Clock K) (B : Raw K T) := ∃ s, StrictRef C B s ∧ NonCancel C B s

theorem signed_law (H : Law Horizontal) (sec : Law FlatSec.{u}) : Law (Model (@Signed.{u})) := by
  intro ε he; let η := ε^3/64000000; have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,cap⟩ := root_bill H sec hp
  refine ⟨(128/ε)^2+L/η,by positivity,fun T ⟨K,inst,C,cz,B,s,P,U⟩ => ?_⟩
  have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
  by_cases big : 128≤ε*size T
  · by_cases dense : ε*(size T)^2≤mass T
    · let φ := algebraMap K (AlgebraicClosure K); let Z := B.map φ
      obtain ⟨V,D,faith⟩ := prolong C φ
      obtain ⟨p,_,q,_,o,_,bill⟩ := shared_probe (fun p q => probeList_card (Z.pin p) (Z.pin q)) (routes P U φ D faith) he big dense
      let x := X D o ∘ Z.pin; let y := PlaceOrder.Y D o ∘ Z.pin; let c := B.depth C; let μ := pivotTag T c
      let test o f := ETag T c μ (X D o ∘ Z.pin) (PlaceOrder.Y D o ∘ Z.pin) f ∨ VTag T c (X D o ∘ Z.pin) (PlaceOrder.Y D o ∘ Z.pin) f
      let S := tested T test o
      have b := cap P x y μ S (PlaceOrder.tested_sub test o) (fun _ hf => PlaceOrder.test_ok hf)
      change ε^3/32000000*(size T)^2 ≤ (S.card:ℝ) at bill
      have diff : η*(size T)^2≤L := by dsimp only [η] at *; linarith only [bill,b]
      have le := (le_div_iff₀ hp).mpr (show (size T)^2*η≤L by linarith only [diff])
      linarith only [m,le,sq_nonneg (128/ε),mul_nonneg he.le (sq_nonneg (size T))]
    · linarith only [not_le.mp dense,sq_nonneg (128/ε),div_nonneg hL hp.le]
  · have le : size T≤128/ε := (le_div_iff₀ he).mpr (by linarith only [not_le.mp big]); linarith only [m,pow_le_pow_left₀ (Nat.cast_nonneg _) le 2,div_nonneg hL hp.le,mul_nonneg he.le (sq_nonneg (size T))]

def Strict (C : Clock K) (B : Raw K T) := ∃ s, StrictRef C B s

theorem strict_only (H : Law Horizontal) (sec : Law FlatSec.{u}) : Law (Model (@Strict.{u})) := by
  intro ε he; obtain ⟨M,hM,cap⟩ := signed_law H sec (ε/4) (by positivity)
  refine ⟨4*M,by positivity,fun T ⟨K,inst,C,cz,B,s,P⟩ => ?_⟩
  obtain ⟨S,hs,b,U⟩ := sign_cut P; have lim := cut_bill (show 0≤ε/4 by positivity) cap hs ⟨K,inst,C,cz,B.cut hs,s,P.cut hs,U⟩
  have m : mass T≤4*S.card := by exact_mod_cast b
  linarith only [lim,m]
theorem strict_law (H : Supplies.{u}) : Law (Model (@Strict.{u})) := strict_only H.horizontal H.flatSec
end
end PlaceAnti
