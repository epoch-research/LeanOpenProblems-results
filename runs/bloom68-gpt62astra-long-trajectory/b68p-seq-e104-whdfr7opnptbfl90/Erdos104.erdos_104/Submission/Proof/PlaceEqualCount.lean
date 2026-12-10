import Submission.Proof.PlaceEqualSlopes
import Submission.Proof.PlaceEqualStars
import Submission.Proof.PlaceOrderTags

/-! # The two calibrated branches

Equal low depths are matched *unary* tags (hence a small-class bill plus a
bounded menu). Unequal depths are priced at a shared root by additive cells,
not by summing square estimates over a prescribed common depth menu.
-/
namespace PlaceEqual
noncomputable section
open SecantZoom PlaceOrder Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} [CharZero C.k] {B : Bars (K:=K) T} {s : K} {t a b : ℂ → ℤ}
set_option backward.isDefEq.respectTransparency false

def Fixed (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k), Nonempty (Exact C.digits T)

theorem fixed_law (chart : Chart) : Law Fixed.{u} := by
  intro ε he; obtain ⟨N,cap⟩ := exact_square.{u,u} chart.affine ε he
  refine ⟨(N:ℝ)^2,sq_nonneg _,fun T ⟨K,inst,C,cz,⟨E⟩⟩ => ?_⟩
  rcases le_total N T.pins.card with h|h
  · exact (cap _ h E le_rfl).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
    exact (m.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)).trans (le_add_of_nonneg_left (mul_nonneg he.le (sq_nonneg _)))

theorem cut_cost {P : Table → Prop} {ε L : ℝ} (he : 0≤ε) (cap : ∀ T, P T → mass T≤ε*(size T)^2+L)
    {S : Finset ℂ} (hs : S⊆T.sites) (ok : P (T.restrict S hs)) : (S.card:ℝ)≤ε*(size T)^2+L :=
  (cap _ ok).trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) he) L)

/-- One test at an actual root has a low label and a high label. Defaults
at other pins do not affect this restriction. The middle difference in every
occupied cell prescribes its *calibrated* order. -/
theorem tag_cells (F : Frame (G C) B s t a b) (U : Signed (G C) B s a) (down : Falling T t) (x y : ℂ → ℤ)
    {S : Finset ℂ} (hs : S⊆T.sites) (ok : ∀ h∈S, Tag T t x y h) : AdditiveCells Fixed.{u} (T.restrict S hs) := by
  let T' := T.restrict S hs; let z h := (x (T.w h 2),y (T.w h 0))
  refine ⟨x,y,fun p => -t p,fun h hh => ?_,fun u _ => ?_⟩
  · have := ok h hh; change y _=t _+x _ at this; change x (T.w h 2)=y (T.w h 0) + -t (T.w h 1); omega
  · let A := fiber T' z u; have sub : A⊆T'.sites := fiber_sub ..
    have mid (h) (hh : h∈A) : t (T.w h 1)=u.2-u.1 := by
      have eq := fiber_eq (T:=T') (z:=z) hh; have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq; dsimp only [z] at a b
      have c := ok h (sub hh); change y _=t _+x _ at c; omega
    exact ⟨K,inferInstance,C,inferInstance,⟨exact_at ((F.cut hs).cut sub) ((U.cut hs).cut sub) (u.2-u.1) mid
      (fun h hh => (mid h hh) ▸ (down h (hs (sub hh))).le)⟩⟩

def Calibrated (eq : Bool) (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T) (s : K) (t a b : ℂ → ℤ),
    Frame (G C) B s t a b ∧ Signed (G C) B s a ∧ ∀ h∈T.sites, if eq then t (T.w h 1)=t (T.w h 0) else t (T.w h 1)<t (T.w h 0)

theorem equal_law (chart : Chart) : Law (Calibrated.{u} true) := by
  intro ε he; let δ := ε/4; let η := δ*ε/2; have hd : 0<δ := by dsimp [δ]; positivity
  have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,cap⟩ := fixed_law.{u} chart η hp
  refine ⟨L/δ,by positivity,fun T ⟨K,inst,C,cz,B,s,t,a,b,F,U,eq⟩ => ?_⟩
  let z h := t (T.w h 1); have same h (hh:h∈T.sites) : z h=t (T.w h 0) := eq h hh
  have bound (r) : ((fiber T z r).card:ℝ)≤η*(size T)^2+L := by
    let S := fiber T z r; let hs : S⊆T.sites := fiber_sub ..
    apply cut_cost hp.le cap hs; refine ⟨K,inst,C,cz,⟨exact_at (F.cut hs) (U.cut hs) r (fun _ hh => fiber_eq (T:=T) (z:=z) hh) ?_⟩⟩
    intro h hh; change r≤t (T.w h 0); rw [← same h (hs hh)]; exact (fiber_eq hh).ge
  have bill := menu_bill T z t t (by decide : (0:Fin 3)≠1) same (fun _ _ => rfl) hd (by positivity : 0≤η*(size T)^2+L) bound
  apply bill.trans_eq; rw [add_div,show η*(size T)^2/δ=ε/2*(size T)^2 by dsimp only [η]; field_simp]; dsimp [δ]; ring

private theorem tested_sub {O : Type*} (f : O → ℂ → Prop) (o) : tested T f o ⊆ T.sites := filter_subset ..
private theorem tested_ok {O : Type*} {f : O → ℂ → Prop} {o h} (hh : h∈tested T f o) : f o h := (mem_filter.mp hh).2

theorem unequal_law (chart : Chart) : Law (Calibrated.{u} false) := by
  intro ε he; let η := ε^3/64000000; have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,cap⟩ := additive_cells chart (fixed_law.{u} chart) η hp
  refine ⟨(128/ε)^2+L/η,by positivity,fun T ⟨K,inst,C,cz,B,s,t,a,b,F,U,down⟩ => ?_⟩
  have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
  by_cases big : 128≤ε*size T
  · by_cases dense : ε*(size T)^2≤mass T
    · obtain ⟨V,D,_,p,_,q,_,o,_,bill⟩ := shared F U down he big dense
      let φ := algebraMap K (AlgebraicClosure K); let Z := B.map φ
      let x := highTag D (φ s) o ∘ Z.pin; let y := Y D o ∘ Z.pin; let S := tested T (fun o => Tag T t (highTag D (φ s) o ∘ Z.pin) (Y D o ∘ Z.pin)) o
      have hb := cut_cost hp.le cap (T:=T) (S:=S) (tested_sub ..) (tag_cells F U down x y _ (fun _ hh => tested_ok hh))
      change ε^3/32000000*(size T)^2 ≤ (S.card:ℝ) at bill
      have diff : η*(size T)^2≤L := by dsimp only [η] at *; linarith only [bill,hb]
      have le := (le_div_iff₀ hp).mpr (show (size T)^2*η≤L by linarith only [diff])
      linarith only [m,le,sq_nonneg (128/ε),mul_nonneg he.le (sq_nonneg (size T))]
    · linarith only [not_le.mp dense,sq_nonneg (128/ε),div_nonneg hL hp.le]
  · have le : size T≤128/ε := (le_div_iff₀ he).mpr (by linarith only [not_le.mp big])
    linarith only [m,pow_le_pow_left₀ (Nat.cast_nonneg _) le 2,div_nonneg hL hp.le,mul_nonneg he.le (sq_nonneg (size T))]
end
end PlaceEqual
