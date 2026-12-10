import Submission.Proof.PlaceEqualAnchor
import Submission.Proof.PlaceEqualCount
import Submission.Proof.PlaceOrder
import Submission.Proof.FF.Place

/-! # Equal-leading mixed ties at one place

Hereditary bound at the used physical pin budget, uniform in the field,
normalized place, nominations, and restriction. There is no calibration,
order menu, sector, probe, or site-fiber hypothesis in the endpoint.
-/
namespace PlaceEqual
noncomputable section
open SecantZoom PlaceOrder Finset Audit104.Height.Valuation
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Bars (K:=K) T} {s : K} {t a b : ℂ → ℤ}
set_option backward.isDefEq.respectTransparency false

/-- Reassign the two low roles *after* calibration. This does not change
the physical sites, pins, common reference, or any of the unit incidences. -/
theorem sort_frame (F : Frame (G C) B s t a b) : ∃ σ : ℂ → Equiv.Perm (Fin 3),
    Frame (G C) (B.permute σ) s t a b ∧ ∀ h, t ((permute T σ).w h 1)≤t ((permute T σ).w h 0) := by
  let flip := Equiv.swap (0:Fin 3) 1; let σ h := if t (T.w h 0)<t (T.w h 1) then flip else Equiv.refl _
  have h2 h : σ h 2=2 := by dsimp only [σ]; split <;> simp [flip,Equiv.swap_apply_def]
  refine ⟨σ,⟨F.base,?_,?_,F.gap,?_,?_⟩,?_⟩
  · intro h hh; simpa only [Bars.permute,permute,Function.comp_apply,h2] using F.singleton h hh
  · intro h hh; simpa only [Bars.permute,permute,Function.comp_apply,h2] using F.high h hh
  · intro h hh i ne; exact F.low h hh (σ h i) (fun e => ne ((σ h).injective (e.trans (h2 h).symm)))
  · intro h hh; dsimp only [Bars.permute,permute,Function.comp_apply,σ]; split
    · rename_i lt; simp only [flip,Equiv.swap_apply_left,Equiv.swap_apply_right]; intro eq; exact False.elim (lt.ne eq.symm)
    · exact F.unlike h hh
  · intro h; dsimp only [permute,Function.comp_apply,σ]; split <;> simp_all [flip,le_of_lt]

def Framed (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T) (s : K) (t a b : ℂ → ℤ), Frame (G C) B s t a b

theorem framed_law (chart : Chart) : Law Framed.{u} := by
  intro ε he; have ep : 0<ε/8 := by positivity
  obtain ⟨A,hA,equal⟩ := equal_law.{u} chart (ε/8) ep; obtain ⟨L,hL,unequal⟩ := unequal_law.{u} chart (ε/8) ep
  refine ⟨4*(A+L),by positivity,fun T ⟨K,inst,C,cz,B,s,t,a,b,F⟩ => ?_⟩
  obtain ⟨S,hs,keep,U⟩ := select_signed F; obtain ⟨σ,F',ord⟩ := sort_frame (F.cut hs)
  let T' := permute (T.restrict S hs) σ; let B' := (B.cut S hs).permute σ; have U' : Signed (G C) B' s a := U
  let e h := t (T'.w h 1)=t (T'.w h 0); let P := T'.sites.filter e; let Q := T'.sites.filter fun h => ¬e h
  have ps : P⊆T'.sites := filter_subset ..; have qs : Q⊆T'.sites := filter_subset ..
  have p := cut_cost ep.le equal ps ⟨K,inst,C,cz,B'.cut P ps,s,t,a,b,F'.cut ps,U'.cut ps,fun _ hh => (mem_filter.mp hh).2⟩
  have q := cut_cost ep.le unequal qs ⟨K,inst,C,cz,B'.cut Q qs,s,t,a,b,F'.cut qs,U'.cut qs,fun h hh => lt_of_le_of_ne (ord h) (mem_filter.mp hh).2⟩
  have both : (P.card:ℝ)+Q.card=mass T' := by exact_mod_cast card_filter_add_card_filter_not (s:=T'.sites) e
  have loss : mass T≤4*mass T' := by exact_mod_cast keep
  have bound : size T'≤size T := Nat.cast_le.mpr (card_le_card (T.used_subset hs))
  linarith only [p,q,both,loss,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) bound 2) he.le]

def Slotted (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T), ∀ h∈T.sites, EqualLow B C h

theorem slotted_law (chart : Chart) : Law Slotted.{u} := by
  intro ε he; let δ := ε/8; let η := δ*ε/4; have hd : 0<δ := by dsimp [δ]; positivity
  have ep : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,cap⟩ := framed_law.{u} chart η ep
  refine ⟨L/δ+(8/ε)^2,by positivity,fun T ⟨K,inst,C,cz,B,H⟩ => ?_⟩
  rcases T.sites.eq_empty_or_nonempty with empty|ne
  · change (T.sites.card:ℝ)≤_; rw [empty,card_empty,Nat.cast_zero]; positivity
  obtain ⟨p,_,refBill⟩ := common_reference B C ne hd
  have localBill := cut_cost ep.le cap (T:=T) (S:=visits B C p) (filter_subset ..) ⟨K,inst,C,cz,_,_,_,_,_,visit_frame H p⟩
  have bill := refBill.trans (add_le_add_right (div_le_div_of_nonneg_right localBill hd.le) _)
  rw [add_div,show η*(size T)^2/δ=ε/4*(size T)^2 by dsimp only [η]; field_simp] at bill
  by_cases big : 8≤ε*size T
  · have pay : 4*size T≤ε/2*(size T)^2 := by nlinarith only [mul_le_mul_of_nonneg_right big (show 0≤size T from Nat.cast_nonneg _)]
    dsimp only [δ] at bill ⊢; linarith only [bill,pay,sq_nonneg (8/ε)]
  · have le : size T≤8/ε := (le_div_iff₀ he).mpr (by linarith only [not_le.mp big]); have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
    linarith only [m,pow_le_pow_left₀ (Nat.cast_nonneg _) le 2,div_nonneg hL hd.le,mul_nonneg he.le (sq_nonneg (size T))]

/-- Any two nominated slots may be the equal-leading pair. -/
def Low (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := ∃ σ : Equiv.Perm (Fin 3),
  B.order C h (σ 0)=B.order C h (σ 1) ∧ B.order C h (σ 1)<B.order C h (σ 2) ∧ Res C (spoke B h (σ 0)/spoke B h (σ 1)) 1

/-- Reversing the split axes preserves equality of the two leading terms
at a tied maximum. No conjugacy at the valuation is used. -/
theorem low_of_high {h} (hh : h∈T.sites) (σ : Equiv.Perm (Fin 3))
    (eq : B.order C h (σ 0)=B.order C h (σ 1)) (gt : B.order C h (σ 2)<B.order C h (σ 1))
    (e : Res C (spoke B h (σ 0)/spoke B h (σ 1)) 1) : Low B.swap C h := by
  refine ⟨σ,by simp only [B.order_swap C hh,eq],by simpa only [B.order_swap C hh,neg_lt_neg_iff] using gt,?_⟩
  have x := (B.bar h hh (σ 0)).xn; have y := (B.bar h hh (σ 1)).xn
  have v : C.ord (spoke B h (σ 0)/spoke B h (σ 1))=0 := by change ord _ _=0; rw [ord_div _ x y]; exact sub_eq_zero.mpr eq
  change Res C (((B.site h).2-(B.pin (T.w h (σ 0))).2)/((B.site h).2-(B.pin (T.w h (σ 1))).2)) 1
  rw [(B.bar h hh (σ 0)).inverse,(B.bar h hh (σ 1)).inverse]; simpa only [inv_one,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm,spoke] using e.inv (div_ne_zero x y) v

def Placed (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := Low B C h ∨ Low B.swap C h

def OnePlace (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T), ∀ h∈T.sites, Placed B C h

theorem one_place_law (chart : Chart) : Law OnePlace.{u} := by
  intro ε he; obtain ⟨L,hL,cap⟩ := slotted_law.{u} chart (ε/2) (half_pos he)
  refine ⟨2*L,by positivity,fun T ⟨K,inst,C,cz,B,H⟩ => ?_⟩
  let S (Z : Bars (K:=K) T) := T.sites.filter (Low Z C)
  have cost (Z : Bars (K:=K) T) : ((S Z).card:ℝ)≤ε/2*(size T)^2+L := by
    let R := S Z; have hs : R⊆T.sites := filter_subset ..; let σ h : Equiv.Perm (Fin 3) := if e : Low Z C h then e.choose else 1
    let B' := (Z.cut R hs).permute σ
    have ok (h) (hh : h∈R) : EqualLow B' C h := by
      have e := (mem_filter.mp hh).2; dsimp only [EqualLow,B',Bars.permute,Bars.cut,Bars.order,permute,spoke,MesoPack.Table.restrict,Function.comp_apply,σ]; rw [dif_pos e]; exact e.choose_spec
    have b := cap _ ⟨K,inst,C,cz,B',ok⟩
    exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) (half_pos he).le) _)
  have sub : T.sites⊆S B ∪ S B.swap := fun h hh => mem_union.mpr ((H h hh).imp (fun e => mem_filter.mpr ⟨hh,e⟩) (fun e => mem_filter.mpr ⟨hh,e⟩))
  have bill : mass T≤(S B).card+(S B.swap).card := by exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  linarith only [bill,cost B,cost B.swap]

/-- Hereditary one-place square bound. The threshold comes before the field
and its clock. Only pins actually used on the selected old sites are paid for. -/
theorem hereditary_square (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Bars (K:=K) T) (S : Finset ℂ) (hs : S⊆T.sites),
    (T.restrict S hs).pins.card≤n → (∀ h∈S, Placed B C h) → (S.card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := (one_place_law.{u} input.chart).threshold he; exact ⟨N,fun n hn {K} _ C _ T B S hs hp ok => h _ hn _ hp ⟨K,inferInstance,C,inferInstance,B.cut S hs,ok⟩⟩

theorem equal_square (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Bars (K:=K) T), T.pins.card≤n → ((T.sites.filter (Placed B C)).card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := hereditary_square.{u} input ε he
  exact ⟨N,fun n hn {K} _ C _ T B hp => h n hn C T B _ (filter_subset ..) ((card_le_card (T.used_subset (filter_subset ..))).trans hp) (fun _ hh => (mem_filter.mp hh).2)⟩

theorem hereditary_relative (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ v : ℝ, 0<v ∧ ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Bars (K:=K) T) (S : Finset ℂ) (_hs : S⊆T.sites), v≤(lists T S).W → (∀ h∈S, Placed B C h) → (S.card:ℝ)≤ε*(lists T S).W := by
  obtain ⟨L,hL,cap⟩ := (one_place_law.{u} input.chart).relative (ε/2) (half_pos he)
  refine ⟨2*L/ε+1,by positivity,fun {K} _ C _ T B S hs big ok => ?_⟩
  have lim : 2*L/ε≤(lists T S).W := by linarith
  linarith only [(div_le_iff₀ he).mp lim,cap T S hs ⟨K,inferInstance,C,inferInstance,B.cut S hs,ok⟩]

open Filter Asymptotics in
/-- The filter version includes varying fields and places; the place is common
within each table. No lower bound on its actual pin budget is necessary. -/
theorem hereditary_isLittleO {I : Type*} {l : Filter I} (input : DedicatedInput) (T : I → Table) (S : I → Finset ℂ) (hs : ∀ i, S i⊆(T i).sites)
    (n : I → ℕ) (grow : Tendsto n l atTop) (budget : ∀ᶠ i in l, ((T i).restrict (S i) (hs i)).pins.card≤n i)
    (models : ∀ᶠ i in l, OnePlace.{u} ((T i).restrict (S i) (hs i))) : (fun i => ((S i).card:ℝ)) =o[l] (fun i => (n i:ℝ)^2) := by
  apply isLittleO_iff.mpr; intro ε he; obtain ⟨N,cap⟩ := (one_place_law.{u} input.chart).threshold he
  filter_upwards [grow.eventually_ge_atTop N,budget,models] with i big hp ok
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (n i:ℝ)),abs_of_nonneg (Nat.cast_nonneg (S i).card (α:=ℝ))] using
    (show ((S i).card:ℝ)≤ε*(n i:ℝ)^2 from cap _ big _ hp ok)

section FieldPlace
open Audit104.Height IsLocalRing
universe v
variable {k : Type v} [Field k] [Algebra k K]

/-- Only used internally. All readings in `PlaceLow` itself are independent
of the choice of a uniformizer. -/
def placeClock (P : Place k K) : Clock K := ⟨P.valuation,(P.ord_surjective 1).choose,(P.ord_surjective 1).choose_spec⟩

theorem place_charZero [CharZero k] (P : Place k K) : CharZero (placeClock P).k := by
  let φ : k →+* (placeClock P).O := (algebraMap k K).codRestrict (placeClock P).O.toSubring P.algebraMap_mem_integers
  exact charZero_of_injective_ringHom (((residue (placeClock P).O).comp φ).injective)

def PlaceLow (P : Place k K) (B : Bars (K:=K) T) (h : ℂ) := ∃ σ : Equiv.Perm (Fin 3),
  let u := spoke B h (σ 0); let v := spoke B h (σ 1)
  P.ord u=P.ord v ∧ P.ord v<P.ord (spoke B h (σ 2)) ∧ P.valuation (u/v-1)<1

theorem placeLow_iff (P : Place k K) (B : Bars (K:=K) T) (h : ℂ) : PlaceLow P B h ↔ Low B (placeClock P) h := by
  let C := placeClock P; have eq (z : K) : P.valuation (z-1)<1 ↔ Res C z 1 := by
    rw [show P.valuation (z-1)<1 ↔ (G C).Deep 0 (z-1) by simp [Gauge.Deep,C,clockGauge,placeClock],deep_res]
    have one : Res C 1 1 := ⟨one_mem _,map_one _⟩
    exact ⟨fun a => by simpa using res_add a one,fun a => by simpa using res_sub a one⟩
  exact exists_congr fun σ => and_congr_right fun _ => and_congr_right fun _ => eq _

/-- The application-facing `FF.Place` entry. Only ordinary pins on the cut
are charged. Constants can be *any* characteristic-zero field; the whole
residue field need not embed into ℂ. -/
theorem place_square (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ {k : Type v} [Field k] [CharZero k] {K : Type u} [Field K] [Algebra k K] (P : Place k K)
      (T : Table) (B : Bars (K:=K) T) (S : Finset ℂ) (hs : S⊆T.sites), (T.restrict S hs).pins.card≤n →
      (∀ h∈S, PlaceLow P B h ∨ PlaceLow P B.swap h) → (S.card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,b⟩ := hereditary_square.{u} input ε he
  refine ⟨N,fun n hn {k} _ _ {K} _ _ P T B S hs hp all => ?_⟩
  let := place_charZero P
  exact b _ hn _ T B S hs hp (fun h hh => (all h hh).imp (placeLow_iff ..).mp (placeLow_iff ..).mp)
end FieldPlace
end
end PlaceEqual
