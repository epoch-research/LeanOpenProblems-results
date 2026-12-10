import Submission.Proof.PlaceOrderStrict
import Submission.Proof.PlaceOrderTied
import Mathlib.Data.Fin.Tuple.Sort
/-! # One-place strict and transverse-tie exclusion
The only external counting contract is `DedicatedInput` for **site-injective**
charts in the ordinary unit-triple frame. The orders and chart coordinates
come from an independent, arbitrary normalized discrete place. -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset Audit104.Height.Valuation
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Bars (K:=K) T}
set_option backward.isDefEq.respectTransparency false

/-- Optional narrower static contract: a physical pin has just one role
on the chart. The rational graphs used here have degree at most one. -/
def DedicatedInput := ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, ∀ T : Table, T.pins.card≤n → Dedicated T → Charted T → mass T ≤ ε*(n:ℝ)^2

theorem DedicatedInput.chart (H : DedicatedInput) : Chart := by
  intro ε he; obtain ⟨N,cap⟩ := H (ε/27) (by positivity)
  refine ⟨(N:ℝ)^2,sq_nonneg _,fun T ⟨A,B,V,z,r,inj⟩ => ?_⟩
  rcases le_total N T.pins.card with hn|hn
  · obtain ⟨S,hs,m,d⟩ := dedicate T; have b := cap T.pins.card hn _ (card_le_card (T.used_subset hs)) d ⟨A,B,V,z,fun h hh => r h (hs hh),inj.mono hs⟩
    have m' : mass T≤27*mass (T.restrict S hs) := by exact_mod_cast m
    dsimp only [size]; linarith only [b,m',sq_nonneg (N:ℝ)]
  · have m : mass T ≤ (size T)^2 := by exact_mod_cast T.sites_le
    linarith only [m,pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn : size T≤N) 2,mul_nonneg he.le (sq_nonneg (size T))]

def permute (T : Table) (σ : ℂ → Equiv.Perm (Fin 3)) : Table where
  pins := T.pins
  sites := T.sites
  w h := T.w h ∘ σ h
  pin_mem h hh i := T.pin_mem h hh (σ h i)
  distinct h hh := (T.distinct _ hh).comp (σ h).injective
  incident h hh i := T.incident h hh (σ h i)
def Bars.permute (B : Bars (K:=K) T) (σ : ℂ → Equiv.Perm (Fin 3)) : Bars (K:=K) (PlaceOrder.permute T σ) :=
  ⟨B.pin,B.site,B.px,B.py,B.sx,B.sy,fun h hh i => B.bar _ hh (σ h i)⟩
def Bars.swap (B : Bars (K:=K) T) : Bars (K:=K) T :=
  ⟨Prod.swap ∘ B.pin,Prod.swap ∘ B.site,B.py,B.px,B.sy,B.sx,fun h hh i => (B.bar h hh i).swap⟩

theorem Bars.order_swap (B : Bars (K:=K) T) (C : Clock K) {h} (hh : h∈T.sites) (i) : B.swap.order C h i= -B.order C h i := by
  change ord C.v ((B.site h).2-(B.pin (T.w h i)).2) = _; rw [(B.bar h hh i).inverse,ord_inv]; rfl

def LowAt (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := ∃ σ : Equiv.Perm (Fin 3),
  B.order C h (σ 0)=B.order C h (σ 1) ∧ B.order C h (σ 1)<B.order C h (σ 2) ∧
  Transverse C ((B.site h).1-(B.pin (T.w h (σ 0))).1) ((B.site h).1-(B.pin (T.w h (σ 1))).1)

/-- Ties at the maximum can equivalently be tested in the direct spokes.
Inverting a unit residue preserves, and reflects, the exceptional set {±1}. -/
theorem low_of_high {h} (hh : h∈T.sites) (σ : Equiv.Perm (Fin 3))
    (eq : B.order C h (σ 0)=B.order C h (σ 1)) (gt : B.order C h (σ 2)<B.order C h (σ 1))
    (tr : Transverse C ((B.site h).1-(B.pin (T.w h (σ 0))).1) ((B.site h).1-(B.pin (T.w h (σ 1))).1)) : LowAt B.swap C h := by
  refine ⟨σ,by simp only [B.order_swap C hh,eq],by simpa only [B.order_swap C hh,neg_lt_neg_iff] using gt,?_⟩
  let x i := (B.site h).1-(B.pin (T.w h (σ i))).1
  have nz i : x i≠0 := (B.bar _ hh (σ i)).xn
  have u : C.ord (x 0/x 1)=0 := by change ord _ _=0; rw [ord_div _ (nz 0) (nz 1)]; exact sub_eq_zero.mpr eq
  have v : C.ord (x 0/x 1)⁻¹=0 := by change ord _ _=0; rw [ord_inv,show ord _ _=0 from u,neg_zero]
  change Transverse C ((B.site h).2-(B.pin (T.w h (σ 0))).2) ((B.site h).2-(B.pin (T.w h (σ 1))).2)
  rw [(B.bar _ hh (σ 0)).inverse,(B.bar _ hh (σ 1)).inverse]; change Transverse C (x 0)⁻¹ (x 1)⁻¹
  have flip {s} (e : Res C ((x 0)⁻¹/(x 1)⁻¹) s) : Res C (x 0/x 1) s⁻¹ := by
    have ee : (x 0)⁻¹/(x 1)⁻¹=(x 0/x 1)⁻¹ := by simp [div_eq_mul_inv,mul_comm]
    rw [ee] at e; simpa only [inv_inv] using e.inv (inv_ne_zero (div_ne_zero (nz _) (nz _))) v
  exact ⟨fun e => tr.1 (by simpa using flip e),fun e => tr.2 (by simpa using flip e)⟩

/-- Sites that have a strict triple or a transverse `2+1` triple in either
direction. The choice and the ordering may depend on the site and place. -/
def Excluded (B : Bars (K:=K) T) (C : Clock K) (h : ℂ) := Function.Injective (B.order C h) ∨ LowAt B C h ∨ LowAt B.swap C h

def Mixed (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T), ∀ h∈T.sites, Excluded B C h

theorem sort_strict (B : Bars (K:=K) T) (C : Clock K) (inj : ∀ h∈T.sites, Function.Injective (B.order C h)) :
    Strict (B.permute (fun h => Tuple.sort (B.order C h))) C := by
  intro h hh; let s := Tuple.sort (B.order C h)
  have hi : Function.Injective (B.order C h ∘ s) := (inj h hh).comp s.injective
  have hm := (Tuple.monotone_sort (B.order C h)).strictMono_of_injective hi
  exact ⟨hm (by decide : (0:Fin 3)<1),hm (by decide : (1:Fin 3)<2)⟩

theorem one_place_law (chart : Chart) : Law Mixed.{u} := by
  intro ε he; obtain ⟨A,hA,strict⟩ := strict_law.{u} chart (ε/3) (by positivity); obtain ⟨D,hD,tie⟩ := tied_law.{u} chart (ε/3) (by positivity)
  refine ⟨A+2*D,by positivity,fun T ⟨K,inst,C,cz,B,all⟩ => ?_⟩
  let R := T.sites.filter (fun h => Function.Injective (B.order C h)); let S (Z : Bars (K:=K) T) := T.sites.filter (LowAt Z C)
  have pin {J} (hs : J⊆T.sites) : (ε/3)*(size (T.restrict J hs))^2 ≤ ε/3*(size T)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) (by positivity)
  have r : (R.card:ℝ)≤ε/3*(size T)^2+A := by
    have hs : R ⊆ T.sites := filter_subset ..; let Z := B.cut R hs
    have st := sort_strict Z C (fun h hh => (mem_filter.mp hh).2); have bill := strict _ ⟨K,inst,C,cz,_,st⟩
    exact bill.trans (add_le_add_left (pin hs) A)
  have s (Z : Bars (K:=K) T) : ((S Z).card:ℝ)≤ε/3*(size T)^2+D := by
    let J := S Z; have hs : J ⊆ T.sites := filter_subset ..
    let σ h : Equiv.Perm (Fin 3) := if e : LowAt Z C h then e.choose else 1
    let B' := (Z.cut J hs).permute σ; have ok : Tied B' C := by
      intro h hh; have e := (mem_filter.mp hh).2
      dsimp only [B',Bars.permute,Bars.cut,Bars.order,permute,MesoPack.Table.restrict,Function.comp_apply,σ]; rw [dif_pos e]; exact e.choose_spec
    exact (tie _ ⟨K,inst,C,cz,B',ok⟩).trans (add_le_add_left (pin hs) D)
  have sub : T.sites⊆R ∪ S B ∪ S B.swap := by
    intro h hh; simpa only [Excluded,R,S,mem_union,mem_filter,and_iff_right hh,or_assoc] using all h hh
  have b : mass T ≤ R.card+(S B).card+(S B.swap).card := by exact_mod_cast (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  linarith only [b,r,s B,s B.swap]

/-- Uniform hereditary square theorem: `n` need only pay for the physical
pins used by these old nominations, not for the original parent table. -/
theorem hereditary_square (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Bars (K:=K) T) (S : Finset ℂ) (hs : S⊆T.sites),
    (T.restrict S hs).pins.card≤n → (∀ h∈S, Excluded B C h) → (S.card:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := (one_place_law.{u} input.chart).threshold he; refine ⟨N,fun n hn {K} _ C _ T B S hs hp ok => h _ hn (T.restrict S hs) hp ⟨K,inferInstance,C,inferInstance,B.cut S hs,ok⟩⟩

/-- Also uniform in unbalanced lists, with the original (not sorted) roles. -/
theorem hereditary_relative (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ t : ℝ, 0<t ∧ ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Bars (K:=K) T) (S : Finset ℂ), S⊆T.sites → t ≤ (lists T S).W → (∀ h∈S, Excluded B C h) → (S.card:ℝ) ≤ ε*(lists T S).W := by
  obtain ⟨L,hL,cap⟩ := (one_place_law.{u} input.chart).relative (ε/2) (half_pos he)
  refine ⟨2*L/ε+1,by positivity,fun {K} _ C _ T B S hs big ok => ?_⟩
  have lim : 2*L/ε ≤ (lists T S).W := by linarith
  linarith only [(div_le_iff₀ he).mp lim,cap T S hs ⟨K,inferInstance,C,inferInstance,B.cut S hs,ok⟩]
/-- Direct count on the old sites, without a sector certificate in the input. -/
theorem excluded_square (input : DedicatedInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Bars (K:=K) T), T.pins.card≤n → ((T.sites.filter (Excluded B C)).card:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := hereditary_square.{u} input ε he
  exact ⟨N,fun n hn {K} _ C _ T B p => h _ hn C T B _ (filter_subset ..) ((card_le_card (T.used_subset (filter_subset ..))).trans p) (fun _ hh => (mem_filter.mp hh).2)⟩

open Filter Asymptotics in
/-- One little-oh for changing fields, places, tables and restrictions. -/
theorem hereditary_isLittleO {J : Type*} {l : Filter J} (input : DedicatedInput) (T : J → Table) (S : J → Finset ℂ) (hs : ∀ j, S j ⊆ (T j).sites)
    (n : J → ℕ) (grow : Tendsto n l atTop) (budget : ∀ᶠ j in l, ((T j).restrict (S j) (hs j)).pins.card ≤ n j)
    (models : ∀ᶠ j in l, Mixed.{u} ((T j).restrict (S j) (hs j))) : (fun j => ((S j).card:ℝ)) =o[l] (fun j => (n j:ℝ)^2) := by
  apply isLittleO_iff.mpr; intro e he; obtain ⟨N,b⟩ := (one_place_law.{u} input.chart).threshold he
  filter_upwards [grow.eventually_ge_atTop N,budget,models] with j big hp m
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (n j:ℝ)),abs_of_nonneg (Nat.cast_nonneg (S j).card (α:=ℝ))] using (show ((S j).card:ℝ) ≤ e*(n j:ℝ)^2 from b _ big _ hp m)
end
end PlaceOrder
