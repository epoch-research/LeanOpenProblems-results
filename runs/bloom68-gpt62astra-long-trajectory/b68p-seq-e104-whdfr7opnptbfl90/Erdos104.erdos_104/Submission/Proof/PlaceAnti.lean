import Submission.Proof.PlaceAntiPacket
import Submission.Proof.PlaceAntiPair
import Submission.Proof.PlaceAntiBudget
import Submission.Proof.FF.Place

/-! # Antipodal mixed marks at one exact place
The physical template and the exact split coordinates are independent. All
thresholds precede the field, its place, the nomination, and the restriction.
The separated supply API asks for just the two site-injective numerical
chart shapes and a one-place secant estimate. `PairInput` is a convenient
single-argument corollary using the checked affine secant theorem. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset Audit104.Height.Valuation
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Raw K T}
set_option backward.isDefEq.respectTransparency false

def Raw.swap (B : Raw K T) : Raw K T := ⟨Prod.swap ∘ B.site,Prod.swap ∘ B.pin,Prod.swap_injective.comp_injOn B.inj,fun h hh i => (B.bar h hh i).swap⟩
theorem swap_sp {h} (hh:h∈T.sites) (i) : B.swap.sp h i=(B.sp h i)⁻¹ := (B.bar h hh i).inverse

def Low (C : Clock K) (B : Raw K T) (h : ℂ) := ∃ σ : Equiv.Perm (Fin 3),
    C.ord (B.sp h (σ 0))=C.ord (B.sp h (σ 1)) ∧ C.ord (B.sp h (σ 1))<C.ord (B.sp h (σ 2)) ∧ Res C (B.sp h (σ 0)/B.sp h (σ 1)) (-1)

theorem opposite_iff {x : K} : Res C x (-1) ↔ C.v (x+1)<1 := by
  have one : Res C 1 1 := ⟨one_mem _,map_one _⟩
  rw [show C.v (x+1)<1 ↔ (G C).Deep 0 (x+1) by simp [Gauge.Deep,G,clockGauge],deep_res]
  exact ⟨fun e => by simpa using res_add e one,fun e => by simpa using res_sub e one⟩

theorem slotted_of_ratio {f} (hf:f∈T.sites) (eq : C.ord (B.sp f 0)=C.ord (B.sp f 1)) (gap : C.ord (B.sp f 1)<C.ord (B.sp f 2)) (opp : Res C (B.sp f 0/B.sp f 1) (-1)) : AntiAt (G C) B (C.ord (B.sp f 1)) f := by
  have val i := clock_at C _ (B.bar f hf i).xn
  have q : (G C).Deep 0 (B.sp f 0/B.sp f 1+1) := by simpa [Gauge.Deep,G,clockGauge] using opposite_iff.mp opp
  have v := deep_mul q (val 1)
  rw [show (B.sp f 0/B.sp f 1+1)*B.sp f 1=B.defect f by rw [add_mul,div_mul_cancel₀ _ (B.bar f hf 1).xn,one_mul]; unfold Raw.sp Raw.defect; ring,zero_add] at v
  exact ⟨eq ▸ val 0,val 1,⟨_,gap,val 2⟩,v⟩

theorem low_of_high {h} (hh:h∈T.sites) (σ : Equiv.Perm (Fin 3)) (eq : C.ord (B.sp h (σ 0))=C.ord (B.sp h (σ 1)))
    (gt : C.ord (B.sp h (σ 2))<C.ord (B.sp h (σ 1))) (e : Res C (B.sp h (σ 0)/B.sp h (σ 1)) (-1)) : Low C B.swap h := by
  have o i : C.ord (B.swap.sp h i)= -C.ord (B.sp h i) := by rw [swap_sp hh]; exact ord_inv ..
  refine ⟨σ,by rw [o,o,eq],by simpa only [o,neg_lt_neg_iff] using gt,?_⟩
  have a := (B.bar h hh (σ 0)).xn; have b := (B.bar h hh (σ 1)).xn
  have v : C.ord (B.sp h (σ 0)/B.sp h (σ 1))=0 := by change ord _ _=0; rw [ord_div _ a b]; exact sub_eq_zero.mpr eq
  rw [swap_sp hh,swap_sp hh]; simpa only [inv_neg,inv_one,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm] using e.inv (div_ne_zero a b) v

def Placed (C : Clock K) (B : Raw K T) (h : ℂ) := Low C B h ∨ Low C B.swap h
abbrev OnePlace := Model.{u} (fun {K} _ {T} C B => ∀ h∈T.sites, Placed (K:=K) C B h)

theorem one_place_supplied (input : Supplies.{u}) : Law OnePlace.{u} := by
  intro ε he; obtain ⟨L,hL,cap⟩ := slotted_law.{u} input (ε/2) (half_pos he)
  refine ⟨2*L,by positivity,fun T ⟨K,inst,C,cz,B,H⟩ => ?_⟩
  let S (Z : Raw K T) := T.sites.filter (Low C Z)
  have cost (Z : Raw K T) : ((S Z).card:ℝ)≤ε/2*(size T)^2+L := by
    let R := S Z; have hs : R⊆T.sites := filter_subset ..; let σ h : Equiv.Perm (Fin 3) := if e : Low C Z h then e.choose else 1
    let B' := (Z.cut hs).perm σ; let T' := permute (T.restrict R hs) σ
    have ok : Slotted C B' := by
      intro h hh; have e := (mem_filter.mp (show h∈R from hh)).2; apply slotted_of_ratio hh
      all_goals dsimp only [B',Raw.sp,Raw.perm,Raw.z,Raw.pole,Raw.s,Raw.cut,permute,MesoPack.Table.restrict,Function.comp_apply,σ]; rw [dif_pos e]
      · exact e.choose_spec.1
      · exact e.choose_spec.2.1
      · exact e.choose_spec.2.2
    have b := cap T' ⟨K,inst,C,cz,B',ok⟩
    exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) (half_pos he).le) _)
  have sub : T.sites⊆S B ∪ S B.swap := fun h hh => mem_union.mpr ((H h hh).imp (fun e => mem_filter.mpr ⟨hh,e⟩) (fun e => mem_filter.mpr ⟨hh,e⟩))
  have bill : mass T≤(S B).card+(S B.swap).card := by exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  linarith only [bill,cost B,cost B.swap]

theorem one_place_law (input : PairInput) : Law OnePlace.{u} := one_place_supplied input.supplies

/-- Hereditary one-place square bound. The threshold comes before the field
and its clock. Only pins actually used on the selected old sites are paid for. -/
theorem hereditary_square_supplied (input : Supplies.{u}) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Raw K T) (S : Finset ℂ) (hs : S⊆T.sites),
    (T.restrict S hs).pins.card≤n → (∀ h∈S, Placed C B h) → (S.card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := (one_place_supplied.{u} input).threshold he; exact ⟨N,fun n hn {K} _ C _ T B S hs hp ok => h _ hn _ hp ⟨K,inferInstance,C,inferInstance,B.cut hs,ok⟩⟩

theorem hereditary_square (input : PairInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Raw K T) (S : Finset ℂ) (hs : S⊆T.sites),
    (T.restrict S hs).pins.card≤n → (∀ h∈S, Placed C B h) → (S.card:ℝ)≤ε*(n:ℝ)^2 := hereditary_square_supplied input.supplies ε he

theorem antipodal_square_supplied (input : Supplies.{u}) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Raw K T), T.pins.card≤n → ((T.sites.filter (Placed C B)).card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := hereditary_square_supplied.{u} input ε he
  exact ⟨N,fun n hn {K} _ C _ T B hp => h n hn C T B _ (filter_subset ..) ((card_le_card (T.used_subset (filter_subset ..))).trans hp) (fun _ hh => (mem_filter.mp hh).2)⟩

theorem antipodal_square (input : PairInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Raw K T), T.pins.card≤n → ((T.sites.filter (Placed C B)).card:ℝ)≤ε*(n:ℝ)^2 := antipodal_square_supplied input.supplies ε he

theorem hereditary_relative_supplied (input : Supplies.{u}) (ε : ℝ) (he : 0<ε) : ∃ v : ℝ, 0<v ∧ ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Raw K T) (S : Finset ℂ) (_hs : S⊆T.sites), v≤(lists T S).W → (∀ h∈S, Placed C B h) → (S.card:ℝ)≤ε*(lists T S).W := by
  obtain ⟨L,hL,cap⟩ := (one_place_supplied.{u} input).relative (ε/2) (half_pos he)
  refine ⟨2*L/ε+1,by positivity,fun {K} _ C _ T B S hs big ok => ?_⟩
  have lim : 2*L/ε≤(lists T S).W := by linarith
  linarith only [(div_le_iff₀ he).mp lim,cap T S hs ⟨K,inferInstance,C,inferInstance,B.cut hs,ok⟩]

theorem hereditary_relative (input : PairInput) (ε : ℝ) (he : 0<ε) : ∃ v : ℝ, 0<v ∧ ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k]
    (T : Table) (B : Raw K T) (S : Finset ℂ) (_hs : S⊆T.sites), v≤(lists T S).W → (∀ h∈S, Placed C B h) → (S.card:ℝ)≤ε*(lists T S).W := hereditary_relative_supplied input.supplies ε he

open Filter Asymptotics in
/-- The filter version includes varying fields and places; the place is common
within each table. No lower bound on its actual pin budget is necessary. -/
theorem hereditary_isLittleO_supplied {I : Type*} {l : Filter I} (input : Supplies.{u}) (T : I → Table) (S : I → Finset ℂ) (hs : ∀ i, S i⊆(T i).sites)
    (n : I → ℕ) (grow : Tendsto n l atTop) (budget : ∀ᶠ i in l, ((T i).restrict (S i) (hs i)).pins.card≤n i)
    (models : ∀ᶠ i in l, OnePlace.{u} ((T i).restrict (S i) (hs i))) : (fun i => ((S i).card:ℝ)) =o[l] (fun i => (n i:ℝ)^2) := by
  apply isLittleO_iff.mpr; intro ε he; obtain ⟨N,cap⟩ := (one_place_supplied.{u} input).threshold he
  filter_upwards [grow.eventually_ge_atTop N,budget,models] with i big hp ok
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (n i:ℝ)),abs_of_nonneg (Nat.cast_nonneg (S i).card (α:=ℝ))] using
    (show ((S i).card:ℝ)≤ε*(n i:ℝ)^2 from cap _ big _ hp ok)

open Filter Asymptotics in
theorem hereditary_isLittleO {I : Type*} {l : Filter I} (input : PairInput) (T : I → Table) (S : I → Finset ℂ) (hs : ∀ i, S i⊆(T i).sites)
    (n : I → ℕ) (grow : Tendsto n l atTop) (budget : ∀ᶠ i in l, ((T i).restrict (S i) (hs i)).pins.card≤n i)
    (models : ∀ᶠ i in l, OnePlace.{u} ((T i).restrict (S i) (hs i))) : (fun i => ((S i).card:ℝ)) =o[l] (fun i => (n i:ℝ)^2) := hereditary_isLittleO_supplied input.supplies T S hs n grow budget models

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

def PlaceLow (P : Place k K) (B : Raw K T) (h : ℂ) := ∃ σ : Equiv.Perm (Fin 3),
  let u := B.sp h (σ 0); let v := B.sp h (σ 1)
  P.ord u=P.ord v ∧ P.ord v<P.ord (B.sp h (σ 2)) ∧ P.valuation (u/v+1)<1

theorem placeLow_iff (P : Place k K) (B : Raw K T) (h : ℂ) : PlaceLow P B h ↔ Low (placeClock P) B h := by
  let C := placeClock P; have eq (z : K) : P.valuation (z+1)<1 ↔ Res C z (-1) := (opposite_iff (C:=C) (x:=z)).symm
  exact exists_congr fun σ => and_congr_right fun _ => and_congr_right fun _ => eq _

/-- The application-facing `FF.Place` entry. Only ordinary pins on the cut
are charged. Constants can be *any* characteristic-zero field; the whole
residue field need not embed into ℂ. -/
theorem place_square_supplied (input : Supplies.{u}) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ {k : Type v} [Field k] [CharZero k] {K : Type u} [Field K] [Algebra k K] (P : Place k K)
      (T : Table) (B : Raw K T) (S : Finset ℂ) (hs : S⊆T.sites), (T.restrict S hs).pins.card≤n →
      (∀ h∈S, PlaceLow P B h ∨ PlaceLow P B.swap h) → (S.card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,b⟩ := hereditary_square_supplied.{u} input ε he
  refine ⟨N,fun n hn {k} _ _ {K} _ _ P T B S hs hp all => ?_⟩
  let := place_charZero P
  exact b _ hn _ T B S hs hp (fun h hh => (all h hh).imp (placeLow_iff ..).mp (placeLow_iff ..).mp)

theorem place_square (input : PairInput) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ {k : Type v} [Field k] [CharZero k] {K : Type u} [Field K] [Algebra k K] (P : Place k K)
      (T : Table) (B : Raw K T) (S : Finset ℂ) (hs : S⊆T.sites), (T.restrict S hs).pins.card≤n →
      (∀ h∈S, PlaceLow P B h ∨ PlaceLow P B.swap h) → (S.card:ℝ)≤ε*(n:ℝ)^2 := place_square_supplied input.supplies ε he

end FieldPlace
end
end PlaceAnti
