import Submission.Proof.HeightCalibratePhysical
import Submission.Proof.HeightCalibrateBudget

/-! # Uniform calibration starting from an ordinary slotted site table

The only asymptotic incidence input is `OrdinarySparse`: two specified
physical Cartesian quadrics and two different measured slots, third slot free.
Quantifiers of `calibrated_restriction` allow a new field and ordinary reading
AFTER the old parent has been returned. -/
namespace HeightCalibrate.Physical
open Finset Slots Reading
noncomputable section
open scoped Classical
universe u

def cell (U : MesoPack.Table) (i j : Fin 3) (A B : Finset ℂ) :=
  U.sites.filter fun h => U.w h i ∈ A ∧ U.w h j ∈ B

def SparseAt (L n : ℕ) (U : MesoPack.Table) := ∀ i j : Fin 3, i ≠ j → ∀ A B : Finset ℂ,
  Conic id A → Conic id B → L*(cell U i j A B).card ≤ n^2

def OrdinarySparse := ∀ L : ℕ, 0 < L → ∃ N : ℕ, ∀ U : MesoPack.Table, N ≤ U.pins.card → SparseAt L U.pins.card U

private theorem padded (sparse : OrdinarySparse) (L : ℕ) (pos : 0 < L) : ∃ N : ℕ, ∀ n ≥ N, ∀ U : MesoPack.Table,
    U.pins.card ≤ n → SparseAt L n U := by
  obtain ⟨m,hm⟩ := sparse L pos; refine ⟨(L+1)*(m+1),?_⟩
  intro n hn U un i j ne A B ac bc; by_cases h : m ≤ U.pins.card
  · exact (hm _ h i j ne A B ac bc).trans (Nat.pow_le_pow_left un 2)
  · have c := (card_filter_le .. : (cell U i j A B).card ≤ U.sites.card).trans U.sites_le
    have a : L*U.pins.card ≤ n := (Nat.mul_le_mul_left L (le_of_not_ge h)).trans (by nlinarith only [hn])
    exact (Nat.mul_le_mul_left L c).trans (by simpa only [sq,← mul_assoc] using Nat.mul_le_mul a un)

theorem image_wall {I : Type*} {pos : I → ℂ} {A : Finset I} (h : Conic pos A) : Conic id (A.image pos) := by
  obtain ⟨f,ne,wall⟩ := h; refine ⟨f,ne,?_⟩; intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact wall _ hi

private theorem actual_price {I E F : Type*} [Field F] {T : Slots I E} {C : Finset E} {G : Reading I E F}
    (good : G.Good T C) {n L : ℕ} (pos : 0 < L) (h : SparseAt L n good.ordinary) (i j : Fin 3) (ne : i ≠ j) :
    WallPrice (Conic G.pos) (fun e => marks T e i) (fun e => marks T e j) C (n^2/L) := by
  intro A B ac bc; apply (Nat.le_div_iff_mul_le pos).mpr
  let W := cell good.ordinary i j (A.image G.pos) (B.image G.pos)
  have sub : (C.filter (fun e => marks T e i ∈ A ∧ marks T e j ∈ B)).card ≤ W.card := by
    apply card_le_card_of_injOn G.center _ (good.sites.mono (filter_subset ..))
    intro e he; obtain ⟨he,ha,hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem _ he,(good.wires he i) ▸ mem_image_of_mem G.pos ha,(good.wires he j) ▸ mem_image_of_mem G.pos hb⟩
  rw [mul_comm]; exact (Nat.mul_le_mul_left _ sub).trans (h i j ne _ _ (image_wall ac) (image_wall bc))

private theorem ordinary_size {I E F : Type*} [Field F] {T : Slots I E} {C : Finset E} {G : Reading I E F}
    (good : G.Good T C) : good.ordinary.pins.card ≤ T.pins.card := by
  apply card_image_le.trans (card_le_card ?_); intro i hi; simp only [used,mem_union,mem_image] at hi
  rcases hi with (⟨e,_,rfl⟩|⟨e,_,rfl⟩)|⟨e,_,rfl⟩
  · exact T.own_mem e
  · exact (T.end_mem e).1
  · exact (T.end_mem e).2

/-- Linear marked degree of the actual parent on which ordinary seed selection
can run. `P.A` is not the eventual height-selected small list. -/
theorem parent_minimum {U : MesoPack.Table} (A : Slotted U) {B : ℕ} (P : Active A.slots univ B)
    {i : ℂ} (hi : i ∈ (restrictSites P.P.A).pins) : U.pins.card ≤ block B *
    (MesoPack.degree U.key (restrictSites P.P.A).sites i) := by
  let T := A.slots; let E := P.P.A; let W := P.P.W
  have mem (e : U.sites) (he : e ∈ E) {j : Fin 3} (eq : U.w e j = i) :
      (e:ℂ) ∈ ((restrictSites E).sites.filter (fun h => i ∈ U.key h)) :=
    mem_filter.mpr ⟨mem_image_of_mem _ he,mem_image.mpr ⟨j,mem_univ _,eq⟩⟩
  have deg : min P.scale.d P.scale.s ≤ MesoPack.degree U.key (restrictSites E).sites i := by
    by_cases own : i ∈ E.image T.p
    · refine (min_le_right ..).trans ((P.P.busy _ own).le.trans ?_)
      exact card_le_card_of_injOn Subtype.val (fun e he => mem e (mem_filter.mp he).1 (j := 2) (mem_filter.mp he).2) Subtype.val_injective.injOn
    · have used := (restrict_pins A E ▸ hi : i ∈ used T E)
      have iw : i ∈ W := by
        change i ∈ E.image T.p ∪ E.image T.q ∪ E.image T.r at used
        rcases mem_union.mp used with yh|yh
        · rcases mem_union.mp yh with oh|qh; exact (own oh).elim
          obtain ⟨e,he,rfl⟩ := mem_image.mp qh; exact (P.P.internal e he).1
        · obtain ⟨e,he,rfl⟩ := mem_image.mp yh; exact (P.P.internal e he).2
      refine (min_le_left ..).trans ((P.P.degree i iw).trans ?_)
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro e he; obtain ⟨ha,h|h⟩ := mem_filter.mp he
      · exact mem e ha (j := 0) h
      · exact mem e ha (j := 1) h
  simpa only [Slotted.ambient] using P.scale.minimum.trans (Nat.mul_le_mul_left _ deg)

/-- There is one robust original-AB parent for ALL seed-exception cuts of
vanishing relative size and ALL later anchored, nonstationary matched readings.
Both the loss fraction and the height multiple in `Calibrated` depend only on
`ε` (via an integer `B`); the size threshold may use the physical sparsity input. -/
theorem calibrated_restriction (sparse : OrdinarySparse) (ε : ℝ) (hε : 0 < ε) :
    ∃ B > 0, ∃ N : ℕ, ∀ (U : MesoPack.Table) (A : Slotted U), N ≤ U.pins.card → ε*(U.pins.card : ℝ)^2 ≤ U.sites.card →
    ∃ P : Active A.slots univ B, ∀ X : Finset ℂ, X.card ≤ exceptionCap B U.pins.card →
    ∀ (F : Type u) [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]
      (G : Reading ℂ U.sites F), G.Good A.slots (P.P.C X) → Anchored G A.slots (P.P.C X) → Moving G (P.P.C X) →
      Nonempty (Calibrated B A.slots (P.P.C X) G) := by
  let B := ⌈ε⁻¹⌉₊; have bp : 0 < B := Nat.ceil_pos.mpr (inv_pos.mpr hε)
  let L := max (wallMult B) (wallMult (secondDen B))
  have lp : 0 < L := (show 0 < wallMult B by dsimp [wallMult,rangeDen,seedDen]; positivity).trans_le (le_max_left ..)
  obtain ⟨n0,read⟩ := padded sparse L lp
  refine ⟨B,bp,n0+largeAt B+largeAt (secondDen B),?_⟩
  intro U A hn den
  have real : (U.pins.card:ℝ)^2 ≤ (B:ℝ)*U.sites.card := calc
    (U.pins.card:ℝ)^2 = ε⁻¹*(ε*(U.pins.card:ℝ)^2) := by field_simp
    _ ≤ ε⁻¹*U.sites.card := mul_le_mul_of_nonneg_left den (inv_nonneg.mpr hε.le)
    _ ≤ (B:ℝ)*U.sites.card := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  obtain ⟨P⟩ := A.parent bp (by omega) (by exact_mod_cast real)
  refine ⟨P,?_⟩; intro X hx F _ _ _ _ _ G good bar motion
  let n := U.pins.card; let p := n^2/L
  have geom := read n (by dsimp [n]; omega) good.ordinary (by simpa [n] using ordinary_size good)
  have bill : L*p ≤ n^2 := by simpa only [mul_comm,p] using Nat.div_mul_le_self (n^2) L
  apply calibrate P (by rw [A.ambient]; omega) X (by simpa using hx) G good bar motion p
  exact ⟨actual_price good lp geom 0 1 (by decide),actual_price good lp geom 0 2 (by decide),actual_price good lp geom 1 2 (by decide),
    by rw [A.ambient]; exact (Nat.mul_le_mul_right p (le_max_left ..)).trans bill,
    by rw [A.ambient]; exact (Nat.mul_le_mul_right p (le_max_right ..)).trans bill⟩
end
end HeightCalibrate.Physical
