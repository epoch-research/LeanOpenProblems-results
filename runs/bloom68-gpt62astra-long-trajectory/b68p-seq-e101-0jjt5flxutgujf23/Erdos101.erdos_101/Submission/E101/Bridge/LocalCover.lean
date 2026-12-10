import Submission.E101.Bridge.LocalCrop

/-! # The cheap second physical cover

Charge missing *rows* in failed second tiles, independently of the first
pass selection, with load at most one second side per whole wire in a
passing tile. No joint ergodicity for either tile sublattice is required. -/
namespace E101.Bridge.Local
open Camera Process Weld MeasureTheory Filter Finset Stationary
open scoped Classical
noncomputable section

/-- Each half-open unit square has at most one true point. Thus the full
bad-tile row loss is at most one tile area, also for boundary offset 1. -/
theorem rows_card_le {x : Code} {gap : ℝ} (v : Valid gap x) {s : ℕ} (hs : 0 < s) (u : Weld.Tile) :
    (rows s u x).card ≤ s^2 := by
  let g := corner s u
  let bins := Ico g.1 (g.1+s) ×ˢ Ico g.2 (g.2+s)
  let f (p : Cell) : Cell := (⌊(x.pos p).1⌋,⌊(x.pos p).2⌋)
  have maps : Set.MapsTo f (rows s u x) bins := by
    intro p hp; obtain ⟨⟨l,r⟩,b,t⟩ := (addr_iff hs u _).mp ((mem_rows hs u x p).mp hp).2
    have ax {t : ℝ} {z : ℤ} (lo : 0 ≤ t-z) (up : t-z < s) : ⌊t⌋ ∈ Ico z (z+s) :=
      mem_Ico.mpr ⟨Int.le_floor.mpr (by linarith),Int.floor_lt.mpr (by push_cast; linarith)⟩
    exact mem_product.mpr ⟨ax l r,ax b t⟩
  have inj : Set.InjOn f (rows s u x) := by
    intro p hp q hq eqn; by_contra ne
    have sep := v.separated ((mem_rows hs u x p).mp hp).1 ((mem_rows hs u x q).mp hq).1 ne
    have ax {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a-b| < 1 := by
      obtain ⟨l,r⟩ := Int.floor_eq_iff.mp h; rw [abs_lt]; constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b]
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at sep
    exact sep.not_gt (max_lt (ax (congrArg Prod.fst eqn)) (ax (congrArg Prod.snd eqn)))
  apply (card_le_card_of_injOn f maps inj).trans; simp [bins,sq]

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ}
namespace Data
variable (d : Data L A a B ε β s)

def goodTiles (H : Finset Weld.Tile) (z : Ω) := H.filter fun u => d.G z u = true

def miss (H : Finset Weld.Tile) (z : Ω) := (H.filter fun u => d.G z u = false).biUnion fun u => rows s u (X z)

theorem covered (H : Finset Weld.Tile) (z : Ω) : H.biUnion (fun u => rows s u (X z)) ⊆
    d.miss H z ∪ (d.goodTiles H z).biUnion (fun u => rows s u (X z)) := by
  intro p hp; obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  cases h : d.G z u with
  | false => exact mem_union_left _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,hp⟩)
  | true => exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,hp⟩)

variable {d} {z : Ω}

theorem At.miss_bound (hz : d.At z) (H : Finset Weld.Tile) :
    ((d.miss H z).card:ℝ) ≤ (s:ℝ)^2 * ∑ u ∈ H, d.Y u z := by
  let F := H.filter fun u => d.G z u = false
  calc _ ≤ ∑ u ∈ F, ((rows s u (X z)).card:ℝ) := by exact_mod_cast (card_biUnion_le (s := F) (t := fun u => rows s u (X z)))
       _ ≤ ∑ u ∈ F, (s:ℝ)^2 * d.Y u z := by
          apply sum_le_sum; intro u hu
          have one : 1 ≤ d.Y u z := by rw [hz.cost_eq,(mem_filter.mp hu).2]; exact one_le_bill ..
          calc _ ≤ (s:ℝ)^2 := by exact_mod_cast rows_card_le hz.valid d.hs u
               _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) one
       _ ≤ ∑ u ∈ H, (s:ℝ)^2 * d.Y u z := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => mul_nonneg (sq_nonneg _) (d.Y_nonneg ..)
       _ = _ := (mul_sum ..).symm

/-- All four true names of a physical row are listed. The load uses the
actual canonical names, so applies to any subchunk cut out on the first pass. -/
theorem At.cover_load (hz : d.At z) (hg : 0 < gap) (u : Weld.Tile) :
    (∀ p ∈ rows s u (X z), ∀ j, repOf (X z) (p,j) ∈ wires A s u (X z)) ∧
    ∀ (U : Finset Cell), U ⊆ rows s u (X z) → ∀ i ∈ wires A s u (X z),
      (U.filter (fun p => ∃ j, repOf (X z) (p,j) = i)).card ≤ s := by
  obtain ⟨P,C⟩ := exists_complete hz.valid hg hz.loc A d.hs {u}
  have h := mem_singleton_self u
  rw [← C.rows_eq u h,← C.wires_eq u h]
  refine ⟨fun p hp j => C.slot p j ▸ P.slot_listed d.hA d.hs hp j,?_⟩
  intro U sub i hi
  let F := U.filter fun p => ∃ j, repOf (X z) (p,j) = i
  have rows (p) (hp : p ∈ F) := sub (mem_filter.mp hp).1
  have b := P.wire_load (F := F) (z := u) (n := 0) d.hs (mem_filter.mp hi).1 (fun p hp => (mem_filter.mp (rows _ hp)).1)
    (fun p hp => by rw [(mem_filter.mp (rows p hp)).2]; simp) (fun p hp => by
      obtain ⟨j,eqn⟩ := (mem_filter.mp hp).2; rw [← eqn,← C.slot]; exact P.onWire p (mem_filter.mp (rows p hp)).1 j)
  simpa only [side,Nat.mul_zero,Nat.zero_add,Nat.one_mul] using b

variable [MeasurableConstVAdd Cell Ω]

/-- For any deterministic finite family of second tiles, a high-probability
cover losing at most `γ` times their physical area in *actual missing sites*.
The conull load/slot/placement facts are valid on this same event. -/
theorem cover_event (d : Data L A a B ε β s) (H : Finset Weld.Tile) {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-β/γ ≤ μ.real E ∧ ∀ᵐ z ∂μ, z ∈ E →
      d.At z ∧ ((d.miss H z).card:ℝ) ≤ γ*(s:ℝ)^2*H.card := by
  let T z := ∑ u ∈ H, d.Y u z
  have mt : Measurable T := H.measurable_fun_sum fun u _ => d.measurable_Y u
  have hi : Integrable T μ := integrable_finsetSum H (fun u _ => d.integrable_Y u)
  let fail := {z | γ*(H.card:ℝ) < T z}
  have mf : MeasurableSet fail := measurableSet_lt measurable_const mt
  have cost : ∫ z, T z ∂μ ≤ H.card*β := by
    dsimp [T]; rw [integral_finsetSum H fun u _ => d.integrable_Y u]; exact (sum_le_sum fun u _ => d.mean_Y u).trans_eq (by simp)
  have pf : μ.real fail ≤ β/γ := by
    rcases H.eq_empty_or_nonempty with rfl | nonempty
    · simpa [fail,T] using (div_nonneg hβ hγ.le)
    have pos : (0:ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
    have est := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sum_nonneg (s := H) fun u _ => d.Y_nonneg u z) hi (γ*H.card)).trans cost
    have sub : fail ⊆ {z | γ*(H.card:ℝ) ≤ T z} := fun z (h : γ*(H.card:ℝ) < T z) => h.le
    have ub := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) sub) (mul_pos hγ pos).le).trans est
    rw [le_div_iff₀ hγ]; exact le_of_mul_le_mul_right (a := (H.card:ℝ)) (by linarith only [ub]) pos
  refine ⟨failᶜ,mf.compl,by rw [probReal_compl_eq_one_sub mf]; linarith,?_⟩
  filter_upwards [d.ae_tiles] with z hz pass
  have le : T z ≤ γ*H.card := le_of_not_gt pass
  exact ⟨hz,(hz.miss_bound H).trans (by linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (s:ℝ))])⟩

end Data
end
end E101.Bridge.Local
