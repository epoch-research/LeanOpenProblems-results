import Submission.Proof.VerticalCutMain
import Submission.Proof.VerticalCutReal

/-! Preferred movie handoff: disjoint compact monotone windows, only the
nominated *doubly contained* marks, and used rational FUNCTION names.
All plane geometry, physical catalogs and exceptional-point losses are on
this side of the interface. -/
namespace Research104.VerticalCut
noncomputable section
open MesoPack Finset
open scoped Classical
variable {T : Table} {D t : ℕ} {C : Chart T D}

def names (C : Chart T D) (M : Finset ℂ) := (M.image (fun h ↦ name (C.atG 0 h))) ∪ M.image (fun h ↦ name (C.atG 1 h))

theorem physical_visits (reg : C.regular) (M : Finset ℂ) (sub : M⊆T.sites) : (visitors T M).card ≤ 2*(names C M).card := by
  let v (j : Fin 2) := M.image fun h ↦ T.w h j.castSucc
  have cover : visitors T M ⊆ v 0 ∪ v 1 := by
    intro p h; obtain ⟨z,hz,hp⟩ := mem_biUnion.mp h; rcases mem_insert.mp hp with rfl|h
    · exact mem_union_left _ (mem_image_of_mem _ hz)
    · obtain rfl := mem_singleton.mp h; exact mem_union_right _ (mem_image_of_mem _ hz)
  have count (j : Fin 2) : (v j).card ≤ (names C M).card := by
    apply card_le_card_of_injOn (name ∘ C.graph j) _ ((reg.1 j).mono (image_subset_image sub))
    intro p hp; obtain ⟨h,hh,rfl⟩ := mem_image.mp hp; fin_cases j
    · exact mem_union_left _ (mem_image_of_mem _ hh)
    · exact mem_union_right _ (mem_image_of_mem _ hh)
  exact (card_le_card cover).trans ((card_union_le ..).trans ((Nat.add_le_add (count 0) (count 1)).trans_eq (two_mul _).symm))

structure MovieBins (F : BaseData C t) (G : F.Atlas) (n r A K : ℕ) (η : ℝ) where
  fine : ℕ
  home : Fin fine → F.Index G
  part : Fin fine → Finset ℂ
  apart : ∀ i j,i≠j → Disjoint (part i) (part j)
  placed : ∀ i h,h∈part i → h∈F.safe (home i).1 ∧ T.w h 2∈(home i).2.val
  mass : (∑ i,((F.safe i).card:ℝ)) ≤ (∑ i,((part i).card:ℝ))+η*(n:ℝ)^2+K*(n:ℝ)*r
  cap : ∀ i,(part i).card≤A*t^2
  visits : ∑ i,(names C (part i)).card ≤ K*n*r

/-- Only the synchronized sweep on the actual compact intervals is conditional.
Every `F.safe` mark has both semantic containment tests, is off the base
polar and all other components, and uses a pin in a supplied interval's
interior. `base_inj` is global on the sum of the CLOSED intervals.
`window_fiber` supplies an actual nonzero fiber on each nonempty interval.
The callback need not purchase catalogs or know the physical decoder. -/
def WindowSweep (D : ℕ) : Prop := ∀ η : ℝ, 0<η → ∃ A K τ : ℕ, ∀ t≥τ, 0<t → ∀ s : ℕ, 0<s →
  ∀ {T : Table} (C : Chart T D), C.regular → T.pins.card≤t*s^2 → ∀ F : BaseData C t,
    F.q.totalDegree≤16*s → F.Costs s → ∀ G : F.Atlas, Fintype.card (F.Index G)≤12*(bOne+608)*s^2 →
      Nonempty (MovieBins F G (t*s^2) (s^2) A K η)

/-- This adapter supplies the atlas and pays the actual exceptional bases,
not the fibers of their horizontal projections. Two physical roles may
use the same rational name at different marks. -/
theorem WindowSweep.budget (M : WindowSweep D) : SweepBudget D := by
  intro η hp; obtain ⟨A,K,τ,give⟩ := M η hp
  refine ⟨A,2*K+1024,τ,?_⟩; intro t ht tp s sp T C reg size F deg costs
  obtain ⟨G⟩ := F.atlas; have totals := F.totals G sp deg costs
  obtain ⟨V⟩ := give t ht tp s sp C reg size F deg costs G totals.1
  have sub (i) : V.part i⊆F.req (V.home i).1 := fun h hz ↦ (mem_filter.mp (V.placed i h hz).1).1
  let Z : Bins T (Fin V.fine) F.Window := {
    part := V.part, coarse := fun i ↦ F.addr G (V.home i), pool := F.catalog,
    sub := fun i ↦ (sub i).trans ((filter_subset ..).trans (F.sub _)), disj := V.apart,
    fixed := fun i h hz ↦ F.group_catalog G (V.home i) (V.placed i h hz).2 }
  refine ⟨⟨V.fine,Z,fun _ ↦ Subset.rfl,sub,?_,V.cap,?_⟩⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr totals.2; push_cast at h
    have sz := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr size) (show 0≤1024*(s:ℝ)^2 by positivity)
    have vm := V.mass; push_cast at sz vm ⊢; change (∑ i,((F.req i).card:ℝ))≤(∑ i,((V.part i).card:ℝ))+_+_ ; nlinarith only [h,vm,sz,mul_nonneg (Nat.cast_nonneg K) (mul_nonneg (Nat.cast_nonneg t) (show 0≤(s:ℝ)^4 by positivity))]
  · have h := sum_le_sum (s := univ) (fun i _ ↦ physical_visits reg (V.part i) (Z.sub i)); rw [←mul_sum] at h
    exact h.trans ((Nat.mul_le_mul_left 2 V.visits).trans (by ring_nf; omega))

/-- Site-uniform conclusion from the compact-window version of the budget. -/
theorem chart_little_of_windows {D : ℕ} (sweep : WindowSweep D) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ {T : Table} (_ : Chart T D), T.pins.card≤n → (T.sites.card:ℝ)≤ε*(n:ℝ)^2 := chart_little sweep.budget ε he

open Filter Asymptotics in
/-- Filter form with changing tables, assignments and retained sublists.
Only the pins used by the restricted nominations need fit the budget. -/
theorem retained_isLittleO {I : Type*} {l : Filter I} {D : ℕ} (sweep : WindowSweep D)
    (T : I → Table) (S : I → Finset ℂ) (sub : ∀ i,S i⊆(T i).sites)
    (n : I → ℕ) (grow : Tendsto n l atTop) (budget : ∀ᶠ i in l, ((T i).restrict (S i) (sub i)).pins.card≤n i)
    (models : ∀ᶠ i in l, Nonempty (Chart ((T i).restrict (S i) (sub i)) D)) :
    (fun i ↦ ((S i).card:ℝ)) =o[l] (fun i ↦ (n i:ℝ)^2) := by
  apply isLittleO_iff.mpr; intro ε he; obtain ⟨N,cap⟩ := chart_little_of_windows sweep ε he
  filter_upwards [grow.eventually_ge_atTop N,budget,models] with i big hp ok
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (n i:ℝ)),abs_of_nonneg (Nat.cast_nonneg (S i).card (α := ℝ))] using
    (show ((S i).card:ℝ)≤ε*(n i:ℝ)^2 from cap _ big ok.some hp)

end
end Research104.VerticalCut
