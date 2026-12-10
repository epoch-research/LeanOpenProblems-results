import Submission.Proof.VerticalCutBase

/-! A partition of the *finite physical rosters* on the base wall. Ties
at a point on two component equations get a single owner; no deletion of
other points in an entire projection fiber. -/
namespace Research104.VerticalCut
noncomputable section
open MvPolynomial Finset MesoPack HamPartition
open scoped Classical
variable {T : Table} {D : ℕ}

structure BaseData (C : Chart T D) (t : ℕ) where
  q : PP
  nz : q≠0
  pins : components q → Finset ℂ
  marks : components q → Finset ℂ
  cuts : (i : components q) → RelCuts i.val
  sub : ∀ i, marks i ⊆ T.sites
  roster : ∀ i, pins i ⊆ pinsAt T 2
  assigned : ∀ i z, z∈marks i → T.w z 2∈pins i
  onCurve : ∀ i u, u∈pins i → eval (C.base u) i.val=0
  separate : ∀ i j, i ≠ j → Disjoint (pins i) (pins j)
  capX : ∀ i b,(leafPool (pins i) C.base (cuts i).coarse.f b).card ≤ t
  capP : ∀ i b,(leafPool (marks i) C.coord (cuts i).fine.f b).card ≤ t^2
  coarseDegree : ∀ i, t*i.val.totalDegree*((cuts i).coarse.degree+1) ≤ 72*(t*i.val.totalDegree^2+(pins i).card)
  fineDegree : ∀ i, t^2*i.val.totalDegree*((cuts i).fine.degree+1)^3 ≤ 1149984*(t^2*i.val.totalDegree^4+(marks i).card)

abbrev outerSites (C : Chart T D) (q : PP) := T.sites.filter fun z ↦ eval (xy (C.x z)) q≠0

/-- Together with the strict open pool these are exactly the original marks. -/
theorem prepare (C : Chart T D) (q : PP) (nz : q≠0) {t : ℕ} (tp : 0<t) : ∃ F : BaseData C t,
    F.q=q ∧ (outerSites C q).card + ∑ i, (F.marks i).card = T.sites.card := by
  let home (u : ℂ) : Option (components q) := if h : eval (C.base u) q=0 then some ⟨(comp_zero nz h).choose,(comp_zero nz h).choose_spec.1⟩ else none
  let B (i : components q) := (pinsAt T 2).filter (fun u ↦ home u=some i)
  let S (i : components q) := codePart T.sites (fun z ↦ home (T.w z 2)) (some i)
  let F (i : components q) := relativeCuts i.val (comp_ir i.property) (B i) C.base (S i) C.coord tp
  have spec (i : components q) := rel_cuts i.val (comp_ir i.property) (B i) C.base (S i) C.coord tp
  let data : BaseData C t := {
    q := q, nz := nz, pins := B, marks := S, cuts := F,
    sub := fun _ _ hz ↦ (in_part hz).1, roster := fun _ ↦ filter_subset ..,
    assigned := fun i z hz ↦ mem_filter.mpr ⟨mem_image_of_mem _ (in_part hz).1,(in_part hz).2⟩,
    onCurve := by
      intro i u hu; have h : home u=some i := (mem_filter.mp hu).2; dsimp [home] at h; split at h
      · rename_i zero; obtain rfl := Option.some.inj h; exact (comp_zero nz zero).choose_spec.2
      · contradiction
    separate := fun _ _ h ↦ disjoint_left.mpr fun u hi hj ↦ h (Option.some.inj (((mem_filter.mp hi).2 : home u=_).symm.trans (mem_filter.mp hj).2)),
    capX := fun i ↦ (spec i).1, capP := fun i ↦ (spec i).2.1, coarseDegree := fun i ↦ (spec i).2.2.1, fineDegree := fun i ↦ (spec i).2.2.2 }
  refine ⟨data,rfl,?_⟩; have eq := part_sum T.sites (fun z ↦ home (T.w z 2)); rw [Fintype.sum_option] at eq
  have none : codePart T.sites (fun z ↦ home (T.w z 2)) none=outerSites C q := by ext z; simp [codePart,outerSites,home,Chart.base]
  rw [none] at eq; exact eq

namespace BaseData
variable {C : Chart T D} {t : ℕ} (F : BaseData C t)

abbrev d (i : components F.q) := i.val.totalDegree
abbrev a (i : components F.q) := (F.cuts i).coarse.degree
abbrev L (i : components F.q) := (F.cuts i).fine.degree
abbrev O (i : components F.q) := openSites C (F.marks i) (F.cuts i).coarse (F.cuts i).fine
abbrev req (i : components F.q) := request C i.val (F.cuts i) (F.marks i)
abbrev Window := (i : components F.q) × Option (windows (F.pins i) C.base (F.cuts i).coarse)
def catalog (j : F.Window) := winPool (F.pins j.1) C.base (F.cuts j.1).coarse j.2

theorem catalog_width (j : F.Window) : (F.catalog j).card ≤ t := by rcases j with ⟨i,_|w⟩; exact Nat.zero_le _; exact F.capX ..

theorem pins_sum : ∑ i,(F.pins i).card ≤ T.pins.card := by
  rw [←card_biUnion (show ((univ : Finset (components F.q)) : Set _).PairwiseDisjoint F.pins from fun i _ j _ h ↦ F.separate i j h)]
  apply (card_le_card ?_).trans (pin_bound T 2); exact biUnion_subset.mpr fun i _ ↦ F.roster i

theorem marks_sum : ∑ i,(F.marks i).card ≤ T.sites.card := by
  have di : (Set.univ : Set (components F.q)).PairwiseDisjoint F.marks := fun i _ j _ h ↦ disjoint_left.mpr fun z hi hj ↦ disjoint_left.mp (F.separate i j h) (F.assigned i z hi) (F.assigned j z hj)
  rw [←card_biUnion (by simpa using di : ((univ : Finset (components F.q)) : Set _).PairwiseDisjoint F.marks)]; exact card_le_card (biUnion_subset.mpr fun i _ ↦ F.sub i)

theorem dpos (i : components F.q) : 0 < F.d i := by obtain ⟨j,h,_⟩ := axis (comp_ir i.property); exact h.trans_le (degreeOf_le_totalDegree ..)

theorem sum_d : ∑ i,F.d i ≤ F.q.totalDegree := by rw [Finset.sum_coe_sort]; exact comp_degree F.nz

def V (i : components F.q) := 400*(F.d i+1)*(F.a i+(2*D+1)*F.L i+F.d i+1)
def W (i : components F.q) := (windows (F.pins i) C.base (F.cuts i).coarse).card+1

theorem window_card : Fintype.card F.Window=∑ i,F.W i := by simp [Window,W,Fintype.card_sigma]

theorem price_open (tp : 0<t) (i : components F.q) : Paid t 1 (F.O i).card (2*T.pins.card*F.V i) (F.W i) := by
  exact open_price C (F.sub i) (F.assigned i) _ _ tp (F.capX i) (by simpa using F.capP i) (some ⟨i.val,(comp_ir i.property).ne_zero⟩)
    (by rintro f eq z hz; cases Option.some.inj eq; exact F.onCurve i _ (F.assigned i z hz))

theorem cover (i : components F.q) : (F.marks i).card ≤ (F.O i).card+(F.req i).card+T.pins.card*(2*F.d i*F.a i)+2*T.pins.card*(2*F.d i*((2*D+1)*F.L i)) :=
  base_loss C i.val (comp_ir i.property) _ _ (F.sub i) (fun z hz ↦ F.onCurve i _ (F.assigned i z hz))

end BaseData
end
end Research104.VerticalCut
