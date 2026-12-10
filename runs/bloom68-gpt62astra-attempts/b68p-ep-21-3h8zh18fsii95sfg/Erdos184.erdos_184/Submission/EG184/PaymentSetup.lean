import Submission.EG184.Bins
import Submission.EG184.Expand

/-! # Disjoint access reserves for bin payment

An access table has ten entries at each vertex outside its bin. Cross-bin
entries in the second table are chosen after the first: forbid the reverse
of every first-table choice. Thus no unordered spoke belongs to both tables.
-/

open Finset SimpleGraph
namespace EG184.Payment
variable {V : Type*} [Fintype V]

open Classical in
def Oracle (J : SimpleGraph V) (k : ℕ) (B : Finset V) : Prop :=
  ∀ (F : Finset V) (U : SimpleGraph V), F.card + U.maxDegree < k^80 →
    ∀ ⦃x y : V⦄, x ∈ B \ F → y ∈ B \ F → ∃ p : J.Walk x y,
      p.IsPath ∧ p.length ≤ 4*k^2+2 ∧ (∀ z ∈ p.support, z ∈ B \ F) ∧
      ∀ e ∈ p.edges, e ∉ U.edgeSet

open Classical in
noncomputable def column (S : V → Finset V) (x : V) : Finset V := univ.filter (x ∈ S ·)

@[simp] theorem mem_column {S : V → Finset V} {x y : V} : y ∈ column S x ↔ x ∈ S y := by
  classical
  simp [column]

structure Access (J : SimpleGraph V) (k : ℕ) (B : Finset V) where
  pick : V → Finset V
  valid : ∀ {y x}, x ∈ pick y → y ∉ B ∧ x ∈ B ∧ J.Adj y x
  ten : ∀ y ∉ B, (pick y).card = 10
  cap : ∀ x, (column pick x).card ≤ 2*k^50

variable {J : SimpleGraph V} {B : Finset V} {k : ℕ}

open Classical in
noncomputable def Access.spokes (s : Access J k B) : Finset (Sym2 V) :=
  univ.biUnion fun y ↦ (s.pick y).image (fun x ↦ s(y,x))

theorem Access.mem_spokes (s : Access J k B) {e : Sym2 V} :
    e ∈ s.spokes ↔ ∃ y x, x ∈ s.pick y ∧ s(y,x) = e := by
  classical
  simp [Access.spokes]

open Classical in
theorem Access.spokes_sub (s : Access J k B) : s.spokes ⊆ J.edgeFinset := by
  classical
  intro e he
  obtain ⟨y,x,h,rfl⟩ := s.mem_spokes.mp he
  exact mem_edgeFinset.mpr (s.valid h).2.2

theorem Access.card_spokes (s : Access J k B) : s.spokes.card ≤ 10*Fintype.card V := by
  classical
  calc
    _ ≤ ∑ y : V, ((s.pick y).image (fun x ↦ s(y,x))).card := card_biUnion_le
    _ ≤ ∑ _y : V, 10 := sum_le_sum fun y _ ↦ card_image_le.trans <| by
      by_cases hy : y ∈ B
      · have hem : s.pick y = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h ↦ (s.valid h).1 hy)
        simp [hem]
      · exact (s.ten y hy).le
    _ = _ := by simp [Nat.mul_comm]

/-- Balance the rows whose reverse spokes have already been prohibited. -/
private theorem choose_rows (I : Finset V) (M : V → Finset V) (c : ℕ) (hc : 0 < c)
    (hN : Fintype.card V ≤ c*c) (hM : ∀ y ∈ I, 10*c+10 ≤ (M y).card) :
    ∃ R : V → Finset V, (∀ y ∈ I, R y ⊆ M y ∧ (R y).card = 10) ∧
      (∀ y ∉ I, R y = ∅) ∧ ∀ x, (column R x).card ≤ c := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp, by simp [column]⟩
  | insert y I hy ih =>
    obtain ⟨R,hr,hzero,hcap⟩ := ih (fun z hz ↦ hM z (mem_insert_of_mem hz))
    let F := (M y).filter fun x ↦ c ≤ (column R x).card
    have hcF : F.card*c ≤ (univ : Finset V).card * 10 :=
      card_mul_le_card_mul' (fun i x ↦ x ∈ R i) (fun x hx ↦ (mem_filter.mp hx).2)
        (fun i _ ↦ (card_le_card (show F.filter (· ∈ R i) ⊆ R i from fun _ h ↦ (mem_filter.mp h).2)).trans <| by
          by_cases hi : i ∈ I
          · exact (hr i hi).2.le
          · simp [hzero _ hi])
    have hF : F.card ≤ 10*c := Nat.le_of_mul_le_mul_right (c := c) (by
      calc F.card*c ≤ Fintype.card V * 10 := by simpa using hcF
           _ ≤ (c*c)*10 := Nat.mul_le_mul_right _ hN
           _ = (10*c)*c := by ac_rfl) hc
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 10 ≤ ((M y) \ F).card by
      have := hM y (mem_insert_self ..); have := card_le_card_sdiff_add_card (s := M y) (t := F); omega)
    let R' (i : V) := if i = y then T else R i
    refine ⟨R', ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa [R'] using And.intro (hT.trans sdiff_subset) ht
      · simpa [R', show i ≠ y from fun e ↦ hy (e ▸ hi)] using hr i hi
    · intro i hi
      obtain ⟨hne,hn⟩ := not_or.mp (hi ∘ mem_insert.mpr)
      simp [R',hne,hzero i hn]
    · intro x
      by_cases hx : x ∈ T
      · have hlt : (column R x).card < c := lt_of_not_ge fun hh ↦
          (mem_sdiff.mp (hT hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hT hx)).1,hh⟩)
        have hsub : column R' x ⊆ insert y (column R x) := by
          intro i hi
          by_cases h : i = y
          · exact mem_insert.mpr (.inl h)
          · exact mem_insert_of_mem (mem_column.mpr (by simpa [R',h] using mem_column.mp hi))
        exact (card_le_card hsub).trans ((card_insert_le ..).trans hlt)
      · apply (card_le_card (t := column R x) _).trans (hcap x)
        intro i hi
        have hm := mem_column.mp hi
        by_cases h : i = y
        · exact (hx (by simpa only [R',h,if_pos rfl] using hm)).elim
        · exact mem_column.mpr (by simpa only [R',if_neg h] using hm)

open Classical in
/-- The two routing oracles and two disjoint, load-balanced spoke tables. -/
theorem exists_setup (hk : 10000 ≤ k) (hN : Fintype.card V ≤ k^100)
    (hn : 2 ≤ Fintype.card V) (hex : ExpOn J univ ((k:ℝ)^99)) :
    ∃ B₀ B₁ : Finset V, Disjoint B₀ B₁ ∧ (B₀ ∪ B₁).card ≤ k^94 ∧
      Oracle J k B₀ ∧ Oracle J k B₁ ∧ ∃ (s₀ : Access J k B₀) (s₁ : Access J k B₁),
        Disjoint s₀.spokes s₁.spokes := by
  classical
  obtain ⟨D,hD,hd,route⟩ := exists_bin_route_lists hk hN hn hex
  obtain ⟨B₀,B₁,hdis,hsmall,hh⟩ := exists_hitting_bins hk hN D (by omega) (fun l hl ↦ (hd l hl).1.ge)
  obtain ⟨hn₀,ho₀⟩ := route B₀ (fun l hl ↦ (hh l hl).1)
  obtain ⟨hn₁,ho₁⟩ := route B₁ (fun l hl ↦ (hh l hl).2)
  refine ⟨B₀,B₁,hdis,hsmall,ho₀,ho₁,?_⟩
  let Bs : Fin 2 → Finset V := ![B₀,B₁]
  let M := fun y ↦ nb J y univ
  have hint (y : V) (B : Finset V) : M y ∩ B = nb J y B := by ext x; simp [M, nb, and_comm]
  obtain ⟨P,hsub,hcard,hload⟩ := exists_balanced_access hk hN univ Bs M
  have vl (y : V) (j : Fin 2) {x : V} (hx : x ∈ P y j) : x ∈ Bs j ∧ J.Adj y x := by
    have := hsub y j hx; rw [hint] at this; exact mem_nb.mp this
  have ten (y : V) (j : Fin 2) : (P y j).card = 10 := by
    have hh : k^80 ≤ (M y ∩ Bs j).card := by
      rw [hint]; fin_cases j
      · exact hn₀ y
      · exact hn₁ y
    rw [hcard, if_pos ⟨mem_univ _,hh⟩]
  have load (x : V) (j : Fin 2) : (column (P · j) x).card ≤ k^50 :=
    (card_le_card (fun _ h ↦ mem_filter.mpr ⟨mem_univ _,⟨j,mem_column.mp h⟩⟩)).trans (hload x)
  let R₀ y := if y ∈ B₀ then ∅ else P y 0
  have sub₀ {x y : V} (h : x ∈ R₀ y) : y ∉ B₀ ∧ x ∈ P y 0 := by
    by_cases hy : y ∈ B₀ <;> simp_all only [R₀,if_true,if_false,notMem_empty,not_false_eq_true,true_and]
  have cap₀ (x : V) : (column R₀ x).card ≤ k^50 :=
    (card_le_card (fun _ h ↦ mem_column.mpr (sub₀ (mem_column.mp h)).2)).trans (load x 0)
  let s₀ : Access J k B₀ := ⟨R₀, fun {y x} h ↦ ⟨(sub₀ h).1,vl y 0 (sub₀ h).2⟩,
    fun y hy ↦ by simpa [R₀,hy] using ten y 0, fun x ↦ by have := cap₀ x; omega⟩
  let M₁ y := nb J y B₁ \ column R₀ y
  have slack : 11*k^50 + 10 ≤ k^80 := calc
    _ ≤ 21*k^50 := by have := one_le_pow₀ (by omega : 1 ≤ k) (n := 50); omega
    _ ≤ k*k^50 := Nat.mul_le_mul_right _ (by omega)
    _ = k^51 := (pow_succ' k 50).symm
    _ ≤ _ := pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide)
  obtain ⟨T,hT,hToff,hTcap⟩ := choose_rows B₀ M₁ (k^50) (by positivity) (by rwa [← pow_add])
    (fun y _ ↦ by have := hn₁ y; have := cap₀ y
                  have := card_le_card_sdiff_add_card (s := nb J y B₁) (t := column R₀ y)
                  dsimp only [M₁]; omega)
  let R₁ y := if y ∈ B₀ then T y else if y ∈ B₁ then ∅ else P y 1
  have sub₁ {y x : V} (h : x ∈ R₁ y) : y ∉ B₁ ∧ x ∈ B₁ ∧ J.Adj y x ∧ y ∉ R₀ x := by
    by_cases hy : y ∈ B₀
    · have ht := mem_sdiff.mp ((hT y hy).1 (by simpa [R₁,hy] using h))
      exact ⟨disjoint_left.mp hdis hy, (mem_nb.mp ht.1).1,(mem_nb.mp ht.1).2, fun hh ↦ ht.2 (mem_column.mpr hh)⟩
    by_cases hb : y ∈ B₁
    · simp [R₁,hy,hb] at h
    · have hp := vl y 1 (by simpa [R₁,hy,hb] using h : x ∈ P y 1)
      exact ⟨hb,hp.1,hp.2,fun hh ↦ hy (vl x 0 (sub₀ hh).2).1⟩
  let s₁ : Access J k B₁ := ⟨R₁, fun {y x} h ↦ ⟨(sub₁ h).1,(sub₁ h).2.1,(sub₁ h).2.2.1⟩, by
    intro y hy
    by_cases hb : y ∈ B₀
    · simpa [R₁,hb] using (hT y hb).2
    · simpa [R₁,hb,hy] using ten y 1, by
    intro x
    have hs : column R₁ x ⊆ column T x ∪ column (P · 1) x := by
      intro y hy
      have hm := mem_column.mp hy
      by_cases h : y ∈ B₀
      · exact mem_union_left _ (mem_column.mpr (by simpa [R₁,h] using hm))
      · exact mem_union_right _ (mem_column.mpr (by simpa [R₁,h,(sub₁ hm).1] using hm))
    have := (card_le_card hs).trans (card_union_le ..)
    have := hTcap x; have := load x 1; omega⟩
  refine ⟨s₀,s₁,disjoint_left.mpr ?_⟩
  intro e he₀ he₁
  obtain ⟨y,x,hx,rfl⟩ := s₀.mem_spokes.mp he₀
  obtain ⟨u,v,hv,eq⟩ := s₁.mem_spokes.mp he₁
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact disjoint_left.mp hdis (s₀.valid hx).2.1 (s₁.valid hv).2.1
  · exact (sub₁ hv).2.2.2 hx

end EG184.Payment
