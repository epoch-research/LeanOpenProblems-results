import Submission.EG184.Compress184Host
import Submission.EG184.Pure184Realize

/-! A physical job records its ordinary edge inventory separately from the
requests it makes on the private core.  A realization consumes exactly both. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
open CycleJobs184 LinkSupply184 Tolerant184
variable {V : Type*} [Fintype V]

structure Task (G : SimpleGraph V) where
  E : Finset (Sym2 V)
  k : ℕ
  gaps : Finset (Fin k)
  x : gaps → V
  y : gaps → V
  xi : Function.Injective x
  yi : Function.Injective y
  xy : ∀ i j, x i ≠ y j
  pins : Finset V
  pinned : ∀ i, x i ∈ pins ∧ y i ∈ pins
  incident : ∀ i, (∃ e ∈ E, x i ∈ e) ∧ (∃ e ∈ E, y i ∈ e)
  build : ∀ p : (i : gaps) → G.Walk (x i) (y i), (∀ i, (p i).IsPath) →
    (∀ i, Disjoint (interior (p i)) (pins : Set V)) →
    (Pairwise fun i j ↦ Disjoint (interior (p i)) (interior (p j))) →
    ∃ Z : G.Subgraph, IsPiece Z ∧ Z.edgeSet = (E : Set (Sym2 V)) ∪ ⋃ i, (p i).edgeSet

variable {G : SimpleGraph V} {H T : Finset V} {g : ℕ}

structure Task.Fits (P : Task G) (H T : Finset V) {g : ℕ} (f : H → Fin g) (K M : ℕ) : Prop where
  sub : P.E ⊆ (G \ block G H).edgeFinset
  gap : ∀ i, ∃ c, label H T f (P.x i) = .inr (.inr c) ∧ label H T f (P.y i) = .inr (.inr c)
  localSize : ∀ c, ((P.pins ∩ cell f c) \ T).card ≤ K
  count : P.gaps.card ≤ M

omit [Fintype V] in
theorem mem_cell_core {f : H → Fin g} {x : V} {c : Fin g} (h : x ∈ cell f c) : x ∈ H := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp h; exact v.prop

theorem incident_cross {e : Sym2 V} (he : e ∈ (G \ block G H).edgeFinset) {v : V} (hv : v ∈ H) (hve : v ∈ e) :
    e ∈ (cross G H).edgeFinset := by
  induction e using Sym2.ind with | h a b =>
  obtain ⟨adj,n⟩ := (mem_edgeFinset.mp he : (G \ block G H).Adj a b)
  have ha : ¬(a ∈ H ∧ b ∈ H) := fun h ↦ n (block_adj.mpr ⟨adj,h⟩)
  apply mem_edgeFinset.mpr; change G.Adj _ _ ∧ _; refine ⟨adj,?_⟩
  rcases Sym2.mem_iff.mp hve with rfl|rfl <;> tauto

variable {J : Type*} [Fintype J]

/-- Allocate a heterogeneous family once. Charges use the underlying crossing
edge of a terminal, not the number of vertices on an exterior walk. -/
theorem spend (P : J → Task G) {X m : ℕ} (sc : Scale (Fintype.card V) H.card m X)
    (hm : (cross G H).edgeFinset.card ≤ m) (f : H → Fin g) (S : Finset V)
    (rt : ∀ c, Router (block G H) (cell f c \ S) sc.b sc.ℓ)
    (fits : ∀ j, (P j).Fits H (S ∪ hot G H sc.r) f (10*sc.B+16*X) (6*sc.B+8*X))
    (sep : Pairwise fun i j ↦ Disjoint (P i).E (P j).E) :
    ∃ D : SimpleGraph V, D ≤ block G H ∧ D.maxDegree ≤ sc.b ∧
      ∃ Z : J → G.Subgraph, (∀ j, IsPiece (Z j)) ∧
        (Pairwise fun i j ↦ Disjoint (Z i).edgeSet (Z j).edgeSet) ∧
        (⋃ j, (Z j).edgeSet) = (⋃ j, ((P j).E : Set (Sym2 V))) ∪ D.edgeSet := by
  classical
  let T := hot G H sc.r
  let R := block G H
  let U := cross G H
  let I := Σ j, (P j).gaps
  let c (z : I) := ((fits z.1).gap z.2).choose
  have cell_x (z : I) := label_virtual.mp (((fits z.1).gap z.2).choose_spec.1)
  have cell_y (z : I) := label_virtual.mp (((fits z.1).gap z.2).choose_spec.2)
  let q (z : I) : Request V J := ⟨(P z.1).x z.2,(P z.1).y z.2,cell f (c z) \ S,z.1⟩
  let pin (j : J) := T ∪ (P j).pins
  have cfg : Admissible R q pin sc.b sc.ℓ := by
    refine ⟨?_,?_,fun z _ ↦ rt _⟩
    · intro z v hv; rcases Request.mem_ends.mp hv with rfl|rfl
      · exact Finset.mem_sdiff.mpr ⟨(cell_x z).1,fun hs ↦ (cell_x z).2 (Finset.mem_union_left _ hs)⟩
      · exact Finset.mem_sdiff.mpr ⟨(cell_y z).1,fun hs ↦ (cell_y z).2 (Finset.mem_union_left _ hs)⟩
    · intro z v hv; rcases Request.mem_ends.mp hv with rfl|rfl
      · exact Finset.mem_union_right _ ((P z.1).pinned z.2).1
      · exact Finset.mem_union_right _ ((P z.1).pinned z.2).2
  have load (v : V) : (Finset.univ.filter fun i : I ↦ (q i).src = v).card +
      (Finset.univ.filter fun i : I ↦ (q i).dst = v).card ≤ U.degree v := by
    let A := Finset.univ.filter fun i : I ↦ (q i).src = v
    let B := Finset.univ.filter fun i : I ↦ (q i).dst = v
    have side {i} (h : i ∈ A ∪ B) : (q i).src = v ∨ (q i).dst = v :=
      by
      rcases Finset.mem_union.mp h with ha|hb;exact .inl ((Finset.mem_filter.mp ha).2);exact .inr ((Finset.mem_filter.mp hb).2)
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb ↦
      (P z.1).xy z.2 z.2 ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    change A.card+B.card ≤ _
    rw [←Finset.card_union_of_disjoint dis,←U.card_incidenceFinset_eq_degree]
    apply Pure184.card_by_witness _ _ (fun z ↦ (P z.1).E)
    · rintro ⟨i,u⟩ ha ⟨j,w⟩ hb ne
      by_cases eq : i = j
      · subst j; exfalso;apply ne;apply congrArg (Sigma.mk i)
        rcases side ha with a|a <;> rcases side hb with b|b
        · exact (P i).xi (a.trans b.symm)
        · exact ((P i).xy u w (a.trans b.symm)).elim
        · exact ((P i).xy w u (b.trans a.symm)).elim
        · exact (P i).yi (a.trans b.symm)
      · exact sep eq
    · intro z hz;rcases side hz with a|a
      · obtain ⟨e,he,hit⟩ := ((P z.1).incident z.2).1
        exact ⟨e,he,(U.mem_incidenceFinset ..).mpr ⟨mem_edgeFinset.mp (incident_cross ((fits z.1).sub he) (mem_cell_core (cell_x z).1) hit),a ▸ hit⟩⟩
      · obtain ⟨e,he,hit⟩ := ((P z.1).incident z.2).2
        exact ⟨e,he,(U.mem_incidenceFinset ..).mpr ⟨mem_edgeFinset.mp (incident_cross ((fits z.1).sub he) (mem_cell_core (cell_y z).1) hit),a ▸ hit⟩⟩
  have num : Fintype.card I ≤ m := by
    have cx : Fintype.card I = ∑ v, (Finset.univ.filter fun i : I ↦ (q i).src = v).card := Finset.card_eq_sum_card_fiberwise (by simp)
    have cy : Fintype.card I = ∑ v, (Finset.univ.filter fun i : I ↦ (q i).dst = v).card := Finset.card_eq_sum_card_fiberwise (by simp)
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun v _ ↦ load v)
    rw [Finset.sum_add_distrib,←cx,←cy,U.sum_degrees_eq_twice_card_edges] at bound
    exact (show Fintype.card I ≤ U.edgeFinset.card by omega).trans hm
  have low {v : V} {z : I} (hv : v = (q z).src ∨ v = (q z).dst) : U.degree v ≤ sc.r := by
    rcases hv with rfl|rfl
    · exact le_of_not_gt fun gt ↦ (cell_x z).2 (Finset.mem_union_right _ (mem_hot.mpr ⟨mem_cell_core (cell_x z).1,gt⟩))
    · exact le_of_not_gt fun gt ↦ (cell_y z).2 (Finset.mem_union_right _ (mem_hot.mpr ⟨mem_cell_core (cell_y z).1,gt⟩))
  obtain ⟨a⟩ : Nonempty (Allocation R q pin sc.ℓ sc.σ sc.r) := by
    apply allocate_of_counts (F := T.card+(10*sc.B+16*X)) (M := 6*sc.B+8*X) cfg sc.σ_pos
    · intro v; by_cases h : U.degree v ≤ sc.r
      · exact (load v).trans h
      · have a (z : I) : (q z).src ≠ v := fun eq ↦ h (low (.inl eq.symm))
        have b (z : I) : (q z).dst ≠ v := fun eq ↦ h (low (.inr eq.symm))
        simp [a,b]
    · intro i
      have incl : pin i.1 ∩ (cell f (c i) \ S) ⊆ T ∪ (((P i.1).pins ∩ cell f (c i)) \ (S ∪ T)) := by
        intro v hv; obtain ⟨hpin,hc⟩ := Finset.mem_inter.mp hv
        obtain ⟨hc,hs⟩ := Finset.mem_sdiff.mp hc
        by_cases ht : v ∈ T; exact Finset.mem_union_left _ ht
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hpin).resolve_left ht,hc⟩,fun h ↦ (Finset.mem_union.mp h).elim hs ht⟩)
      exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left ((fits i.1).localSize _) T.card))
    · intro j
      let M := (Finset.univ : Finset (P j).gaps).image (fun t ↦ (⟨j,t⟩ : I))
      have sub : (Finset.univ.filter fun z : I ↦ (q z).job = j) ⊆ M := by
        rintro ⟨j',t⟩ hz; have e : j' = j := (Finset.mem_filter.mp hz).2; subst j'; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simpa using (fits j).count))
    · exact sc.degree
    · have ub := sc.budget
      have lhs := Nat.div_le_div_right (c := sc.σ) (Nat.mul_le_mul_right sc.ℓ (Nat.mul_le_mul_left 2 num))
      have hT := hot_le G H sc.r_pos hm
      change T.card ≤ _ at hT;omega
  have hR : R ≤ G := fun _ _ h ↦ (block_adj.mp h).1
  let p (j : J) (i : (P j).gaps) := (a.path ⟨j,i⟩).mapLe hR
  have he (j) (i : (P j).gaps) : (p j i).edgeSet = (a.path ⟨j,i⟩).edgeSet := Walk.edgeSet_mapLe_eq_edgeSet ..
  have hs (j) (i : (P j).gaps) : (p j i).support = (a.path ⟨j,i⟩).support := Walk.support_mapLe_eq_support ..
  have hi (j) (i : (P j).gaps) {v : V} (hv : v ∈ interior (p j i)) : v ∈ a.interior ⟨j,i⟩ :=
    a.mem_interior.mpr ⟨hs j i ▸ hv.1,fun eq ↦ (Request.mem_ends.mp eq).elim hv.2.1 hv.2.2⟩
  choose Z good used using fun j ↦ (P j).build (p j) (fun i ↦ (a.good ⟨j,i⟩).simple.mapLe hR)
    (fun i ↦ Set.disjoint_left.mpr fun _ hv hm ↦ Finset.disjoint_left.mp (a.avoids ⟨j,i⟩) (hi j i hv) (Finset.mem_union_right _ hm))
    (fun i k hn ↦ Set.disjoint_left.mpr fun v hv hw ↦ Finset.disjoint_left.mp (a.interior_disjoint
      (i := ⟨j,i⟩) (j := ⟨j,k⟩) (fun eq ↦ hn (Sigma.mk.inj_iff.mp eq).2.eq) rfl) (hi j i hv) (List.mem_toFinset.mpr (hs j k ▸ hw.1)))
  simp_rw [he] at used
  have diff {e j} (h : e ∈ (P j).E) : e ∉ R.edgeSet := ((edgeSet_sdiff G R ▸ mem_edgeFinset.mp ((fits j).sub h)) : e ∈ G.edgeSet \ R.edgeSet).2
  refine ⟨a.spent,a.spent_le,a.maxDegree_le.trans sc.degree,Z,good,?_,?_⟩
  · intro i j hn; rw [used,used]; apply Set.disjoint_left.mpr
    intro e h h'; simp only [Set.mem_union,Set.mem_iUnion,Finset.mem_coe] at h h'
    rcases h with h|⟨u,hu⟩ <;> rcases h' with h'|⟨w,hw⟩
    · exact Finset.disjoint_left.mp (sep hn) h h'
    · exact diff h ((a.path ⟨j,w⟩).edges_subset_edgeSet hw)
    · exact diff h' ((a.path ⟨i,u⟩).edges_subset_edgeSet hu)
    · exact List.disjoint_left.mp (a.edge_disjoint (fun eq ↦ hn (congrArg Sigma.fst eq))) hu hw
  · ext e; simp only [Set.mem_iUnion,used,Set.mem_union,a.mem_spent_iff,Walk.mem_edgeSet]; constructor
    · rintro ⟨j,h|⟨i,hi⟩⟩; exact .inl ⟨j,h⟩; exact .inr ⟨⟨j,i⟩,hi⟩
    · rintro (⟨j,h⟩|⟨⟨j,i⟩,hi⟩); exact ⟨j,.inl h⟩; exact ⟨j,.inr ⟨i,hi⟩⟩

end EG184Work.Compress184
