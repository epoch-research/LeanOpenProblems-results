import Submission.HN.ResearchDense4.AngularSum
import Submission.HN.ResearchDense4.CrossingGraph


namespace HN4.Chart
open Set Filter Angular
open scoped Topology
noncomputable section
variable (C : Chart)

lemma angular_pair_at_name {d : Finset Label} (hd : d.card=2) {a} (ha : a ∈ d) :
    ∃ b, a ≠ b ∧ d={a,b} := by
  obtain ⟨x,y,h,rfl⟩ := Finset.card_eq_two.mp hd
  rcases Finset.mem_insert.mp ha with rfl | h'
  · exact ⟨y,h,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp h'; exact ⟨x,h.symm,Finset.pair_comm ..⟩

theorem no_germ_of_family {p : Plane} {a b : Label} (h : {a,b} ∈ C.centralFamily p) :
    ¬ C.ExactDoubleGerm p a b := by
  obtain ⟨u,_,hu⟩ := h.2
  exact C.not_exactDoubleGerm_of_rim_patch (Circle.norm_coe u) hu.subset


theorem intersecting_family_cases {p : Plane} (hp : (C.L p).card=4)
    (H : ∀ d ∈ C.centralFamily p, ∀ f ∈ C.centralFamily p, ¬Disjoint d f) :
    ∃ a b c : Label, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (C.centralFamily p = {{a,b},{a,c}} ∨ C.centralFamily p = {{a,b},{a,c},{b,c}}) := by
  obtain ⟨d,hd⟩ := C.centralFamily_nonempty hp
  have notSingle := C.not_single_pair_fourfold hp d
  have other : ∃ f ∈ C.centralFamily p, f ≠ d := by
    by_contra! h; exact notSingle (Set.eq_singleton_iff_unique_mem.mpr ⟨hd,h⟩)
  obtain ⟨f,hf,hne⟩ := other
  obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp (H d hd f hf)
  obtain ⟨b,hab,rfl⟩ := angular_pair_at_name (C.central_card hd) ha
  obtain ⟨c,hac,rfl⟩ := angular_pair_at_name (C.central_card hf) ha'
  have hbc : b ≠ c := by rintro rfl; exact hne rfl
  have haT : a ∈ C.L p := hd.1 (by simp)
  have hbT : b ∈ C.L p := hd.1 (by simp)
  have hcT : c ∈ C.L p := hf.1 (by simp)
  obtain ⟨i,_,t,ht,hi,tna,hedge⟩ := C.exists_exactDoubleGerm_across_cut p {a} ⟨a,haT,rfl⟩ ⟨b,hbT,hab.symm⟩
  change i=a at hi; subst i
  change t≠a at tna
  have htb : t ≠ b := fun h => C.no_germ_of_family hd (h ▸ hedge)
  have htc : t ≠ c := fun h => C.no_germ_of_family hf (h ▸ hedge)
  have L : C.L p = {a,b,c,t} := Eq.symm <| Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,haT,hbT,hcT,ht]) (by rw [hp]; simp [hab,hac,hbc,tna.symm,htb.symm,htc.symm])
  have cover (g) (hg : g ∈ C.centralFamily p) : g={a,b} ∨ g={a,c} ∨ g={b,c} := by
    by_cases ag : a ∈ g
    · obtain ⟨j,haj,rfl⟩ := angular_pair_at_name (C.central_card hg) ag
      have hj := hg.1 (show j ∈ ({a,j}:Finset Label) by simp)
      simp only [L,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact (haj rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (C.no_germ_of_family hg hedge).elim
    · obtain ⟨i,hi,hg'⟩ := Finset.not_disjoint_iff.mp (H _ hd _ hg)
      obtain ⟨j,hj,hg''⟩ := Finset.not_disjoint_iff.mp (H _ hf _ hg)
      have bg : b ∈ g := by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (ag hg').elim
        · exact Finset.mem_singleton.mp hi ▸ hg'
      have cg : c ∈ g := by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (ag hg'').elim
        · exact Finset.mem_singleton.mp hj ▸ hg''
      exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff,bg,cg]) (by rw [C.central_card hg,Finset.card_pair hbc])).symm)
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  by_cases third : ({b,c}:Finset Label) ∈ C.centralFamily p
  · right; ext g; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact ⟨cover g,fun h => h.elim (fun e => e ▸ hd) fun hh => hh.elim (fun e => e ▸ hf) (fun e => e ▸ third)⟩
  · left; ext g; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro hg; rcases cover g hg with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (third (h ▸ hg)).elim
    · rintro (rfl|rfl) <;> assumption


theorem fourfold_family_cases {p : Plane} (hp : (C.L p).card=4) :
    (∃ d ∈ C.centralFamily p, ∃ f ∈ C.centralFamily p, Disjoint d f ∧
       d ∪ f=C.L p ∧ ∃ g ∈ C.centralFamily p, g≠d ∧ g≠f) ∨
    ∃ a b c : Label, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (C.centralFamily p={{a,b},{a,c}} ∨ C.centralFamily p={{a,b},{a,c},{b,c}}) := by
  by_cases h : ∃ d ∈ C.centralFamily p, ∃ f ∈ C.centralFamily p, Disjoint d f
  · obtain ⟨d,hd,f,hf,hdf⟩ := h
    have h4 := Finset.card_union_of_disjoint hdf; rw [C.central_card hd,C.central_card hf] at h4
    refine Or.inl ⟨d,hd,f,hf,hdf,Finset.eq_of_subset_of_card_le (Finset.union_subset hd.1 hf.1) (by omega),?_⟩
    by_contra! h'
    exact C.no_complementary_only hp hd hf hdf (fun g hg => or_iff_not_imp_left.mpr (h' g hg))
  · push Not at h; exact Or.inr (C.intersecting_family_cases hp h)
end
end HN4.Chart
