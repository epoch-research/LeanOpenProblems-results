import Submission.HN.ResearchDense4.AngularSector


namespace HN4.Chart
open Set Filter Angular
open scoped Topology
noncomputable section
variable (C : Chart)

set_option maxHeartbeats 800000 in

theorem only_of_complementary {p : Plane} (hp : (C.L p).card=4) (all : C.AllContact p)
    {D E : Finset Label} (hD : D ∈ C.centralFamily p) (hE : E ∈ C.centralFamily p) (hDE : Disjoint D E) :
    ∀ g ∈ C.centralFamily p, g=D ∨ g=E := by
  have hD₂ := C.central_card hD; have hE₂ := C.central_card hE
  have h4 := Finset.card_union_of_disjoint hDE
  have hT : C.L p=D∪E := (Finset.eq_of_subset_of_card_le (Finset.union_subset hD.1 hE.1) (by omega)).symm
  intro g hg
  have hg₂ := C.central_card hg
  by_contra! hn
  obtain ⟨c,hcg,hcD⟩ := Finset.not_subset.mp (fun h : g ⊆ D => hn.1 (Finset.eq_of_subset_of_card_le h (by omega)))
  obtain ⟨a,hag,haE⟩ := Finset.not_subset.mp (fun h : g ⊆ E => hn.2 (Finset.eq_of_subset_of_card_le h (by omega)))
  have hcE : c ∈ E := (Finset.mem_union.mp (hT ▸ hg.1 hcg : c ∈ D∪E)).resolve_left hcD
  have haD : a ∈ D := (Finset.mem_union.mp (hT ▸ hg.1 hag : a ∈ D∪E)).resolve_right haE
  have hac : a ≠ c := fun he => hcD (he ▸ haD)
  have eg : {a,c}=g := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hag,hcg]) (by rw [hg₂,Finset.card_pair hac])
  obtain ⟨b,_,eqD⟩ := angular_pair_at_name hD₂ haD
  obtain ⟨d,_,eqE⟩ := angular_pair_at_name hE₂ hcE
  obtain ⟨u,_,hu⟩ := hD.2; obtain ⟨v,_,hv⟩ := hE.2
  have H := hT.trans (congrArg₂ (· ∪ ·) eqD eqE)
  have H' := H.trans (Finset.union_comm ..)
  have P := (hu.trans eqD).subset; have Q := (hv.trans eqE).subset
  obtain ⟨σ,hσ,hr⟩ := C.complementary_open_rays H P Q all c (by simp)
  obtain ⟨τ,hτ,hr'⟩ := C.complementary_open_rays H' Q P all a (by simp)
  exact C.no_germ_of_family (eg ▸ hg) (C.mixed_germ_of_rays H P Q hac hσ hτ hr hr')


theorem nonsafe_no_complementary {p : Plane} (hp : (C.L p).card=4) (all : C.AllContact p) :
    ∀ D ∈ C.centralFamily p, ∀ E ∈ C.centralFamily p, ¬Disjoint D E := fun _ hD _ hE hDE =>
  C.no_complementary_only hp hD hE hDE (C.only_of_complementary hp all hD hE hDE)


theorem nonsafe_fourfold_family {p : Plane} (hp : (C.L p).card=4) (all : C.AllContact p) :
    ∃ a b c : Label, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (C.centralFamily p={{a,b},{a,c}} ∨ C.centralFamily p={{a,b},{a,c},{b,c}}) :=
  C.intersecting_family_cases hp (C.nonsafe_no_complementary hp all)
end
end HN4.Chart
