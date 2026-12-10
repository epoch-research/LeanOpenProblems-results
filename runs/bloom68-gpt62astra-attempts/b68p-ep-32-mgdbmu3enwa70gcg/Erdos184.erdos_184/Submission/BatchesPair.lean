import Submission.LocalDefs

/-! Orient the edges meeting a target, and pack the resulting spokes in pairs.
Equal-label pairs have priority, so two mixed fans of one ordered type cannot
have the same middle. -/

open SimpleGraph
open scoped Classical
namespace Weighted184.Batches
noncomputable section
universe u
variable {V : Type u}

private def spokes (f : Fan V) : Finset (V × V) := {(f.m,f.a), (f.m,f.b)}

private structure Pairing {L : Type*} (label : V → L) (S : Finset (V × V))
    (P : Finset (Fan V)) (R : Finset (V × V)) : Prop where
  valid : ∀ f ∈ P, f.a ≠ f.b ∧ spokes f ⊆ S
  fresh : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → Disjoint (spokes f) (spokes g)
  singles : R ⊆ S
  avoid : ∀ f ∈ P, Disjoint R (spokes f)
  cover : ∀ p ∈ S, p ∈ R ∨ ∃ f ∈ P, p ∈ spokes f
  one : (R : Set (V × V)).InjOn Prod.fst
  mixed : ∀ f ∈ P, ∀ g ∈ P, label f.a ≠ label f.b → label g.a ≠ label g.b →
    f.m = g.m → label f.a = label g.a → f = g

private theorem pairing {L : Type*} (label : V → L) (S : Finset (V × V)) :
    ∃ P R, Pairing label S P R := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih =>
  let ok := fun f : Fan V => f.a ≠ f.b ∧ spokes f ⊆ S
  by_cases hex : ∃ f, ok f
  · have pick : ∃ f, ok f ∧ (label f.a = label f.b ∨ ∀ g, ok g → label g.a ≠ label g.b) := by
      by_cases hp : ∃ f, ok f ∧ label f.a = label f.b
      · obtain ⟨f,hf,hp⟩ := hp
        exact ⟨f,hf,Or.inl hp⟩
      · obtain ⟨f,hf⟩ := hex
        exact ⟨f,hf,Or.inr fun g hg h => hp ⟨g,hg,h⟩⟩
    obtain ⟨f,hf,priority⟩ := pick
    obtain ⟨P,R,H⟩ := ih (S \ spokes f) (Finset.sdiff_ssubset hf.2 (by simp [spokes]))
    have old (g) (hg : g ∈ P) : Disjoint (spokes g) (spokes f) :=
      Finset.disjoint_left.mpr fun p hp => (Finset.mem_sdiff.mp ((H.valid g hg).2 hp)).2
    have uniqueMix (g) (hg : g ∈ P) (hmix : label f.a ≠ label f.b)
        (hm : f.m = g.m) (ha : label f.a = label g.a) : False := by
      have hga : (g.m,g.a) ∈ spokes g := by simp [spokes]
      have hmem := Finset.mem_sdiff.mp ((H.valid g hg).2 hga)
      have hne : f.a ≠ g.a := fun he => hmem.2 (by simp [spokes,he,hm])
      let t : Fan V := ⟨f.a,f.m,g.a⟩
      have ht : ok t := ⟨hne, by
        have hx := hf.2 (show (f.m,f.a) ∈ spokes f by simp [spokes])
        simpa [spokes,t,hm,Finset.insert_subset_iff] using And.intro (hm ▸ hx : (g.m,f.a) ∈ S) hmem.1⟩
      exact (priority.resolve_left hmix t ht) ha
    refine ⟨insert f P,R,?_⟩
    constructor
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hf
      · exact ⟨(H.valid g hg).1, (H.valid g hg).2.trans Finset.sdiff_subset⟩
    · intro g hg t ht hne
      rcases Finset.mem_insert.mp hg with eg | hg
      · subst g
        exact (old _ ((Finset.mem_insert.mp ht).resolve_left (Ne.symm hne))).symm
      · rcases Finset.mem_insert.mp ht with et | ht
        · subst t; exact old _ hg
        · exact H.fresh _ hg _ ht hne
    · exact H.singles.trans Finset.sdiff_subset
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Finset.disjoint_left.mpr fun p hp => (Finset.mem_sdiff.mp (H.singles hp)).2
      · exact H.avoid _ hg
    · intro p hp
      by_cases hpf : p ∈ spokes f
      · exact Or.inr ⟨f,Finset.mem_insert_self ..,hpf⟩
      · rcases H.cover p (Finset.mem_sdiff.mpr ⟨hp,hpf⟩) with hr | ⟨g,hg,hpg⟩
        · exact Or.inl hr
        · exact Or.inr ⟨g,Finset.mem_insert_of_mem hg,hpg⟩
    · exact H.one
    · intro g hg t ht hgm htm hm ha
      rcases Finset.mem_insert.mp hg with eg | hg
      · subst g
        rcases Finset.mem_insert.mp ht with et | ht
        · exact et.symm
        · exact (uniqueMix _ ht hgm hm ha).elim
      · rcases Finset.mem_insert.mp ht with et | ht
        · subst t; exact (uniqueMix _ hg htm hm.symm ha.symm).elim
        · exact H.mixed _ hg _ ht hgm htm hm ha
  · refine ⟨∅,S,?_⟩
    constructor <;> try simp
    rintro ⟨m,a⟩ hma ⟨n,b⟩ hnb (rfl : m = n)
    by_contra h
    have hab : a ≠ b := fun he => h (he ▸ rfl)
    exact hex ⟨⟨a,m,b⟩,hab,by simpa [spokes,Finset.insert_subset_iff] using And.intro hma hnb⟩

private def edge (p : V × V) : Sym2 V := s(p.1,p.2)

private theorem image_spokes (f : Fan V) : (spokes f).image edge = f.edges := by
  simp [spokes,edge,Fan.edges,Sym2.eq_swap (a := f.m) (b := f.a)]

variable [Fintype V] {F : SimpleGraph V} {T : Finset V} {parts : Finset (Finset V)}

private theorem owners (F : SimpleGraph V) (T : Finset V) : ∃ S : Finset (V × V),
    (∀ p ∈ S, p.2 ∈ T ∧ F.Adj p.1 p.2) ∧ (S : Set (V × V)).InjOn edge ∧
    ∀ x ∈ T, ∀ y, F.Adj x y → ∃ p ∈ S, edge p = s(x,y) := by
  classical
  let r := Fintype.equivFin V
  let S := Finset.univ.filter fun p : V × V => p.2 ∈ T ∧ F.Adj p.1 p.2 ∧
    (p.1 ∈ T → r p.2 ≤ r p.1)
  have mem (p) : p ∈ S ↔ p.2 ∈ T ∧ F.Adj p.1 p.2 ∧ (p.1 ∈ T → r p.2 ≤ r p.1) := by simp [S]
  refine ⟨S,fun p hp => ⟨((mem p).mp hp).1, ((mem p).mp hp).2.1⟩,?_,?_⟩
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · have h₁ := (mem _).mp hab
      have h₂ := (mem _).mp hcd
      have eq := r.injective (le_antisymm (h₁.2.2 h₂.1) (h₂.2.2 h₁.1))
      exact Prod.ext eq.symm eq
  · intro x hx y hxy
    by_cases hp : y ∈ T → r x ≤ r y
    · exact ⟨(y,x),(mem _).mpr ⟨hx,hxy.symm,hp⟩,Sym2.eq_swap⟩
    · push Not at hp
      exact ⟨(x,y),(mem _).mpr ⟨hp.1,hxy,fun _ => hp.2.le⟩,rfl⟩

/-- Unbatched fans and the unpaired edges. Labels are chosen only for targets. -/
structure Stock (F : SimpleGraph V) (T : Finset V) (parts : Finset (Finset V))
    (P : Finset (Fan V)) (R : Finset (Sym2 V)) (label : V → Finset V) : Prop where
  labels : ∀ x ∈ T, label x ∈ parts ∧ x ∈ label x
  ends : ∀ f ∈ P, f.a ∈ T ∧ f.b ∈ T
  adj : ∀ f ∈ P, F.Adj f.a f.m ∧ F.Adj f.m f.b ∧ f.a ≠ f.b
  fresh : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → Disjoint f.edges g.edges
  singles : R ⊆ F.edgeFinset
  avoid : ∀ f ∈ P, Disjoint R f.edges
  cover : ∀ x ∈ T, ∀ y, F.Adj x y → s(x,y) ∈ R ∨ ∃ f ∈ P, s(x,y) ∈ f.edges
  few : R.card ≤ Fintype.card V
  mixed : ∀ f ∈ P, ∀ g ∈ P, label f.a ≠ label f.b → label g.a ≠ label g.b →
    f.m = g.m → label f.a = label g.a → f = g

theorem stock (F : SimpleGraph V) (T : Finset V) (parts : Finset (Finset V))
    (hc : ∀ x ∈ T, ∃ C ∈ parts, x ∈ C) : ∃ P R label, Stock F T parts P R label := by
  classical
  let label (x : V) := if h : x ∈ T then (hc x h).choose else ∅
  obtain ⟨S,hs,hinj,hcover⟩ := owners F T
  obtain ⟨P,R,H⟩ := pairing label S
  have dis {s t : Finset (V × V)} (hs : s ⊆ S) (ht : t ⊆ S) (h : Disjoint s t) :
      Disjoint (s.image edge) (t.image edge) := by
    apply Finset.disjoint_left.mpr
    intro e hes het
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hes
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp het
    exact Finset.disjoint_left.mp h hp (hinj (ht hq) (hs hp) he ▸ hq)
  have ports (f) (hf : f ∈ P) := And.intro
    (hs _ ((H.valid f hf).2 (show (f.m,f.a) ∈ spokes f by simp [spokes])))
    (hs _ ((H.valid f hf).2 (show (f.m,f.b) ∈ spokes f by simp [spokes])))
  refine ⟨P,R.image edge,label,?_⟩
  constructor
  · intro x hx
    simpa [label,hx] using (hc x hx).choose_spec
  · exact fun f hf => ⟨(ports f hf).1.1,(ports f hf).2.1⟩
  · exact fun f hf => ⟨(ports f hf).1.2.symm,(ports f hf).2.2,(H.valid f hf).1⟩
  · intro f hf g hg hne
    simpa only [image_spokes] using dis (H.valid f hf).2 (H.valid g hg).2 (H.fresh f hf g hg hne)
  · intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    exact F.mem_edgeFinset.mpr ((hs p (H.singles hp)).2)
  · intro f hf
    simpa only [image_spokes] using dis H.singles (H.valid f hf).2 (H.avoid f hf)
  · intro x hx y hxy
    obtain ⟨p,hp,he⟩ := hcover x hx y hxy
    rw [← he]
    rcases H.cover p hp with hr | ⟨f,hf,hpf⟩
    · exact Or.inl (Finset.mem_image_of_mem _ hr)
    · exact Or.inr ⟨f,hf,image_spokes f ▸ Finset.mem_image_of_mem _ hpf⟩
  · refine Finset.card_image_le.trans ?_
    simpa only [Finset.card_univ] using Finset.card_le_card_of_injOn Prod.fst
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) H.one
  · exact H.mixed

end
end Weighted184.Batches
