import Submission.Proof.WindowMovieSplit

/-! Global rational-function names and their meeting tickets. A different
polynomial presentation is allowed in either physical role. -/
namespace Research104.WindowMovie
noncomputable section
open Finset VerticalCut MesoPack FiberSweep MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
variable {T : Table} {D : ℕ} (C : Chart T D)
abbrev Name := ↥(names C T.sites)

theorem name_count : Fintype.card (Name C)≤2*T.pins.card := by
  have h (j : Fin 2) : (T.sites.image (fun h ↦ name (C.atG j h))).card≤T.pins.card := by
    have h := (card_image_le (s := pinsAt T j.castSucc) (f := name ∘ C.graph j)).trans (pin_bound T j.castSucc)
    simpa only [pinsAt,image_image,Function.comp_def,Chart.atG] using h
  rw [Fintype.card_coe]; exact (card_union_le ..).trans (by linarith only [h 0,h 1])

def named (z : T.sites) (j : Fin 2) : Name C := by
  refine ⟨name (C.atG j z.val),?_⟩; fin_cases j
  · exact mem_union_left _ (mem_image_of_mem _ z.property)
  · exact mem_union_right _ (mem_image_of_mem _ z.property)

theorem exists_rep (u : Name C) : ∃ f : Graph,name f=u.val ∧ bounded f D ∧ f.den≠0 := by
  have hd (j : Fin 2) (z) (hz : z∈T.sites) : (C.atG j z).den≠0 := fun eq ↦ C.definedAt z hz j (by change (C.atG j z).den.eval _=0; simp [eq])
  rcases mem_union.mp u.property with h|h <;> obtain ⟨z,hz,e⟩ := mem_image.mp h
  · exact ⟨_,e,C.degree ..,hd 0 z hz⟩
  · exact ⟨_,e,C.degree ..,hd 1 z hz⟩

def rep (u : Name C) := (exists_rep C u).choose
theorem rep_spec (u : Name C) : name (rep C u)=u.val ∧ bounded (rep C u) D ∧ (rep C u).den≠0 := (exists_rep C u).choose_spec

theorem rep_dist (i j : Name C) (ne : i≠j) : (rep C i).Distinct (rep C j) := fun eq ↦ ne (Subtype.ext (((rep_spec C i).1.symm.trans ((RatFunc.mk_eq_mk (rep_spec C i).2.2 (rep_spec C j).2.2).mpr eq)).trans (rep_spec C j).1))

theorem tickets_exist : ∃ H : Name C × Name C → Finset ℂ, (∀ e,(H e).card≤2*D) ∧ ∀ i j x,i≠j → (rep C i).Hit (rep C j) x → x∈H (i,j) := by
  have ex (e : Name C × Name C) : ∃ E : Finset ℂ,E.card≤2*D ∧ ∀ x,e.1≠e.2 → (rep C e.1).Hit (rep C e.2) x → x∈E := by
    by_cases eq : e.1=e.2
    · exact ⟨∅,Nat.zero_le _,fun _ n ↦ (n eq).elim⟩
    · obtain ⟨E,sz,read⟩ := meeting_pool (rep_dist C _ _ eq) (rep_spec C _).2.1 (rep_spec C _).2.1; exact ⟨E,sz,fun x _ ↦ read x⟩
  choose H cap hits using ex; exact ⟨H,cap,fun i j ↦ hits (i,j)⟩

theorem agree {f g : Graph} (same : name f=name g) {x : ℂ} (nf : f.den.eval x≠0) (ng : g.den.eval x≠0) : f.val x=g.val x := by
  have cross := (RatFunc.mk_eq_mk (show f.den≠0 from fun e ↦ nf (by simp [e])) (show g.den≠0 from fun e ↦ ng (by simp [e]))).mp same
  exact (div_eq_div_iff nf ng).mpr (by simpa using congrArg (Polynomial.eval x) cross)

theorem transport_contained {q : PP} (ir : Irreducible q) (inf : Set.Infinite {x : ℂ | eval (xy x) q=0}) {p : VerticalCut.P4} {f g : FiberSweep.Graph}
    (cf : containedOver q p f) (nf : f.den≠0) (ng : g.den≠0) (same : name f=name g) (bd : bounded g D) : containedOver q p g := by
  by_contra bad
  let poles := f.den.roots.toFinset ∪ g.den.roots.toFinset
  obtain ⟨X,hX,size⟩ := (inf.sdiff poles.finite_toSet).exists_subset_card_eq (2*q.totalDegree*((2*D+1)*p.totalDegree)+1)
  have h := trace_hits q ir p g bd bad X (by
    intro x hx; have ok := hX hx
    have pf : f.den.eval x≠0 := fun e ↦ ok.2 (mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nf).mpr e)))
    have pg : g.den.eval x≠0 := fun e ↦ ok.2 (mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ng).mpr e)))
    exact ⟨ok.1,pg,agree same pf pg ▸ cf x ok.1 pf⟩)
  omega
end
end Research104.WindowMovie
