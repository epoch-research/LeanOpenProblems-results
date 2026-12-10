import Submission.LiftBuckets
import Submission.LiftOne

/-! # Lifting through a disjoint family of private buckets

Expand one private vertex at a time. Paths already spliced into a piece
are fixed by every subsequent expansion. Thus the one-vertex splice proves
simplicity of the *whole* final cycle, and the requests at each stage can
still be charged to original incident edges (not to earlier connector paths).
-/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- A precise footprint: no reserved edges and no edges between different buckets. -/
def Borrowed (pool : Edges V) (B : Finset (Finset V)) (U : Edges V) : Prop :=
  ∀ e ∈ U, e ∈ pool ∧ ∃ Q ∈ B, Internal Q e

private theorem project_no_inner {C Q : Finset V} {A : Edges V} {p : V}
    (hq : Q ⊆ C) (noInner : ∀ e ∈ A, ¬ Internal C e) :
    ∀ e ∈ project (squash Q p) A, ¬ Internal C e := by
  intro e he h; obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  apply noInner _ hd; intro x hx; by_cases hQ : x ∈ Q
  · exact hq hQ
  · have hm := h (squash Q p x) (Sym2.mem_map.mpr ⟨x,hx,rfl⟩); simpa [hQ] using hm

private theorem project_incident {x p : V} (hx : x ≠ p) (Q : Finset V) (A : Edges V) :
    (incident (project (squash Q p) A) x).card ≤ (incident A x).card := by
  apply (card_le_card _).trans (card_image_le (f := Sym2.map (squash Q p)) (s := incident A x))
  intro e he; obtain ⟨hd,hm⟩ := mem_filter.mp he
  obtain ⟨d,hA,rfl⟩ := mem_image.mp hd; obtain ⟨v,hv,he⟩ := Sym2.mem_map.mp hm
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hA,(squash_eq_out hx he).1 ▸ hv⟩)

/-- **Indexed contraction/lift.** Each part retains its identity, its kind,
and precisely its original retained edges. `A` is the retained exterior;
we need finite injectivity only on this set. `pool` need not itself be
induced or disjoint from `A`. -/
theorem lift_indexed (B : Finset (Finset V)) {C : Finset V} {A pool : Edges V} {D : ℕ}
    {I : Finset ℕ} {F : ℕ → Edges V} (hd : (B : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ Q ∈ B, Q.Nonempty) (sub : ∀ Q ∈ B, Q ⊆ C) (route : ∀ Q ∈ B, Router pool Q D)
    (noInner : ∀ e ∈ A, ¬ Internal C e) (inj : Set.InjOn (Sym2.map (collapse B)) A)
    (deg : ∀ Q ∈ B, ∀ x ∈ Q, (incident A x).card ≤ D) (parts : Pieces I F (project (collapse B) A)) :
    ∃ U : Edges V, Borrowed pool B U ∧ ∃ G, Pieces I G (A ∪ U) ∧ Tracks I (collapse B) A F G := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨∅,by simp [Borrowed],F,by simpa using parts,⟨?_,by simp⟩⟩
    simp
  | @insert Q B hnew ih =>
    have qin : Q ∈ insert Q B := mem_insert_self ..
    let p := rep Q (hne Q qin)
    have hp : p ∈ Q := rep_mem _
    let f := squash Q p
    let A' := project f A
    have split : collapse (insert Q B) = collapse B ∘ f := collapse_insert _ hnew hd
    have mp (e : Sym2 V) : Sym2.map (collapse (insert Q B)) e = Sym2.map (collapse B) (Sym2.map f e) := by
      rw [split,Sym2.map_map]
    have him : project (collapse (insert Q B)) A = project (collapse B) A' := by rw [split,← project_comp]
    have sep {R} (hR : R ∈ B) : Disjoint Q R :=
      hd qin (mem_insert_of_mem hR) (fun he => hnew (he ▸ hR))
    have inj₁ : Set.InjOn (Sym2.map f) A := by
      intro e he d hd h; exact inj he hd (by rw [mp,mp,h])
    have inj₂ : Set.InjOn (Sym2.map (collapse B)) A' := by
      intro e he d hd h; obtain ⟨e',ha,rfl⟩ := mem_image.mp he; obtain ⟨d',hb,rfl⟩ := mem_image.mp hd
      exact congrArg _ (inj ha hb (by rwa [mp,mp]))
    have no' : ∀ e ∈ A', ¬ Internal C e := project_no_inner (sub _ qin) noInner
    have deg' (R) (hr : R ∈ B) (x) (hx : x ∈ R) : (incident A' x).card ≤ D :=
      (project_incident (x := x) (p := p) (fun he => disjoint_left.mp (sep hr) hp ((congrArg (· ∈ R) he).mp hx)) Q A).trans (deg _ (mem_insert_of_mem hr) _ hx)
    obtain ⟨U,hU,H,hH,tH⟩ := ih (hd.subset (by simp)) (fun R hr => hne R (mem_insert_of_mem hr))
      (fun R hr => sub R (mem_insert_of_mem hr)) (fun R hr => route R (mem_insert_of_mem hr))
      no' inj₂ deg' (him ▸ parts)
    have miss {e} (he : e ∈ U) {x} (hx : x ∈ e) : x ∉ Q := by
      obtain ⟨_,R,hR,h⟩ := hU e he; exact fun hq => disjoint_left.mp (sep hR) hq (h x hx)
    have ufix {e} (he : e ∈ U) : Sym2.map f e = e := by
      calc Sym2.map f e = Sym2.map id e := Sym2.map_congr fun _ hx => squash_out (miss he hx)
           _ = e := by simp
    have Ufix : project f U = U := (image_congr (g := id) (fun _ hi => ufix hi)).trans image_id
    have noHit {e d} (he : e ∈ A) (hd : d ∈ U) : Sym2.map f e ≠ d := by
      obtain ⟨_,R,hR,hin⟩ := hU d hd
      exact fun eq => no' _ (mem_image_of_mem _ he) (eq ▸ hin.mono (sub _ (mem_insert_of_mem hR)))
    have inj' : Set.InjOn (Sym2.map f) (↑(A ∪ U) : Set (Sym2 V)) := by
      intro e he d hd h
      rcases mem_union.mp he with ha | hu <;> rcases mem_union.mp hd with hb | hv
      · exact inj₁ ha hb h
      · exact False.elim (noHit ha hv (h.trans (ufix hv)))
      · exact False.elim (noHit hb hu (h.symm.trans (ufix hu)))
      · exact (ufix hu).symm.trans (h.trans (ufix hv))
    have noQ : ∀ e ∈ A ∪ U, ¬ Internal Q e := by
      intro e he h; rcases mem_union.mp he with ha | hu
      · exact noInner _ ha (h.mono (sub _ qin))
      · induction e using Sym2.ind with | _ x y => exact miss hu (Sym2.mem_mk_left x y) (internal_mk.mp h).1
    have bound (x) (hx : x ∈ Q) : (incident (A ∪ U) x).card ≤ D := by
      apply (card_le_card _).trans (deg Q qin x hx)
      intro e he; obtain ⟨hm,hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_union.mp hm).resolve_right (fun hu => miss hu hv hx),hv⟩
    obtain ⟨T,hT,G,hG,tG⟩ := lift_one hp noQ inj' (route Q qin) bound
      (show Pieces I H (project f (A ∪ U)) by rwa [project_union,Ufix])
    refine ⟨U ∪ T,?_,G,by rwa [← union_assoc],⟨?_,?_⟩⟩
    · intro e he; rcases mem_union.mp he with hu | ht
      · obtain ⟨h,R,hR,hin⟩ := hU e hu; exact ⟨h,R,mem_insert_of_mem hR,hin⟩
      · obtain ⟨h,hin⟩ := hT e ht; exact ⟨h,Q,qin,hin⟩
    · intro i hi e he; rw [mp]; exact (tG.kept i hi e (mem_union_left _ he)).trans
        (tH.kept i hi _ (mem_image_of_mem _ he))
    · exact fun i hi hs => tG.singles i hi (tH.singles i hi hs)

/-- A budget form, still certifying the entire borrowed footprint. -/
theorem lift_parts (B : Finset (Finset V)) {C : Finset V} {A pool : Edges V} {D : ℕ} {k : ℝ}
    (hd : (B : Set (Finset V)).PairwiseDisjoint id) (hne : ∀ Q ∈ B, Q.Nonempty)
    (sub : ∀ Q ∈ B, Q ⊆ C) (route : ∀ Q ∈ B, Router pool Q D)
    (noInner : ∀ e ∈ A, ¬ Internal C e) (inj : Set.InjOn (Sym2.map (collapse B)) A)
    (deg : ∀ Q ∈ B, ∀ x ∈ Q, (incident A x).card ≤ D) (parts : Parts (project (collapse B) A) k) :
    ∃ U : Edges V, Borrowed pool B U ∧ Parts (A ∪ U) k := by
  obtain ⟨I,F,hF,hk⟩ := pieces_of_parts parts
  obtain ⟨U,hU,G,hG,_⟩ := lift_indexed B hd hne sub route noInner inj deg hF
  obtain ⟨T,gt,dt,ht,ct⟩ := hG.parts
  exact ⟨U,hU,T,gt,dt,ht,ct.trans hk⟩

end
end EG.Lift
