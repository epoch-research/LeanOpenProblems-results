import Submission.EGOuterBase

/-! # Disjoint two-paths of the far layer

A path is indexed by its center in `X` and its two ordered terminals in `Y`.
Outside the marks of a maximum family, each unmarked center has at most one
unmarked neighbor. This bounds the number of *edges*, not just centers,
remaining outside the marks.
-/
namespace EG.Outer.Far
open Thin Finset
variable {V : Type*} [DecidableEq V]

abbrev Path (V : Type*) := V × V × V

structure Family (P : Finset (Path V)) (F : Edges V) (X Y : Finset V) : Prop where
  center_mem : ∀ p ∈ P, p.1 ∈ X
  end_mem : ∀ p ∈ P, ∀ e, endpoint p.2 e ∈ Y
  edge_mem : ∀ p ∈ P, ∀ e, s(p.1, endpoint p.2 e) ∈ F
  centers : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q
  ends : ∀ p ∈ P, ∀ q ∈ P, ∀ a b, endpoint p.2 a = endpoint q.2 b → p = q ∧ a = b

def pathMarks (P : Finset (Path V)) : Finset V := P.biUnion fun p ↦ {p.1, p.2.1, p.2.2}

private theorem center_mark {P : Finset (Path V)} {p : Path V} (hp : p ∈ P) : p.1 ∈ pathMarks P :=
  mem_biUnion.mpr ⟨p,hp,by simp⟩

private theorem end_mark {P : Finset (Path V)} {p : Path V} (hp : p ∈ P) (e : Bool) :
    endpoint p.2 e ∈ pathMarks P := mem_biUnion.mpr ⟨p,hp,by cases e <;> simp [endpoint]⟩

theorem pathMarks_card (P : Finset (Path V)) : (pathMarks P).card ≤ 3*P.card := calc
  _ ≤ ∑ p ∈ P, ({p.1,p.2.1,p.2.2} : Finset V).card := card_biUnion_le
  _ ≤ ∑ _p ∈ P, 3 := sum_le_sum fun _ _ ↦ card_le_three
  _ = _ := by simp [mul_comm]

theorem pathMarks_sub {P : Finset (Path V)} {F : Edges V} {X Y S : Finset V}
    (fam : Family P F X Y) (hX : X ⊆ S) (hY : Y ⊆ S) : pathMarks P ⊆ S := by
  intro v hv
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact hX (fam.center_mem p hp)
  · exact hY (fam.end_mem p hp false)
  · exact hY (fam.end_mem p hp true)

private theorem extend {P : Finset (Path V)} {F : Edges V} {X Y : Finset V}
    (fam : Family P F X Y) (p : Path V) (hc : p.1 ∈ X\pathMarks P)
    (ht : ∀ e, endpoint p.2 e ∈ Y\pathMarks P)
    (he : ∀ e, s(p.1,endpoint p.2 e) ∈ F) (hinj : Function.Injective (endpoint p.2)) :
    Family (insert p P) F X Y := by
  constructor
  · intro q hq; rcases mem_insert.mp hq with rfl|hq
    · exact (mem_sdiff.mp hc).1
    · exact fam.center_mem _ hq
  · intro q hq e; rcases mem_insert.mp hq with rfl|hq
    · exact (mem_sdiff.mp (ht e)).1
    · exact fam.end_mem _ hq _
  · intro q hq e; rcases mem_insert.mp hq with rfl|hq
    · exact he _
    · exact fam.edge_mem _ hq _
  · intro q hq r hr eqn
    rcases mem_insert.mp hq with eq|hq₀ <;> rcases mem_insert.mp hr with eq'|hr₀
    · exact eq.trans eq'.symm
    · subst q; exact ((mem_sdiff.mp hc).2 (eqn ▸ center_mark hr₀)).elim
    · subst r; exact ((mem_sdiff.mp hc).2 (eqn ▸ center_mark hq₀)).elim
    · exact fam.centers _ hq₀ _ hr₀ eqn
  · intro q hq r hr a b eqn
    rcases mem_insert.mp hq with eq|hq₀ <;> rcases mem_insert.mp hr with eq'|hr₀
    · subst q; subst r; exact ⟨rfl,hinj eqn⟩
    · subst q; exact ((mem_sdiff.mp (ht a)).2 (eqn ▸ end_mark hr₀ b)).elim
    · subst r; exact ((mem_sdiff.mp (ht b)).2 (eqn ▸ end_mark hq₀ a)).elim
    · exact fam.ends _ hq₀ _ hr₀ _ _ eqn

/-- Maximality rules out a two-path of fresh vertices. -/
theorem maximal_family (F : Edges V) (X Y : Finset V) :
    ∃ P : Finset (Path V), Family P F X Y ∧
      ∀ x ∈ X\pathMarks P, (nbr F (Y\pathMarks P) x).card ≤ 1 := by
  classical
  let A := (X ×ˢ (Y ×ˢ Y)).powerset.filter fun P ↦ Family P F X Y
  have h0 : ∅ ∈ A := mem_filter.mpr ⟨by simp, ⟨by simp,by simp,by simp,by simp,by simp⟩⟩
  obtain ⟨P,hP,best⟩ := A.exists_max_image Finset.card ⟨∅,h0⟩
  obtain ⟨hsub,fam⟩ := mem_filter.mp hP
  refine ⟨P,fam,?_⟩
  intro x hx
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hab
  obtain ⟨ha,hea⟩ := mem_nbr.mp ha
  obtain ⟨hb,heb⟩ := mem_nbr.mp hb
  let p : Path V := (x,a,b)
  have ht (e : Bool) : endpoint p.2 e ∈ Y\pathMarks P := by cases e <;> first | exact ha | exact hb
  have ins : Family (insert p P) F X Y := extend fam p hx ht (by
    intro e; cases e <;> first | exact hea | exact heb) (by
    intro e f hh; cases e <;> cases f <;> simp_all [endpoint,p,Ne.symm hab])
  have hp : p ∈ X ×ˢ (Y ×ˢ Y) := mem_product.mpr ⟨(mem_sdiff.mp hx).1,
    mem_product.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩⟩
  have more : insert p P ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp (mem_powerset.mp hsub)),ins⟩
  have pn : p ∉ P := fun hh ↦ (mem_sdiff.mp hx).2 (center_mark hh)
  simpa [pn] using best _ more

/-- Cover the residual interior by stars, each with an unmarked `X` center
and at most one unmarked `Y` neighbor. -/
theorem stop_count (F : Edges V) (S X Y T : Finset V) (across : Across F X Y)
    (alone : ∀ x ∈ X\T, (nbr F (Y\T) x).card ≤ 1) : (inside F (S\T)).card ≤ X.card := by
  have sub : inside F (S\T) ⊆ (X\T).biUnion (fun x ↦ cross F {x} (Y\T)) := by
    apply edge_sub; intro x y h
    obtain ⟨he,hx,hy⟩ := mem_inside.mp h
    rcases across x y he with ⟨ix,iy⟩|⟨ix,iy⟩
    · exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨ix,(mem_sdiff.mp hx).2⟩,
        mem_cross.mpr ⟨he,Or.inl ⟨mem_singleton_self _,mem_sdiff.mpr ⟨iy,(mem_sdiff.mp hy).2⟩⟩⟩⟩
    · exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨iy,(mem_sdiff.mp hy).2⟩,
        mem_cross.mpr ⟨he,Or.inr ⟨mem_singleton_self _,mem_sdiff.mpr ⟨ix,(mem_sdiff.mp hx).2⟩⟩⟩⟩
  calc _ ≤ ∑ x ∈ X\T, (cross F {x} (Y\T)).card := (card_le_card sub).trans card_biUnion_le
       _ ≤ ∑ _x ∈ X\T, 1 := sum_le_sum fun x hx ↦ (star_card F _ x).le.trans (alone x hx)
       _ ≤ X.card := by simpa using (card_le_card (sdiff_subset : X\T ⊆ X))

end EG.Outer.Far
