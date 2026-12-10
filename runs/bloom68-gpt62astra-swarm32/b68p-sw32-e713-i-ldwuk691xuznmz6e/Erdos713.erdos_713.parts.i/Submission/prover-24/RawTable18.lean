import Submission.RoleColor18
import Submission.RawThin18
import Submission.RoughAdapter16
import Submission.W6Adapter

/-! A positive-density, clipped triple pencil yields a large linear table on
three literally disjoint parts, supported by distinct actual line labels. -/
noncomputable section
namespace Erdos713.Raw18
open Finset Function SimpleGraph.TripartiteFromTriangles
open scoped Classical

private def pointInj {U : Type*} (A : Fin 3 → Finset U) (φ : U → Fin 3) (o : U)
    (hφ : ∀ i (x : A i), φ x = i) (ho : ∀ i (x : A i), (x:U) ≠ o) :
    Unit ⊕ ↥(A 0) ⊕ ↥(A 1) ⊕ ↥(A 2) ↪ U := by
  have hd {i j : Fin 3} (h : i ≠ j) (x : A i) (y : A j) : (x:U) ≠ (y:U) :=
    fun hxy => h <| ((hφ i x).symm.trans (congrArg φ hxy)).trans (hφ j y)
  refine ⟨Sum.elim (fun _ => o) (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)), ?_⟩
  apply Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim ..)
  · apply Function.Injective.sumElim Subtype.val_injective
    · exact Function.Injective.sumElim Subtype.val_injective Subtype.val_injective (hd (by decide))
    · rintro x (y|z)
      · exact hd (by decide) x y
      · exact hd (by decide) x z
  · rintro _ (x|y|z)
    · exact (ho 0 x).symm
    · exact (ho 1 y).symm
    · exact (ho 2 z).symm

private def coords {U : Type*} {A : Fin 3 → Finset U}
    (u : ↥(A 0) × ↥(A 1) × ↥(A 2)) : Fin 3 → U :=
  ![u.1.val,u.2.1.val,u.2.2.val]

/-- Turn an injectively witnessed linear family of rows into its tripartite table. -/
private lemma typed {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop) (o : U)
    (ax : Fin 3 → V) (hax : Injective ax) (hoa : ∀ i, R o (ax i))
    (Q : Finset (Row U V)) (H : ∀ r∈Q, ∀ i, R (coord r i) (ax i) ∧ R (coord r i) r.1 ∧
       coord r i ≠ o ∧ r.1 ≠ ax i)
    (distinct : ∀ r∈Q, Injective (coord r))
    (hpair : ∀ i j : Fin 3, i ≠ j → Set.InjOn (fun r : Row U V => (coord r i, coord r j)) Q)
    (hsupport : Set.InjOn Prod.fst (↑Q : Set (Row U V))) (d : ℕ)
    (hdeg : ∀ v : V, (Rough.nb (swap R) v).card ≤ d) :
    ∃ X Y D : Finset U, ∃ t : Finset (↥X × ↥Y × ↥D),
      #Q ≤ 27*#t ∧ #X + #Y + #D ≤ 3*d ∧ ExplicitDisjoint t ∧ Nonempty (W6Table.Frame R t) := by
  obtain ⟨φ, hφ⟩ := RoleColor.role_color Q coord (fun (_ : Row U V) (i : Fin 3) => i) distinct
  let E := Q.filter (fun r => ∀ i, φ (coord r i) = i)
  let A (i : Fin 3) := (Rough.nb (swap R) (ax i)).filter (fun x => φ x = i ∧ x ≠ o)
  have hAdeg (i : Fin 3) : #(A i) ≤ d := (card_filter_le ..).trans (hdeg _)
  have hEq {r : Row U V} (h : r∈E) : r∈Q := (mem_filter.mp h).1
  have hcolor {r : Row U V} (h : r∈E) (i) : φ (coord r i) = i := (mem_filter.mp h).2 i
  have hmem (r : ↥E) (i) : coord r.1 i ∈ A i := by
    have hr := H r (hEq r.2) i
    exact mem_filter.mpr ⟨by simpa [Rough.nb,swap] using hr.1,hcolor r.2 i, hr.2.2.1⟩
  let emb (i) (r : ↥E) : A i := ⟨coord r.1 i, hmem r i⟩
  let g (r : ↥E) : ↥(A 0) × ↥(A 1) × ↥(A 2) := (emb 0 r, emb 1 r, emb 2 r)
  have gc (r : ↥E) (i) : coords (A:=A) (g r) i = coord r.1 i := by fin_cases i <;> rfl
  have gi : Injective g := by
    intro r s h
    apply Subtype.ext; apply hpair 0 1 (by decide) (hEq r.2) (hEq s.2)
    exact Prod.ext (congrArg (fun u => (u.1:U)) h) (congrArg (fun u => (u.2.1:U)) h)
  let t := univ.image g
  have ht : #t = #E := by simpa [t] using card_image_of_injective univ gi
  have get (z : ↥t) : ∃ e : ↥E, g e = z.1 := by simpa [t] using z.2
  choose back hback using get
  have bi : Injective back := by
    intro r s h
    exact Subtype.ext ((hback r).symm.trans ((congrArg g h).trans (hback s)))
  let support (z : ↥t) := (back z).1.1
  have si : Injective support := by
    intro r s h
    exact bi (Subtype.ext (hsupport (hEq (back r).2) (hEq (back s).2) h))
  have out (i) (z : ↥t) : ax i ≠ support z := (H _ (hEq (back z).2) i).2.2.2.symm
  have hc (z : ↥t) (i) : R (coords (A:=A) z.1 i) (support z) := by
    rw [← hback z,gc]
    exact (H _ (hEq (back z).2) i).2.1
  have hlin {i j : Fin 3} (hij : i≠j) : Set.InjOn (fun z => (coords (A:=A) z i,coords z j)) ↑t := by
    intro u hu v hv h
    obtain ⟨r,_,rfl⟩ := mem_image.mp hu
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    simp only [gc] at h
    exact congrArg g <| Subtype.ext (hpair i j hij (hEq r.2) (hEq s.2) h)
  have hd0 := hAdeg 0; have hd1 := hAdeg 1; have hd2 := hAdeg 2
  refine ⟨A 0,A 1,A 2,t, ?_, by omega, ⟨?_,?_,?_⟩, ?_⟩
  · dsimp only [E] at ht
    rw [ht]; norm_num only [Fintype.card_fin, Nat.reducePow] at hφ
    convert! hφ using 6
  · intro x y z x' h h'; exact congrArg Prod.fst (hlin (i:=1) (j:=2) (by decide) h h' rfl)
  · intro x y z y' h h'; exact congrArg (fun u => u.2.1) (hlin (i:=0) (j:=2) (by decide) h h' rfl)
  · intro x y z z' h h'; exact congrArg (fun u => u.2.2) (hlin (i:=0) (j:=1) (by decide) h h' rfl)
  · let pt := pointInj A φ o (fun _ x => (mem_filter.mp x.2).2.1) (fun _ x => (mem_filter.mp x.2).2.2)
    let ln : Fin 3 ⊕ ↥t ↪ V := ⟨Sum.elim ax support,hax.sumElim si out⟩
    have hax' (i) (x : A i) : R x (ax i) := by simpa [Rough.nb,swap] using (mem_filter.mp x.2).1
    exact ⟨⟨pt,ln,hoa,hax' 0,hax' 1,hax' 2,fun z => ⟨hc z 0,hc z 1,hc z 2⟩⟩⟩

/-- The entire fixed-frame conversion, with explicit quantitative loss. -/
theorem table_of_frameRows {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop)
    {k T d : ℕ} {o : U} {axes : RoughCube.Tri V}
    (hV : ∀ v : V, #(Rough.nb (swap R) v) ≤ d) (hn : (Rough.frameRows R k T o axes).Nonempty) :
    ∃ X Y D : Finset U, ∃ t : Finset (↥X × ↥Y × ↥D),
      #(Rough.frameRows R k T o axes) ≤ (27*(T*k)^3*k^3)*#t ∧
      #X + #Y + #D ≤ 3*d ∧ ExplicitDisjoint t ∧ Nonempty (W6Table.Frame R t) := by
  obtain ⟨a,b,l⟩ := axes
  let ax : Fin 3 → V := ![a,b,l]
  let P := Rough.frameRows R k T o (a,b,l)
  have path {r : Row U V} (hr : r∈P) (i : Fin 3) : (ax i,coord r i) ∈ Rough.path R k o r.1 := by
    obtain ⟨c,x,y,z⟩ := r
    obtain ⟨⟨h1,h2,h3⟩,_⟩ := (Rough.mem_frameRows R).mp hr
    fin_cases i <;> assumption
  have ok {r : Row U V} (hr : r∈P) (i j : Fin 3) (hij : i ≠ j) :
      Rough.ok (swap R) T (ax i) (ax j) ∧ Rough.ok R T (coord r i) (coord r j) := by
    obtain ⟨c,x,y,z⟩ := r
    obtain ⟨_,h12,h13,h23⟩ := (Rough.mem_frameRows R).mp hr
    have rev {a b x y} (he : Rough.ok (swap R) T a b ∧ Rough.ok R T x y) :
        Rough.ok (swap R) T b a ∧ Rough.ok R T y x :=
      ⟨(Rough.ok_comm ..).mp he.1,(Rough.ok_comm ..).mp he.2⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | apply rev; assumption
  have H {r : Row U V} (hr : r ∈ P) (i) := (mem_filter.mp (path hr i)).2
  have steps (r) (hr : r∈P) (i) : r.1 ∈ Rough.nb R (coord r i) ∧
      coord r i ∈ Rough.nb (swap R) (ax i) ∩ Rough.nb (swap R) r.1 := by
    obtain ⟨_,ha,hc,_,_⟩ := H hr i
    simp [Rough.nb,swap,ha,hc]
  have small (r) (hr : r∈P) (i) : #(Rough.nb (swap R) (ax i) ∩ Rough.nb (swap R) r.1) ≤ k :=
    (H hr i).2.2.2.2.2
  have cap (r) (hr : r∈P) (i j : Fin 3) (hij : i≠j) :
      #(Rough.nb R (coord r i) ∩ Rough.nb R (coord r j)) ≤ T := (ok hr _ _ hij).2.2
  obtain ⟨Q,hQ,hnum,hpair,hsupport⟩ := thin_rows P (Rough.nb R) (Rough.nb (swap R)) ax k T steps small cap
  obtain ⟨r0,h0⟩ := hn
  have hax : Injective ax := by
    intro i j hh
    by_contra hij; exact (ok h0 _ _ hij).1.1 hh
  have hcoords {r} (hr : r∈Q) : Injective (coord r) := by
    intro i j hh
    by_contra hij; exact (ok (hQ hr) _ _ hij).2.1 hh
  obtain ⟨X,Y,D,t,hnn,hparts,hEd,hFr⟩ := typed R o ax hax (fun i => (H h0 i).1) Q
    (fun r hr i => by
       obtain ⟨_,h1,h2,h3,h4⟩ := H (hQ hr) i
       exact ⟨h1,h2,h3.1.symm,h4.1.symm⟩)
    (fun _ => hcoords) hpair hsupport d hV
  refine ⟨X,Y,D,t, ?_,hparts,hEd,hFr⟩
  change #P ≤ _
  calc
    #P ≤ ((T*k)^3*k^3)*(27*#t) := hnum.trans (Nat.mul_le_mul_left _ hnn)
    _ = _ := by ring

end Erdos713.Raw18
#print axioms Erdos713.Raw18.table_of_frameRows
