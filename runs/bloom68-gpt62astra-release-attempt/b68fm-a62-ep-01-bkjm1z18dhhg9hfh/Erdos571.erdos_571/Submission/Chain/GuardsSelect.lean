import Submission.Chain.GuardsTypical
import Submission.Chain.GuardsGlue
import Submission.Chain.GuardsRelation

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Choose guide packs on the dense socket relation, thinning the first pack
to get a *common dense subset* for the second short pin. -/
namespace SC.Guards
open Finset TreeCount Long
open scoped Classical
noncomputable section

def Flank.Test (F : Flank) (H : Host) (o : Bool) (d L r w : ℕ) (g : Lab) : Prop :=
  F.on=true → Typical F.P H o d L r w F.pin F.sock (g F.par)

private theorem menu {Q F H o d L r w g} (law : Flank.Law F Q)
    (test : F.Test H o d L r w g) {S U : Finset ℕ} (sub : S⊆F.pool H g)
    (density : F.scale d ≤ L*S.card) (quota : U.card≤w) (safe : F.on=true → g F.par∉U) :
    ∃ a : Fin r → Lab, Packing F.P H o r a ∧ (∀ i, F.key (a i) ∈ S) ∧ Disjoint (used F.P.verts a) U := by
  by_cases on : F.on=true
  · obtain ⟨a,ha,place⟩ := test on S (by simpa only [Flank.pool,on,if_true] using sub)
      (by simpa only [Flank.scale,on,if_true] using density) U quota (safe on)
    refine ⟨a,ha,fun i ↦ by simpa only [Flank.key,on,if_true] using (place i).2.1,disjoint_left.mpr ?_⟩
    intro x hx; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx; obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (place i).2.2 z hz
  · have off : F.on=false := Bool.eq_false_iff.mpr on
    have empty := law.vacant off
    have ne : S.Nonempty := by
      rw [← card_pos]; simp [Flank.scale,on] at density; by_contra! h; simp_all
    obtain ⟨x,hx⟩ := ne
    obtain rfl : x=0 := by simpa [Flank.pool,on] using sub hx
    let a : Fin r → Lab := fun _ _ ↦ 0
    have noE {e} (he : e∈F.P.edges) : False := by simpa [empty] using (law.valid.2 e he).1
    refine ⟨a,⟨fun _ ↦ ⟨by simp [empty],by simp [empty],fun e he ↦ (noE he).elim⟩,?_⟩,fun i ↦ by simpa [Flank.key,on] using hx,?_⟩
    · intro i j _; exact ⟨fun _ _ ↦ rfl,by simp [Form.inner,empty]⟩
    · apply disjoint_left.mpr; intro z hz _
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz; simp [empty] at hi

/-- The finite thinning statement supplied by `Wedge.thin`. -/
def Thin (K c b r L : ℕ) := ∀ {d : ℕ}, 0<d → ∀ (X : Finset ℕ) (s : Fin r → Finset ℕ),
  X.card≤K*d → (∀ i,s i⊆X) → (∀ i,d≤c*(s i).card) →
  ∃ f : Fin b ↪ Fin r, ∃ S⊆X, d≤L*S.card ∧ ∀ j, S⊆s (f j)

def firstBudget (Q : Form) (L R : Flank) := (tips Q L R).card+1
def secondBudget (Q : Form) (L R : Flank) (b : ℕ) := (tips Q L R).card+b*L.P.verts.card

theorem sockets_force {T Q L R H o b d K C r t g} (lay : Layout T Q L R) (qv : Q.Valid)
    (hd : 0<d) (hK : 0<K) (hD : ∀ x, (H.nb x).card ≤ K*d) (fit : Q.Fits H o g)
    (rel : Sockets Q L R H o (budget Q L R b) d C g) : let c := 2*(K+1)*C
    Thin K c b r t → L.Test H o d (c*K) r (firstBudget Q L R) g →
    R.Test H o d t b (secondBudget Q L R b) g → Occurs T H o b := by
  intro c thin left right
  let X := L.pool H g
  let Y := R.pool H g
  let N (x) := Y.filter fun y ↦ (x,y)∈rel.E
  let S := X.filter fun x ↦ R.scale d≤c*(N x).card
  have dense : L.scale d ≤ (c*K)*S.card := dense_columns (R.scale_pos hd) (L.pool_bound hK hD g) (R.pool_bound hK hD g) rel.sub rel.mass
  let Z := (tips Q L R).image g
  let extra : Finset ℕ := if R.on then {g R.par} else ∅
  have missZ {F : Flank} (law : F.Law Q) (on : F.on=true) : g F.par ∉ Z := by
    intro hit; obtain ⟨z,hz,e⟩ := mem_image.mp hit
    have hr := (mem_sdiff.mp hz).1; have inr := mem_sdiff.mp (law.parent on)
    exact inr.2 ((fit.1 (qv.1 hr) inr.1 e) ▸ hr)
  have Ucard : (Z ∪ extra).card ≤ firstBudget Q L R := (card_union_le ..).trans (Nat.add_le_add card_image_le (by dsimp only [extra]; split <;> simp))
  have leftSafe (on : L.on=true) : g L.par ∉ Z ∪ extra := by
    intro h; have he := (mem_union.mp h).resolve_left (missZ lay.left on)
    by_cases hr : R.on=true
    · have eq : g L.par=g R.par := by simpa [extra,hr] using he
      exact lay.parents on hr (fit.1 (mem_sdiff.mp (lay.left.parent on)).1 (mem_sdiff.mp (lay.right.parent hr)).1 eq)
    · simp [extra,hr] at he
  obtain ⟨a,packA,places,avoid⟩ := menu lay.left left (S:=S) (filter_subset ..) dense Ucard leftSafe
  obtain ⟨φ,Y',subY,large,common⟩ := thin (R.scale_pos hd) Y (fun i ↦ N (L.key (a i)))
    (R.pool_bound hK hD g) (fun _ ↦ filter_subset ..) (fun i ↦ (mem_filter.mp (places i)).2)
  let A (i : Fin b) := a (φ i)
  have pa : Packing L.P H o b A := ⟨fun i ↦ packA.1 (φ i),fun i j h ↦ packA.2 (φ i) (φ j) (φ.injective.ne h)⟩
  have subA : used L.P.verts A ⊆ used L.P.verts a := by
    intro x hx; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨φ i,mem_univ _,hi⟩
  have noA := avoid.mono_left subA
  have rightSafe (on : R.on=true) : g R.par ∉ Z ∪ used L.P.verts A := by
    intro h; have huse := (mem_union.mp h).resolve_left (missZ lay.right on)
    exact disjoint_left.mp noA huse (mem_union_right _ (by simp [extra,on]))
  obtain ⟨B,pb,placeB,noB⟩ := menu lay.right right subY large (U:=Z ∪ used L.P.verts A)
    ((card_union_le ..).trans (Nat.add_le_add card_image_le (used_bound ..))) rightSafe
  have pair (i) : (L.key (A i), R.key (B i))∈rel.E := (mem_filter.mp (common i (placeB i))).2
  choose u amp ea eb tip using fun i ↦ rel.realize _ _ (pair i)
  refine glue lay qv fit pa pb (noB.mono_right subset_union_right).symm (noA.mono_right subset_union_left)
    (noB.mono_right subset_union_left) amp tip ?_ ?_
  · intro on i; simpa only [Flank.key,on,if_true] using ea i
  · intro on i; simpa only [Flank.key,on,if_true] using eb i

end
end SC.Guards
