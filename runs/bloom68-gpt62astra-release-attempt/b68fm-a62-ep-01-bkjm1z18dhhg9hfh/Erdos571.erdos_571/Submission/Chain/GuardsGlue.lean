import Submission.Chain.GuardsLayout
import Submission.Chain.LongGuide

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Actual assembly in the original host. The two socket coordinates are
private in the finished power. Only the *ordinary* tips and guide roots are
shared. The temporary core is not used as a guard interior. -/
namespace SC.Guards
open Finset Long TreeCount
open scoped Classical
noncomputable section

/-- At most one packed private interior is blocked per forbidden label. -/
lemma fresh_ample {P : Form} {H : Host} {o M g} (amp : Ample P H o M g)
    (U : Finset ℕ) (small : U.card < M) : ∃ f, P.Fits H o f ∧ rootEq P g f ∧
      ∀ x∈P.inner, f x∉U := by
  obtain ⟨F,pack,eq⟩ := amp
  by_contra! hn
  choose x hx hU using fun i ↦ hn (F i) (pack.1 i) (eq i)
  have inj : Function.Injective (fun i ↦ F i (x i)) := by
    intro i j e; by_contra h; exact (pack.2 i j h).2 _ (hx i) _ (hx j) e
  have h := card_le_card_of_injOn (s:=univ) (t:=U) _ (fun i _ ↦ hU i) inj.injOn
  simp only [card_univ,Fintype.card_fin] at h; omega

private def Rigid (T : Form) {b : ℕ} (f : Fin b → Lab) (S : Finset ℕ) :=
  ∀ i j x, x∈S → ∀ y∈S, f i x=f j y → x=y ∧ (i=j ∨ x∈T.roots)

private lemma rigid_union {T b} {f : Fin b → Lab} {A B : Finset ℕ}
    (ha : Rigid T f A) (hb : Rigid T f B)
    (sep : ∀ i j x, x∈A → ∀ y∈B, f i x≠f j y) : Rigid T f (A ∪ B) := by
  intro i j x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ha i j x hx y hy e
  · exact (sep i j _ hx _ hy e).elim
  · exact (sep j i _ hy _ hx e.symm).elim
  · exact hb i j x hx y hy e

private lemma pack_shared {P H o b} {f : Fin b → Lab} (h : Packing P H o b f)
    (i j : Fin b) {x} (hx : x∈P.roots) : f i x=f j x := by
  by_cases e : i=j; · rw [e]
  exact (h.2 i j e).1 x hx

private lemma rigid_pack {T P H o b} {f a : Fin b → Lab} (pack : Packing P H o b a)
    (onV : ∀ i x, x∈P.verts → f i x=a i x) (sub : P.roots ⊆ T.roots) : Rigid T f P.verts := by
  intro i j x hx y hy e; rw [onV i _ hx,onV j _ hy] at e
  by_cases same : i=j
  · subst j; exact ⟨(pack.1 i).1 hx hy e,Or.inl rfl⟩
  by_cases hr : x∈P.roots
  · exact ⟨(pack.1 j).1 hx hy ((pack_shared pack j i hr).trans e),Or.inr (sub hr)⟩
  by_cases hs : y∈P.roots
  · have eq := (pack.1 i).1 hx hy (e.trans (pack_shared pack j i hs)); exact (hr (eq ▸ hs)).elim
  exact ((pack.2 i j same).2 x (mem_sdiff.mpr ⟨hx,hr⟩) y (mem_sdiff.mpr ⟨hy,hs⟩) e).elim

/-- Uniform amplitude: only the retained rows, not the socket density or the
initial guide arity, occur in this budget. -/
def budget (Q : Form) (L R : Flank) (b : ℕ) :=
  b*L.P.verts.card + b*R.P.verts.card + (tips Q L R).card + b*Q.inner.card + 1

/-- Resample the ample guard interior in each row and glue both guides. -/
theorem glue {T Q : Form} {L R : Flank} {H o b} (lay : Layout T Q L R) (qv : Q.Valid)
    {g : Lab} (fit : Q.Fits H o g) {A B u : Fin b → Lab}
    (pa : Packing L.P H o b A) (pb : Packing R.P H o b B)
    (ab : Disjoint (used L.P.verts A) (used R.P.verts B))
    (atip : Disjoint (used L.P.verts A) ((tips Q L R).image g))
    (btip : Disjoint (used R.P.verts B) ((tips Q L R).image g))
    (amp : ∀ i, Ample Q H o (budget Q L R b) (u i))
    (tipsEq : ∀ i x, x∈tips Q L R → u i x=g x)
    (aEq : L.on=true → ∀ i, u i L.sock=A i L.sock)
    (bEq : R.on=true → ∀ i, u i R.sock=B i R.sock) : Occurs T H o b := by
  let Z := tips Q L R
  let base := used L.P.verts A ∪ used R.P.verts B ∪ Z.image g
  let Good (i : Fin b) (v : Lab) := Q.Fits H o v ∧ rootEq Q (u i) v ∧ ∀ x∈Q.inner, v x∉base
  obtain ⟨v,hv,apart⟩ := choose_apart (fun v : Lab ↦ Q.inner.image v) Good (c:=Q.inner.card) (by
    intro i U hu
    have c₁ := (card_union_le (used L.P.verts A) (used R.P.verts B)).trans (Nat.add_le_add (used_bound ..) (used_bound ..))
    have c₂ := (card_union_le _ (Z.image g)).trans (Nat.add_le_add c₁ card_image_le)
    have c₃ := (card_union_le base U).trans (Nat.add_le_add c₂ hu)
    obtain ⟨v,hfit,heq,miss⟩ := fresh_ample (amp i) (base ∪ U) (by simpa only [budget,Z,Fintype.card_fin,Nat.lt_succ_iff] using c₃)
    refine ⟨v,⟨hfit,heq,fun x hx hm ↦ miss x hx (mem_union_left _ hm)⟩,card_image_le,disjoint_left.mpr ?_⟩
    intro z hz hzu; obtain ⟨x,hxi,hxz⟩ := mem_image.mp hz; exact miss x hxi (mem_union_right _ (hxz ▸ hzu)))
  let f (i : Fin b) (x : ℕ) := if x∈L.P.verts then A i x else if x∈R.P.verts then B i x else v i x
  have fl (i x) (hx : x∈L.P.verts) : f i x=A i x := if_pos hx
  have fr (i x) (hx : x∈R.P.verts) : f i x=B i x := by simp only [f,if_neg (disjoint_right.mp lay.sep hx),if_pos hx]
  have fq (i x) (hx : x∈Q.verts) : f i x=v i x := by
    by_cases h : x∈L.P.verts
    · obtain ⟨on,rfl⟩ := Flank.mem_cut.mp (lay.left.meet _ hx h)
      exact (fl i _ h).trans ((aEq on i).symm.trans ((hv i).2.1 _ (lay.left.boundary on)))
    by_cases j : x∈R.P.verts
    · obtain ⟨on,rfl⟩ := Flank.mem_cut.mp (lay.right.meet _ hx j)
      exact (fr i _ j).trans ((bEq on i).symm.trans ((hv i).2.1 _ (lay.right.boundary on)))
    simp only [f,if_neg h,if_neg j]
  have zr {x} (hx : x∈Z) : x∈Q.roots := (mem_sdiff.mp hx).1
  have fz (i x) (hx : x∈Z) : f i x=g x := (fq i x (qv.1 (zr hx))).trans (((hv i).2.1 _ (zr hx)).symm.trans (tipsEq i x hx))
  have ma (i x) (hx : x∈L.P.verts) : f i x∈used L.P.verts A := fl i x hx ▸ mem_used i hx
  have mb (i x) (hx : x∈R.P.verts) : f i x∈used R.P.verts B := fr i x hx ▸ mem_used i hx
  have mz (i x) (hx : x∈Z) : f i x∈Z.image g := fz i x hx ▸ mem_image_of_mem g hx
  have into {x} (hx : x∈T.verts) : x∈(L.P.verts ∪ R.P.verts ∪ Z ∪ Q.inner) := by
    rw [lay.verts] at hx; simp only [mem_union] at hx ⊢
    rcases hx with (hx|hx)|hx
    · tauto
    · by_cases priv : x∈Q.inner; · tauto
      have hr : x∈Q.roots := by by_contra hn; exact priv (mem_sdiff.mpr ⟨hx,hn⟩)
      by_cases a : x∈L.cut
      · obtain ⟨ha,rfl⟩ := Flank.mem_cut.mp a; exact .inl (.inl (.inl (mem_sdiff.mp (lay.left.socket ha)).1))
      by_cases c : x∈R.cut
      · obtain ⟨hc,rfl⟩ := Flank.mem_cut.mp c; exact .inl (.inl (.inr (mem_sdiff.mp (lay.right.socket hc)).1))
      exact .inl (.inr (mem_sdiff.mpr ⟨hr,fun h ↦ (mem_union.mp h).elim a c⟩))
    · tauto
  have incL : L.P.roots ⊆ T.roots := lay.roots ▸ subset_union_left.trans subset_union_left
  have incR : R.P.roots ⊆ T.roots := lay.roots ▸ subset_union_right
  have incZ : Z ⊆ T.roots := lay.roots ▸ subset_union_right.trans subset_union_left
  have rg : Rigid T f (L.P.verts ∪ R.P.verts ∪ Z ∪ Q.inner) := by
    apply rigid_union
    · apply rigid_union
      · exact rigid_union (rigid_pack pa fl incL) (rigid_pack pb fr incR) (fun i j x hx y hy e ↦ disjoint_left.mp ab (ma i x hx) (e ▸ mb j y hy))
      · intro i j x hx y hy e; rw [fz i _ hx,fz j _ hy] at e
        exact ⟨fit.1 (qv.1 (zr hx)) (qv.1 (zr hy)) e,Or.inr (incZ hx)⟩
      · intro i j x hx y hy e; have z := e ▸ mz j y hy
        rcases mem_union.mp hx with hx|hx
        · exact disjoint_left.mp atip (ma i x hx) z
        · exact disjoint_left.mp btip (mb i x hx) z
    · intro i j x hx y hy e; rw [fq i _ (mem_sdiff.mp hx).1,fq j _ (mem_sdiff.mp hy).1] at e
      by_cases same : i=j
      · subst j; exact ⟨(hv i).1.1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 e,Or.inl rfl⟩
      exact (disjoint_left.mp (apart i j same) (mem_image_of_mem _ hx) (e ▸ mem_image_of_mem _ hy)).elim
    · intro i j x hx y hy e; rw [fq j _ (mem_sdiff.mp hy).1] at e
      apply (hv j).2.2 _ hy; rw [← e]; simp only [base,mem_union]; rcases mem_union.mp hx with hx|hx
      · exact Or.inl ((mem_union.mp hx).imp (ma i x) (mb i x))
      · exact .inr (mz i x hx)
  refine ⟨f,fun i ↦ ⟨fun x hx y hy e ↦ (rg i i x (into hx) y (into hy) e).1,?_,?_⟩,?_⟩
  · intro x hx; rw [lay.verts] at hx; rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · rw [fl i _ hx,lay.colors.1]; exact (pa.1 i).2.1 _ hx
      · rw [fq i _ hx,lay.colors.2.1]; exact (hv i).1.2.1 _ hx
    · rw [fr i _ hx,lay.colors.2.2]; exact (pb.1 i).2.1 _ hx
  · intro e he; rw [lay.edges] at he; rcases mem_union.mp he with he|he
    · rcases mem_union.mp he with he|he
      · obtain ⟨h,j,_⟩ := lay.left.valid.2 e he; rw [fl i _ h,fl i _ j]; exact (pa.1 i).2.2 e he
      · obtain ⟨h,j,_⟩ := qv.2 e he; rw [fq i _ h,fq i _ j]; exact (hv i).1.2.2 e he
    · obtain ⟨h,j,_⟩ := lay.right.valid.2 e he; rw [fr i _ h,fr i _ j]; exact (pb.1 i).2.2 e he
  · intro i j neq; refine ⟨?_,?_⟩
    · intro x hx; rw [lay.roots] at hx; rcases mem_union.mp hx with hx|hx
      · rcases mem_union.mp hx with hx|hx
        · have hx' := lay.left.valid.1 hx; rw [fl i _ hx',fl j _ hx']; exact pack_shared pa i j hx
        · rw [fz i _ hx,fz j _ hx]
      · have hx' := lay.right.valid.1 hx; rw [fr i _ hx',fr j _ hx']; exact pack_shared pb i j hx
    · intro x hx y hy e; exact (rg i j _ (into (mem_sdiff.mp hx).1) _ (into (mem_sdiff.mp hy).1) e).2.elim neq (mem_sdiff.mp hx).2

end
end SC.Guards
