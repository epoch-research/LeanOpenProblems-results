import Submission.Proof713.AliasFillBase
import Submission.Proof713.AliasFillGreedy

/-! Greedily choose the `y` representatives of the loose fibers. The other
join `t` automatically separates from *all* already chosen roles, including
y-values for other sockets, without a bound on the codegree of the socket pins. -/
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.AliasFill
open Alias Erdos713.Seq AliasLow

abbrev Mid := Old ⊕ (I ⊕ I)
abbrev my (i : I) : Mid := .inr (.inl i)
abbrev mt (i : I) : Mid := .inr (.inr i)
@[simp] theorem card_mid : Fintype.card Mid = 58 := by decide

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma GoodPlacement.pin_x (P : GoodPlacement G) (u : Pin) :
    ∃ j, G.Adj (P.lab (ox j)) (P.lab (.inr u)) := by
  rcases u with ⟨i|k,d⟩
  · refine ⟨i,(mem_common.mp (show P.lab (op (.inl i) d) ∈
      common G (P.lab (oa i)) (P.lab (ox i)) from ?_)).2⟩
    rw [P.sock]; fin_cases d <;> simp [op,ow,os]
  · exact ⟨parent k,(mem_common.mp (P.row k d)).2⟩

/-- A jointly injective assignment after all seven `y,t` extensions. `joinsAY`
reserves *both* joins before subsequent b-blocks are sampled. -/
structure Middle (P : GoodPlacement G) where
  lab : Mid ↪ V
  keep : ∀ o, lab (.inl o) = P.lab o
  typY : ∀ i, typical G (lab (my i))
  wy : ∀ i, G.Adj (lab (my i)) (P.lab (ow i))
  atFlag : ∀ i, G.Adj (P.lab (oa i)) (lab (mt i))
  yt : ∀ i, G.Adj (lab (my i)) (lab (mt i))
  joinsAY : ∀ i, common G (P.lab (oa i)) (lab (my i)) = {P.lab (ow i), lab (mt i)}

private lemma chooseY (P : GoodPlacement G) :
    ∃ y : I ↪ V, ∀ i, y i ∈ cleanY G P.lab i := by
  let ok (i : I) (e : Unit → V) := e () ∈ cleanY G P.lab i
  obtain ⟨z,hz,_⟩ := selectBlocks (∅ : Finset V) ok (by
    intro i F _ hF
    have hF' : F.card ≤ 6 := by simpa using hF
    obtain ⟨y,hy,hfresh⟩ := exists_mem_notMem_of_card_lt_card (hF'.trans_lt
      (Nat.lt_of_lt_of_le (by decide : 6 < 7) (P.enough i)))
    exact ⟨⟨fun _ => y,fun _ _ _ => Subsingleton.elim ..⟩,hy,fun _ => hfresh⟩)
  exact ⟨⟨fun i => z (i,()),fun _ _ e => (Prod.mk.inj (z.injective e)).1⟩,hz⟩

private structure Socket (P : GoodPlacement G) (i : I) (y : V) where
  t : V
  typ : typical G y
  yNew : ∀ o, y ≠ P.lab o
  tNew : ∀ o, t ≠ P.lab o
  yFar : ∀ j, j ≠ i → ¬G.Adj (P.lab (oa j)) y
  tFar : ∀ j, j ≠ i → ¬G.Adj (P.lab (oa j)) t
  wy : G.Adj y (P.lab (ow i))
  atFlag : G.Adj (P.lab (oa i)) t
  yt : G.Adj y t
  cover : common G (P.lab (oa i)) y = {P.lab (ow i),t}

private lemma socketOfClean (P : GoodPlacement G) (i : I) (y : V) (hy : y ∈ cleanY G P.lab i) :
    Nonempty (Socket P i y) := by
  let a := P.lab (oa i); let x := P.lab (ox i); let w := P.lab (ow i); let s := P.lab (os i)
  obtain ⟨hgood,hn⟩ := mem_sdiff.mp hy
  obtain ⟨hws,hpair,htyp⟩ := mem_filter.mp hgood
  obtain ⟨hw,hs⟩ := mem_sdiff.mp hws
  have hwy : G.Adj w y := mem_nbr.mp hw
  have hsy : ¬G.Adj s y := fun h => hs (mem_nbr.mpr h)
  have hnew (o : Old) : y ≠ P.lab o := by
    intro e; apply hn; exact mem_union_left _ (mem_image.mpr ⟨o,mem_univ _,e.symm⟩)
  have hnblock (p : OldPoint) (hp : p ∈ others i) : y ∉ block G P.lab i p :=
    fun h => hn (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,h⟩))
  have yfar (p : OldPoint) (hp : p ∈ others i) : ¬G.Adj (P.lab (.inl p)) y :=
    fun h => hnblock p hp (mem_union_left _ (mem_common.mpr ⟨hwy,h⟩))
  have hkfar (p : OldPoint) (hp : p ∈ others i) (K : V) (hk : K ∈ common G a (P.lab (.inl p))) :
      ¬G.Adj K y := fun h => hnblock p hp (mem_union_right _
        (mem_biUnion.mpr ⟨K,hk,mem_common.mpr ⟨hwy,h⟩⟩))
  have c : (common G a y).card = 2 := by_contra fun he => hpair (Or.inr he)
  have wax : w ∈ common G a x := by change P.lab (ow i) ∈ common G _ _; rw [P.sock]; simp
  have way : w ∈ common G a y := mem_common.mpr ⟨(mem_common.mp wax).1,hwy.symm⟩
  obtain ⟨t,ht,htw⟩ := exists_mem_ne (show 1 < (common G a y).card by omega) w
  obtain ⟨hat,hyt⟩ := mem_common.mp ht
  have tfar (p : OldPoint) (hne : p ≠ .inl i) : ¬G.Adj (P.lab (.inl p)) t := by
    intro he; by_cases hpx : p = .inr i
    · subst p; have hh : t ∈ common G a x := mem_common.mpr ⟨hat,he⟩
      change t ∈ common G (P.lab (oa i)) (P.lab (ox i)) at hh
      rw [P.sock] at hh; simp only [mem_insert,mem_singleton] at hh
      exact hh.elim htw (fun e => hsy (by change G.Adj (P.lab (os i)) y; rw [←e]; exact hyt.symm))
    · exact hkfar p (by simp [others,hne,hpx]) _ (mem_common.mpr ⟨hat,he⟩) hyt.symm
  have tnew (o : Old) : t ≠ P.lab o := by
    intro he; rcases o with p|u
    · exact P.anchorClear i p (he ▸ hat)
    · obtain ⟨j,hj⟩ := P.pin_x u
      exact tfar (.inr j) (by simp) (he ▸ hj)
  have cov : common G a y = {w,t} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl; exact way; exact ht
    · simp [c,Ne.symm htw]
  exact ⟨⟨t,htyp,hnew,tnew,fun j hj => yfar (.inl j) (by simp [others,hj]),
    fun j hj => tfar (.inl j) (by simp [hj]),hwy.symm,hat,hyt,cov⟩⟩

/-- Extend all sockets simultaneously, without losing any old labels. -/
def middle (P : GoodPlacement G) : Middle P := by
  let y := (chooseY P).choose
  let S (i : I) := (socketOfClean P i (y i) ((chooseY P).choose_spec i)).some
  let t (i : I) := (S i).t
  have ht : Injective t := by
    intro i j h; by_contra hij; apply (S j).tFar i hij; change G.Adj _ (t j); rw [←h]; exact (S i).atFlag
  have hyt (i j : I) : y i ≠ t j := by
    by_cases he : i = j
    · subst j; exact (S i).yt.ne
    · intro e; apply (S i).yFar j (Ne.symm he); rw [e]; exact (S j).atFlag
  let yt : I ⊕ I ↪ V := ⟨Sum.elim y t,Sum.elim_injective.mpr ⟨y.injective,ht,hyt⟩⟩
  let e : Mid ↪ V := ⟨Sum.elim P.lab yt,Sum.elim_injective.mpr ⟨P.lab.injective,yt.injective,by
    rintro o (i|i)
    · exact ((S i).yNew o).symm
    · exact ((S i).tNew o).symm⟩⟩
  exact ⟨e,fun _ => rfl,fun i => (S i).typ,fun i => (S i).wy,fun i => (S i).atFlag,
    fun i => (S i).yt,fun i => (S i).cover⟩

end Erdos713.AliasFill
