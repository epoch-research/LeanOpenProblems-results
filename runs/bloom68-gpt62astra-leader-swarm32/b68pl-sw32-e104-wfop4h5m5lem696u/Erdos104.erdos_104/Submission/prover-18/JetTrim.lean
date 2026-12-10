import Submission.JetBudget

/-! # Removing the minimum-degree assumption in the high-contact bound -/

open Finset Polynomial
open scoped Classical WithZero Polynomial.Bivariate

namespace Erdos104.JetInterpolation

noncomputable section
variable {I J : Type*}

/-- All true input records on a restricted set of labels. -/
def induced (T : Finset J) (l r : J → I) (W : Finset I) : Finset J := T.filter fun j => l j ∈ W ∧ r j ∈ W

/-- Peel actual records. The estimate controls the cost of **all** deletions, not
just the size of a greedily chosen subset. Works with repeated records and loops. -/
theorem inc_core (T : Finset J) (l r : J → I) (d : ℕ) (V : Finset I) :
    ∃ W ⊆ V, (induced T l r V).card+d*W.card ≤ (induced T l r W).card+d*V.card ∧
      ∀ i ∈ W, d ≤ ((induced T l r W).filter fun j => l j=i ∨ r j=i).card := by
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
    by_cases h : ∀ i ∈ V, d ≤ ((induced T l r V).filter fun j => l j=i ∨ r j=i).card
    · exact ⟨V,Subset.rfl,le_rfl,h⟩
    · push Not at h; obtain ⟨i,hi,hdeg⟩ := h
      have hz : (induced T l r V).filter (fun j => ¬ (l j=i ∨ r j=i)) = induced T l r (V.erase i) := by
        ext j; simp [induced, and_assoc, and_left_comm, and_comm]
      have he := card_filter_add_card_filter_not (s := induced T l r V) (fun j => l j=i ∨ r j=i)
      rw [hz] at he
      obtain ⟨W,hW,hs,hD⟩ := ih (V.erase i) (erase_ssubset hi)
      refine ⟨W,hW.trans (erase_subset i V),?_,hD⟩
      have e := congrArg (d*·) (card_erase_add_one hi); simp only [mul_add,mul_one] at e; omega

/-- Bidirectional incidence condition (the usual two orientations of a family
satisfy this on **every** induced label set). -/
def Balanced (T : Finset J) (l r : J → I) := ∀ W : Finset I, ∀ i ∈ W,
    ((induced T l r W).filter fun j => l j=i ∨ r j=i).card ≤ 2*((induced T l r W).filter fun j => r j=i).card

/-- A reverse-record permutation suffices to obtain the bidirectional degree
condition, including after arbitrary restrictions. -/
theorem balanced_of_flip (T : Finset J) (l r : J → I) (σ : J → J) (hσ : Function.Injective σ)
    (hT : ∀ j ∈ T, σ j ∈ T) (hl : ∀ j ∈ T, l (σ j)=r j) (hr : ∀ j ∈ T, r (σ j)=l j) : Balanced T l r := by
  classical
  intro W i _
  let U := induced T l r W
  have hh : (U.filter fun j => l j=i).card ≤ (U.filter fun j => r j=i).card := by
    apply card_le_card_of_injOn σ _ hσ.injOn
    intro j hj; obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hjm,hjl,hjr⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hT _ hjm,(hl _ hjm).symm ▸ hjr,(hr _ hjm).symm ▸ hjl⟩, (hr _ hjm).trans hj'⟩
  change (U.filter _).card ≤ 2*(U.filter fun j => r j=i).card
  rw [filter_or]
  exact (card_union_le _ _).trans <| by omega

private theorem floor_approx {x t : ℕ} (ht : 0<t) (hx : t ≤ x) : x ≤ 2*t*(x/t) := by
  have hm := Nat.mod_add_div x t; have hlt := Nat.mod_lt x ht
  have hp := Nat.div_pos hx ht
  have hge := Nat.le_mul_of_pos_right t hp
  rw [show 2*t*(x/t)=t*(x/t)+t*(x/t) by ring]; omega

variable {F k V : Type*} [Field F] [Field k] [Algebra k F]
namespace HighContacts
variable {S : PoleResidues k F V} {A : PlaceSystem S} {x y : I → F} {b K P : ℕ}

/-- Reindexing a nonempty induced subfamily by its actual labels; record indices
are unchanged, allowing the same local oracle to be applied without transport
through a new point or mark enumeration. -/
def subsite (W : Finset I) (h : W.Nonempty) (i : I) : W :=
  if hi : i ∈ W then ⟨i,hi⟩ else ⟨h.choose,h.choose_spec⟩

theorem coe_subsite {W : Finset I} (hw : W.Nonempty) {i : I} (hi : i ∈ W) : ((subsite W hw i : W):I)=i := by
  simp [subsite,hi]

noncomputable def onSub (C : HighContacts (J := J) A x y b K P) (W : Finset I) (hW : W.Nonempty) :
    HighContacts (J := J) A (fun i : W => x i) (fun i : W => y i) b K P where
  marks := induced C.marks C.l C.r W
  l := subsite W hW ∘ C.l
  r := subsite W hW ∘ C.r
  place := C.place
  level := C.level
  ramp := C.ramp
  nearx := by intro j hj; obtain ⟨hm,hl,hr⟩ := mem_filter.mp hj; simp only [Function.comp_apply,coe_subsite hW hl,coe_subsite hW hr]; exact C.nearx _ hm
  neary := by intro j hj; obtain ⟨hm,hl,hr⟩ := mem_filter.mp hj; simp only [Function.comp_apply,coe_subsite hW hl,coe_subsite hW hr]; exact C.neary _ hm
  cap := by
    let : DecidableEq (↑W) := fun i j => Classical.propDecidable (i=j)
    intro i v t; refine (card_le_card ?_).trans (C.cap (i:I) v t)
    intro j hj; obtain ⟨hm,hij,hvt⟩ := mem_filter.mp hj; obtain ⟨hm,hl,hr⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm,?_,hvt⟩; rcases hij with h | h
    · left; exact (coe_subsite hW hl).symm.trans (congrArg Subtype.val h)
    · right; exact (coe_subsite hW hr).symm.trans (congrArg Subtype.val h)
  pair := by
    let : DecidableEq (↑W) := fun i j => Classical.propDecidable (i=j)
    intro i i'; refine (card_le_card ?_).trans (C.pair (i:I) (i':I))
    intro j hj; obtain ⟨hm,h,h'⟩ := mem_filter.mp hj; obtain ⟨hm,hl,hr⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm,(coe_subsite hW hl).symm.trans (congrArg Subtype.val h),(coe_subsite hW hr).symm.trans (congrArg Subtype.val h')⟩

private lemma ends (C : HighContacts (J := J) A x y b K P) {W : Finset I} {hW : W.Nonempty} {j : J}
    (hj : j ∈ (C.onSub W hW).marks) :
    j ∈ C.marks ∧ ((C.onSub W hW).l j : I) = C.l j ∧ ((C.onSub W hW).r j : I) = C.r j := by
  obtain ⟨hj,hl,hr⟩ := mem_filter.mp hj; exact ⟨hj,coe_subsite hW hl,coe_subsite hW hr⟩

noncomputable def EulerData.onSub {C : HighContacts (J := J) A x y b K P} (D : EulerData C) (W : Finset I) (hW : W.Nonempty) : EulerData (C.onSub W hW) where
  lam := D.lam
  regular := fun j hj => D.regular j (C.ends hj).1
  distinct := fun j hj => by simpa only [(C.ends hj).2.1,(C.ends hj).2.2] using D.distinct j (C.ends hj).1
  raw_bound := fun j hj => by
    simp only [(C.ends hj).2.1,(C.ends hj).2.2]
    exact D.raw_bound j (C.ends hj).1
  unit_sec := fun j hj => by
    simp only [(C.ends hj).2.1,(C.ends hj).2.2]
    exact D.unit_sec j (C.ends hj).1

private theorem witness_onSub {C : HighContacts (J := J) A x y b K P} (D : EulerData C)
    (W : Finset I) (hW : W.Nonempty) {Q : F[X][Y]} {j : J} (hj : j ∈ (C.onSub W hW).marks) :
    (C.onSub W hW).Witness (D.onSub W hW) Q j ↔ C.Witness D Q j := by
  simp only [Witness,(C.ends hj).2.1,(C.ends hj).2.2]; rfl

private theorem pairs_card (C : HighContacts (J := J) A x y b K P) (W : Finset I) :
    (induced C.marks C.l C.r W).card ≤ P*(W.card*W.card) := by
  classical
  rw [← card_product]; refine card_le_mul_card_image_of_maps_to (f := fun j => (C.l j,C.r j)) ?_ _ ?_
  · intro j hj; exact mem_product.mpr (mem_filter.mp hj).2
  · intro ij _; refine (card_le_card ?_).trans (C.pair ij.1 ij.2)
    intro j hj; obtain ⟨hj,he⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- Global high-level budget at a prescribed density, without any min-degree
assumption.  Only the endpoint/layer capacities and genuine mixed packet bound
on *the original data* are used. -/
theorem dense_size [Infinite V] [CharZero F] [Fintype I] {K q X P₀ H G P : ℕ} (hH : 0 < H) (hK : 0 < K) (hq : 0 < q)
    (C : HighContacts (J := J) A x y (highB K (8*q)) K P) (U : EulerData C) (hbi : Balanced C.marks C.l C.r)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G) (hinj : Function.Injective x)
    {E₀ Δ : V →₀ ℕ} (hd : 0 < mass V Δ) (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (hE : mass V E₀ ≤ X*H) (hG : G ≤ X*H) (hP : P ≤ K*H) (hm : (Fintype.card I)^2*H ≤ q*C.marks.card) :
    let n := Fintype.card I
    let b := highB K (8*q)
    let a := highA b X
    (∀ Q : F[X][Y], Irreducible Q → 0 < (Bivariate.swap Q).natDegree → (Bivariate.swap Q).natDegree ≤ a →
        0 < Q.natDegree → Q.natDegree ≤ b → ∀ T ⊆ C.marks, (∀ j ∈ T, Witness C U Q j) →
          T.card^2 ≤ P₀*(a+b+1)^2*n^3*H^2) →
      n ≤ 4*q+2*q*K*highThreshold a b K (8*q) (P₀*(2*q*K)^3) := by
  classical
  intro n b a oracle
  by_cases hsmall : n ≤ 4*q
  · omega
  let d := n*H/(4*q)
  have hd' : 4*q ≤ n*H := (Nat.le_of_lt <| lt_of_not_ge hsmall).trans (Nat.le_mul_of_pos_right n hH)
  obtain ⟨W,hW,hCnt,hD⟩ := inc_core C.marks C.l C.r (2*d) univ
  have he : induced C.marks C.l C.r univ=C.marks := by simp [induced]
  rw [he,card_univ] at hCnt
  change C.marks.card+2*d*W.card ≤ (induced C.marks C.l C.r W).card+2*d*n at hCnt
  have h₁ : n ≤ 2*q*K*W.card := by
    have hh : 4*q*d ≤ n*H := Nat.mul_div_le _ _
    have hh' := Nat.mul_le_mul_right n hh
    have hs₁ : 2*q*((2*d)*n) ≤ n^2*H := (show _=4*q*d*n by ring).trans_le <| hh'.trans_eq (by ring)
    have hcnt' := Nat.mul_le_mul_left q (show C.marks.card ≤ (induced C.marks C.l C.r W).card+2*d*n by omega)
    rw [mul_add] at hcnt'
    have hpre : n^2*H ≤ 2*q*(induced C.marks C.l C.r W).card := by
      rw [mul_assoc 2 q] at hs₁ ⊢; change n^2*H ≤ _ at hm; omega
    have hWn : W.card ≤ n := card_le_univ _
    have hlast : n* (n*H) ≤ (2*q*K*W.card)*(n*H) := calc
      _ = n^2*H := by ring
      _ ≤ 2*q*(induced C.marks C.l C.r W).card := hpre
      _ ≤ 2*q*(P*(W.card*W.card)) := Nat.mul_le_mul_left _ (C.pairs_card W)
      _ ≤ 2*q*((K*H)*(W.card*n)) := by gcongr
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hlast (Nat.mul_pos (by omega) hH)
  have hw : W.Nonempty := card_pos.mp (by by_contra! he; rw [Nat.eq_zero_of_le_zero he,mul_zero] at h₁; omega)
  let : DecidableEq (↑W) := fun i j => Classical.propDecidable (i=j)
  let C' := C.onSub W hw
  have hdeg (i : W) : d ≤ (C'.marks.filter fun j => C'.r j=i).card := by
    have hh := (hD i i.2).trans <| hbi W i i.2
    apply Nat.le_trans (Nat.le_of_mul_le_mul_left hh (by decide)) (card_le_card ?_)
    intro j hj; obtain ⟨hj,hi⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨hj,Subtype.ext <| (C.ends hj).2.2.trans hi⟩
  have hdmin : Fintype.card W*H ≤ (8*q)*d := calc
    _ ≤ n*H := Nat.mul_le_mul_right _ <| by simpa [n] using card_le_univ W
    _ ≤ 2*(4*q)*(n*H/(4*q)) := floor_approx (by positivity) hd'
    _ = _ := by dsimp [d]; ring
  have hcore := C'.core_size (P₀ := P₀*(2*q*K)^3) hH hK (by positivity : 0<8*q) (U.onSub W hw) (fun i => hx i) (fun i => hy i)
    (hinj.comp Subtype.val_injective) hd bank hE hG hP d hdeg hdmin ?_
  · rw [Fintype.card_coe] at hcore
    exact h₁.trans (Nat.le_add_left _ _ |>.trans' <| Nat.mul_le_mul_left _ hcore)
  · intro Q hir dw₀ dw dy₀ dy T hT ht
    have hh := oracle Q hir dw₀ dw dy₀ dy T (fun j hj => (C.ends (hT hj)).1) fun j hj =>
      (witness_onSub U W hw (hT hj)).mp (ht j hj)
    rw [Fintype.card_coe]; refine hh.trans ?_
    calc
      _ ≤ P₀*(a+b+1)^2*(2*q*K*W.card)^3*H^2 := by gcongr
      _ = _ := by ring

end HighContacts
end
end Erdos104.JetInterpolation
