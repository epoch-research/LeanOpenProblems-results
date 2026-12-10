import Submission.TwinMixedNames

/-! # Plane partition: TwinPartitionNames -/
noncomputable section
namespace Erdos104.TwinNames
open Polar MvPolynomial TwinBranch TwinPlane TwinPartitionVisits Filter Set Wall Wall.NamesData
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
structure Layout (A B : Finset Plane) (n K J : ℕ) where
  left : Plane → Finset Plane
  right : Plane → Finset Plane
  leftWidth : ∀ u, (A.filter (fun x => left x = u)).card ≤ K
  rightWidth : ∀ u, (B.filter (fun x => right x = u)).card ≤ K
  leftParts : (A.image left).card*K ≤ J*n
  rightParts : (B.image right).card*K ≤ J*n
  pairs (P : Finset (Plane × Plane)) (c c' : Plane) :
    (∀ q ∈ P, q.1 ∈ A ∧ q.2 ∈ B) → ProperEdges P Prod.fst Prod.snd c c' →
    (P.image (fun q => (left q.1,right q.2))).card*K ≤ J*n
theorem Layout.marked {A B n K J} (d : Layout A B n K J) {ι : Type*} (E : Finset ι)
    (a b : ι → Plane) (c c' : Plane) (ha : ∀ e ∈ E, a e ∈ A) (hb : ∀ e ∈ E, b e ∈ B)
    (h : ProperEdges E a b c c') :
    (E.image (fun e => (d.left (a e),d.right (b e)))).card*K ≤ J*n := by
  let P := E.image (fun e => (a e,b e))
  have hp q (hq : q ∈ P) := Finset.mem_image.mp hq
  have hq := d.pairs P c c' (fun q hq => by obtain ⟨e,he,rfl⟩ := hp q hq; exact ⟨ha e he,hb e he⟩)
    (fun q hq => by obtain ⟨e,he,rfl⟩ := hp q hq; exact h e he)
  rwa [show P = _ from rfl,Finset.image_image] at hq
theorem reframe_pair (t : ℝ) {a b c d : Plane} (h : ∃ k : Branch, Admitted c d k a ∧ b = g c d k a) :
    let R := (rot t).symm
    ∃ k : Branch, Admitted (R c) (R d) k (R a) ∧ R b = g (R c) (R d) k (R a) := by
  let R := (rot t).symm
  obtain ⟨⟨q,p,h⟩,ac,ad,bc,bd⟩ := realFits_iff.mpr h
  obtain ⟨qa,qb,qc,pa,pb,pd,ho⟩ := (cartesian_star_iff ..).mp h
  have gap (x y : Plane) : TwinBranch.D (R x) (R y) = TwinBranch.D x y := distSq_rot_symm t y x
  apply realFits_iff.mp
  refine ⟨⟨R q,R p,(cartesian_star_iff ..).mpr ?_⟩,R.injective.ne ac,R.injective.ne ad,R.injective.ne bc,R.injective.ne bd⟩
  have hh : q+p = a+b := funext ho
  have he : R q + R p = R a + R b := by rw [← map_add,← map_add,hh]
  exact ⟨(gap ..).trans qa,(gap ..).trans qb,(gap ..).trans qc,(gap ..).trans pa,(gap ..).trans pb,
    (gap ..).trans pd,congrFun he⟩
private def bucket {δ : Type*} (S : Finset Plane) (name : Plane → δ) (u : δ) := S.filter fun x => name x = u
private lemma bucket_width {δ : Type*} {S : Finset Plane} {K : ℕ} {name : Plane → δ}
    (cap : ∀ u, (S.filter fun x => name x = u).card ≤ K) (v : Finset Plane) :
    (S.filter (fun x => bucket S name (name x) = v)).card ≤ K := by
  let T := S.filter (fun x => bucket S name (name x) = v)
  rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
  · change T.card ≤ K; simp [h]
  refine (Finset.card_le_card ?_).trans (cap (name x))
  intro y hy
  obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hy
  obtain ⟨_,hx⟩ := Finset.mem_filter.mp hx
  have hby : y ∈ bucket S name (name y) := Finset.mem_filter.mpr ⟨hy,rfl⟩
  change y ∈ bucket S name (name x); rw [← hn.trans hx.symm]; exact hby
private lemma card_filter_inst {α : Type*} {E : Finset α} {P : α → Prop} {i j : DecidablePred P} {C : ℕ}
    (h : (@Finset.filter _ P i E).card ≤ C) : (@Finset.filter _ P j E).card ≤ C := by
  rw [Subsingleton.elim j i]; exact h
private lemma pull_width {A : Finset Plane} {U : Type*} (t : ℝ) {K : ℕ} (f : Plane → U)
    (hf : ∀ u, ((frameFinset t A).filter (fun x => f x = u)).card ≤ K) (u : U) :
    (A.filter (fun x => f ((rot t).symm x) = u)).card ≤ K := by
  refine (Finset.card_le_card_of_injOn (rot t).symm ?_ (rot t).symm.injective.injOn).trans (hf u)
  intro x hx
  obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨mem_frameFinset.mpr (by simpa only [LinearEquiv.apply_symm_apply] using hx),h⟩
private lemma pull_names {A : Finset Plane} {U : Type*} [DecidableEq U] (t : ℝ) (f : Plane → U) :
    (A.image (fun x => f ((rot t).symm x))).card ≤ ((frameFinset t A).image f).card := by
  apply Finset.card_le_card
  rintro n hn; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_image.mpr ⟨_,mem_frameFinset.mpr (by simpa using hx),rfl⟩
private lemma round_bill {K n J m : ℕ} (h : m ≤ J*(n/K)) : m*K ≤ J*n :=
  (Nat.mul_le_mul_right K h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
abbrev layoutFactor : ℕ := 300*10^25
theorem layout_of_cuts {n K r : ℕ} (hr : 0<r) (hscale : r^2 ≤ 4*(n/K)) (hK : 0<K)
    (A B : Finset Plane) (ha : A.card ≤ n) (hb : B.card ≤ n)
    (aCut : RawCut A K r) (bCut : RawCut B K r) : Nonempty (Layout A B n K layoutFactor) := by
  obtain ⟨t,h₁,h₂⟩ := (aCut.eventually_wall.and bCut.eventually_wall).exists
  obtain ⟨WA⟩ := h₁; obtain ⟨WB⟩ := h₂
  obtain ⟨M⟩ := namesData WA hK; obtain ⟨N⟩ := namesData WB hK
  let R := (rot t).symm
  let l := M.name ∘ R; let l' := N.name ∘ R
  let L := bucket A l ∘ l; let L' := bucket B l' ∘ l'
  have sa : (frameFinset t A).card/K ≤ n/K := Nat.div_le_div_right ((card_frameFinset ..).le.trans ha)
  have sb : (frameFinset t B).card/K ≤ n/K := Nat.div_le_div_right ((card_frameFinset ..).le.trans hb)
  have hat : (A.image L).card ≤ 3*cellBudget WA + (frameFinset t A).card/K :=
    (image_code (v := l) (bucket A l) (fun _ _ => rfl)).trans ((pull_names t M.name).trans M.card_names)
  have hbt : (B.image L').card ≤ 3*cellBudget WB + (frameFinset t B).card/K :=
    (image_code (v := l') (bucket B l') (fun _ _ => rfl)).trans ((pull_names t N.name).trans N.card_names)
  have qa := budget WA hr hscale; have qb := budget WB hr hscale
  refine ⟨⟨L,L',bucket_width (name := l) (pull_width t M.name (fun v => card_filter_inst (M.capacity hK v))),
    bucket_width (name := l') (pull_width t N.name (fun v => card_filter_inst (N.capacity hK v))),round_bill ?_,round_bill ?_,?_⟩⟩
  · dsimp only [layoutFactor]; omega
  · dsimp only [layoutFactor]; omega
  intro E c c' he link
  apply round_bill
  let a (q : Plane×Plane) := R q.1; let b (q : Plane×Plane) := R q.2
  have hsa q (hq : q ∈ E) : a q ∈ frameFinset t A := by
    apply mem_frameFinset.mpr; rw [show rot t (a q) = q.1 from LinearEquiv.apply_symm_apply ..]; exact (he q hq).1
  have hsb q (hq : q ∈ E) : b q ∈ frameFinset t B := by
    apply mem_frameFinset.mpr; rw [show rot t (b q) = q.2 from LinearEquiv.apply_symm_apply ..]; exact (he q hq).2
  have pv := product M N hr hscale sa sb E a b (R c) (R c') hsa hsb (fun q hq => reframe_pair t (link q hq))
  exact (image_code (v := fun q => (M.name (a q),N.name (b q))) (Prod.map (bucket A l) (bucket B l'))
    (fun _ _ => rfl)).trans (pv.trans_eq (by ring))
end Erdos104.TwinNames
