import Submission.Proof.PacketStrataDescent
import Submission.Proof.PacketStrataPhysical

/-! # Actual pair multiplicity and all terminal costs
Bound distinct centers on the three specialized walls by `ThreeCarriers`.
A fixed pin can repeat in many tuples; its cost is controlled by pairing
with a *different physical role*, not by declaring the tuples distinct. -/
namespace PacketStrata.Physical
noncomputable section
open Finset Audit104 MesoPack
open scoped Classical
variable {k : ℕ}

abbrev Graph (k : ℕ) := World (full k) 2

def Marked (G : Graph k) := (∀ i ∈ G.rows, Proper (G.w i)) ∧
    ∀ j, Set.InjOn (fun i ↦ hub (G.w i) j) G.rows

/-- The first pair may be ANY two physical roles at the same position. -/
theorem pair_two {I : Type} (w : I → Row k) (S : Finset I) (j : Fin k) (a t : Role) (ne : a ≠ t)
    (p q : ℂ) (ok : ∀ i ∈ S, Proper (w i)) (inj : Set.InjOn (fun i ↦ hub (w i) j) S)
    (x : ∀ i ∈ S, pin (w i) a j=p) (y : ∀ i ∈ S, pin (w i) t j=q) : S.card ≤ 2 := by
  apply (card_le_card_of_injOn (fun i ↦ hub (w i) j) (t := PairRoots.choices p q) ?_ inj).trans (PairRoots.card_choices_le ..)
  intro i hi; rw [← x i hi,← y i hi]; apply PairRoots.mem_choices_of_unit ((ok i hi).2.1 j |>.ne ne)
  · exact (dist_eq_norm ..).symm.trans ((ok i hi).1 a j)
  · exact (dist_eq_norm ..).symm.trans ((ok i hi).1 t j)

/-- Full-state codegree in all three pair projections, even for nonsimple
pools. This implication uses one nominated center and its two proper pins. -/
theorem state_two {I : Type} (w : I → Row k) (S : Finset I) (j : Fin k) (a t : Role) (ne : a ≠ t)
    (x : full k a → ℝ) (y : full k t → ℝ) (ok : ∀ i ∈ S, Proper (w i)) (inj : Set.InjOn (fun i ↦ hub (w i) j) S) :
    (S.filter fun i ↦ state (full k) (w i) a=x ∧ state (full k) (w i) t=y).card ≤ 2 := by
  apply pair_two w _ j a t ne (statePoint a j x) (statePoint t j y) (fun i h ↦ ok i (mem_filter.mp h).1) (inj.mono (filter_subset ..))
  · intro i hi; exact congrArg (statePoint a j) (mem_filter.mp hi).2.1
  · intro i hi; exact congrArg (statePoint t j) (mem_filter.mp hi).2.2

/-- Physical pin-list bound at *every* position, with no injectivity from
pin to tuple. -/
theorem pin_size (G : Graph k) (S : Finset G.I) (sub : S ⊆ G.rows) (j : Fin k) (a : Role) :
    (S.image fun i ↦ pin (G.w i) a j).card ≤ G.n := by
  let X := G.rows.image fun i ↦ state (full k) (G.w i) a
  have incl : (S.image fun i ↦ pin (G.w i) a j) ⊆ X.image (statePoint a j) := by
    intro z hz; obtain ⟨i,hi,ei⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem_image_of_mem (fun i ↦ state (full k) (G.w i) a) (sub hi),ei⟩
  exact (card_le_card incl).trans (card_image_le.trans (G.size a))

private theorem fixed_feature (G : Graph k) (hg : Marked G) (hn : 0 < G.n) (j : Fin k) (f : Feature)
    (S : Finset G.I) (sub : S ⊆ G.rows) (z : ℂ) (eq : ∀ i ∈ S, feature f (G.w i) j = z) : S.card ≤ 2*G.n := by
  rcases f with a|(_|_)
  · let t : Role := if a=0 then 1 else 0
    have ne : a ≠ t := by fin_cases a <;> decide
    apply (card_le_mul_card_image S 2 (f := fun i ↦ pin (G.w i) t j) ?_).trans (Nat.mul_le_mul_left _ (pin_size G S sub j t))
    intro q _; let A := S.filter fun i ↦ pin (G.w i) t j = q
    have le : A ⊆ G.rows := (filter_subset ..).trans sub
    exact pair_two G.w A j a t ne z q (fun i hi ↦ hg.1 i (le hi)) ((hg.2 j).mono le)
      (fun i hi ↦ eq i (mem_filter.mp hi).1) (fun _ hi ↦ (mem_filter.mp hi).2)
  · have h : S.card ≤ 1 := card_le_one.mpr (fun i hi t ht ↦ hg.2 j (sub hi) (sub ht) ((eq i hi).trans (eq t ht).symm))
    omega
  · apply (card_le_card_of_injOn (fun i ↦ pin (G.w i) 2 j) (t := S.image fun i ↦ pin (G.w i) 2 j) (fun i hi ↦ mem_image_of_mem _ hi) ?_).trans
      ((pin_size G S sub j 2).trans (by omega))
    intro i hi t ht he; apply hg.2 j (sub hi) (sub ht)
    have e : hub (G.w i) j - pin (G.w i) 2 j = hub (G.w t) j - pin (G.w t) 2 j := (eq i hi).trans (eq t ht).symm
    dsimp only at he; rw [he] at e; exact sub_left_inj.mp e

private theorem leaf_bound {b} (c : Leaf k b) : ∃ C : ℕ, ∀ (G : Graph k), Marked G → 0 < G.n → ∀ p S,
    S ⊆ G.rows → (∀ i ∈ S, c.hit p (G.w i)) → (S.card:ℝ) ≤ C*mass 0 G.n := by
  rcases c with ⟨j,C⟩|⟨j,f,C⟩
  · let d := univ.sup (fun a ↦ (C a).degree)
    refine ⟨ThreeCarriers.price d,?_⟩; intro G hg _ p S sub hit
    rcases S.eq_empty_or_nonempty with he|⟨e,he⟩
    · subst S; simp only [card_empty,Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let W a := (C a).poly p
    let P a := S.image (fun i ↦ pin (G.w i) a j)
    let h i := hub (G.w i) j
    have used : ∀ x ∈ S.image h, ThreeCarriers.Admits W P x := by
      intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; have ok := hg.1 i (sub hi)
      exact ⟨fun a ↦ pin (G.w i) a j,ok.2.1 j,fun a ↦ ⟨mem_image_of_mem _ hi,(hit i hi a).2,ok.1 a j⟩⟩
    have r := ThreeCarriers.admitting_subset (d := d) W (fun a ↦ (hit e he a).1) (fun a ↦ ((C a).deg p).trans (le_sup (f := fun a ↦ (C a).degree) (mem_univ a)))
      P (fun a ↦ pin_size G S sub j a) _ used
    rw [card_image_of_injOn ((hg.2 j).mono sub)] at r
    simpa only [mass,show rate 0=(11:ℝ)/6 by norm_num [rate]] using r
  · let d := (C 0).degree*(C 1).degree
    refine ⟨2*d,?_⟩; intro G hg hn p S sub hit
    let Z := (((C 0).roots p) ×ˢ ((C 1).roots p)).image fun z ↦ Complex.mk z.1 z.2
    have hz : Z.card ≤ d := card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul (Code.roots_card ..) (Code.roots_card ..)))
    have inZ (i) (hi : i ∈ S) : feature f (G.w i) j ∈ Z := by
      let z := feature f (G.w i) j
      exact mem_image.mpr ⟨(z.re,z.im),mem_product.mpr ⟨Code.mem_roots (hit i hi 0),Code.mem_roots (hit i hi 1)⟩,rfl⟩
    have nbound : S.card ≤ 2*G.n*Z.card := by
      apply card_le_mul_card_image_of_maps_to inZ; intro z _
      apply fixed_feature G hg hn j f _ ((filter_subset ..).trans sub) z (fun _ hi ↦ (mem_filter.mp hi).2)
    have sz : (S.card:ℝ) ≤ (2*d:ℕ)*G.n := by exact_mod_cast nbound.trans ((Nat.mul_le_mul_left _ hz).trans_eq (by ring))
    apply sz.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)); unfold mass
    conv_lhs => rw [← Real.rpow_one (G.n:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn); norm_num [rate]

/-- The numerical endgame is proved, not an input to the generic contract. -/
def terminals (k : ℕ) : Terminals (full k) 2 Marked where
  Tag := Leaf k
  countable _ _ := inferInstance
  hit := Leaf.hit
  regular := leaf_regular
  bound := leaf_bound

end
end PacketStrata.Physical
