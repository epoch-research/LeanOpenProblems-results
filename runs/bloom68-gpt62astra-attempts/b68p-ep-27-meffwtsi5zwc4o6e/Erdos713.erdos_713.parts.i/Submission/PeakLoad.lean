import Submission.PeakFlags
import Submission.PeakPairs

/-! The load from enabled sorted pair tests. At a clean test on differently labelled
lines, all private witnesses of at least one of its contacts must project to the meet. -/

namespace E713.Peak
open Gate SimpleGraph Finset
noncomputable section
variable {F : Type*} [Field F] {k : ℕ}

/-- A whole width-`v` private batch of this test lies in a specified fibre. -/
def Forces (e : Placement k F) (pt : F × F) (t : Test k) : Prop :=
  ∃ (z : Port k) (ha : attached (.inr t) z),
    ∀ i : Fin (v k), proj e (witness (.inr t) z ha i) = pt

theorem unequal_test_forces (e : Placement k F) {pt : F × F} {t : Test k} (hc : Clean e t)
    {i j} (hi : i ∈ support t) (hj : j ∈ support t) (hij : label e i ≠ label e j)
    (hpi : BinaryInc pt (label e i)) (hpj : BinaryInc pt (label e j)) : Forces e pt t := by
  have he : proj e (center (.inr t)) = pt := binary_join_unique hij
    (clean_inc e hc hi).symm (clean_inc e hc hj).symm hpi.symm hpj.symm
  have h (l) (hl : l ∈ support t) (hbad : label e l ≠ proj e (anchor (.inr t))) : Forces e pt t := by
    refine ⟨contact t l,attached_contact hl,fun a => (witness_proj e (attached_contact hl) ?_ a).trans he⟩
    rwa [hc l hl]
  by_cases heq : label e i = proj e (anchor (.inr t))
  · exact h j hj (fun hx => hij (heq.trans hx.symm))
  · exact h i hi heq

theorem batch_forces (e : Placement k F) {pt : F × F} {p t} (hpt : ∀ l ∈ row p, BinaryInc pt (label e l))
    (ht : t ∈ batch k (label e) p) (hc : Clean e t) : Forces e pt t := by
  obtain ⟨⟨⟨i,j⟩,b⟩,hmem,rfl⟩ := mem_map.mp ht
  obtain ⟨⟨hi,hj⟩,hlt,hne⟩ := mem_unequalPairs.mp (mem_product.mp hmem).1
  have hs : support (pack k p ((i,j),b)) = {i,j} := by
    change (if i ∈ row p ∧ j ∈ row p ∧ i < j ∧ b.val < pairCount k p then {i,j} else ∅) = _
    exact if_pos ⟨hi,hj,hlt,b.isLt⟩
  apply unequal_test_forces e hc (i := i) (j := j) _ _ hne (hpt i hi) (hpt j hj) <;> simp [hs]

/-- Distinct tests supply disjoint private vertices, even if the particular contact
chosen to force their witnesses varies with the test. -/
theorem forced_capacity (e : Placement k F) (pt : F × F) (T : Finset (Test k))
    (hT : ∀ t ∈ T, Forces e pt t) : T.card * v k ≤ r k := by
  choose z ha hz using fun t : T => hT t.val t.prop
  let a (x : T × Fin (v k)) := witness (.inr x.1.val) (z x.1) (ha x.1) x.2
  have hinj : Function.Injective a := by
    rintro ⟨t,i⟩ ⟨t',i'⟩ he
    have htest : t = t' := Subtype.ext (Sum.inr.inj (witness_flag_eq he))
    subst t'
    exact Prod.ext rfl (witness_vars_eq he).2
  simpa using vertex_capacity e a hinj (fun x => hz x.1 x.2)

theorem two_batch_lower (e : Placement k F) {p q : Fin 7} (hpq : p ≠ q)
    (hp : Determined (label e) p) (hq : Determined (label e) q) :
    217*k^4 ≤ (batch k (label e) p ∪ batch k (label e) q).card := by
  have hd : Disjoint (batch k (label e) p) (batch k (label e) q) :=
    disjoint_left.mpr fun _ h₁ h₂ => hpq ((batch_role h₁).symm.trans (batch_role h₂))
  rw [card_union_of_disjoint hd]
  have h1 := batch_lower (k := k) hp
  have h2 := batch_lower (k := k) hq
  by_cases h5 : p = 5
  · have h5' : q ≠ 5 := fun h => hpq (h5.trans h.symm)
    simp only [if_pos h5, if_neg h5'] at h1 h2
    omega
  · simp only [if_neg h5] at h1
    by_cases h5' : q = 5
    · simp only [if_pos h5'] at h2
      omega
    · simp only [if_neg h5'] at h2
      omega

private theorem loads_incompatible {k : ℕ} (hk : 100 ≤ k) {n : ℕ}
    (hn : 217*k^4 ≤ n + 8*mu k) (hcap : n * v k ≤ r k) : False := by
  have h1 := (Nat.mul_le_mul_right (v k) hn).trans ((add_mul ..).le.trans (Nat.add_le_add_right hcap _))
  have h2 : 100 ≤ k ^ 2 := calc
    100 ≤ 100 ^ 2 := by decide
    _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
  have h3 : 1600 < 17*k^2 := by omega
  have h4 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos (by omega : 0 < k) 4)
  dsimp [v,mu,r] at h1
  nlinarith only [h1,h4]

/-- Concurrent points chosen at two determined roles cannot coincide. The worst
combined load is from a degree-three and the single degree-four role. -/
theorem determined_ne (e : Placement k F) (hk : 100 ≤ k) {p q : Fin 7} (hpq : p ≠ q)
    (hp : Determined (label e) p) (hq : Determined (label e) q) {x y : F × F}
    (hx : ∀ l ∈ row p, BinaryInc x (label e l)) (hy : ∀ l ∈ row q, BinaryInc y (label e l)) : x ≠ y := by
  classical
  rintro rfl
  let S := batch k (label e) p ∪ batch k (label e) q
  let T := S \ spoiled e
  have hT : ∀ t ∈ T, Forces e x t := by
    intro t ht
    obtain ⟨hs,hn⟩ := mem_sdiff.mp ht
    have hc : Clean e t := by simpa using hn
    rcases mem_union.mp hs with ht'|ht'
    · exact batch_forces e hx ht' hc
    · exact batch_forces e hy ht' hc
  have hs : S.card ≤ T.card + (spoiled e).card := by
    dsimp [T]; exact card_le_card_sdiff_add_card
  have hbad := spoiled_le e (by omega : 0 < k)
  have hcount : 217*k^4 ≤ S.card := two_batch_lower e hpq hp hq
  exact loads_incompatible hk (by omega : 217*k^4 ≤ T.card + 8*mu k) (forced_capacity e x T hT)

end
end E713.Peak
