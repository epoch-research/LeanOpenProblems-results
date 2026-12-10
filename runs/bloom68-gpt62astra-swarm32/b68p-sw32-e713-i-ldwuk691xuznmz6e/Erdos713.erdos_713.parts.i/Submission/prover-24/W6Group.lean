import Submission.GroupRigidity

/-!
# The finite group endgame for the W6 relation

For a corrected frame `F`, the hypotheses count exceptions only among good indices. Pairs are
ordered `(d,e)` and triples `(a,d,e)`; the difference is always `S e * (S d)⁻¹`.
The conclusion uses the same cardinal bounds as `Family.near_two_pow` but does not presume
that any of the individual frame elements approximately squares to one.
-/

noncomputable section
open Finset Function
open scoped Classical

namespace Rigidity
namespace Family

variable {I M : Type*} [Fintype I] [Group M] (F : Family I M)

/-- Difference with denominator `d` and numerator `e` (the order of the pair is `(d,e)`). -/
def w6Diff (d e : I) : M := F.S e * (F.S d)⁻¹

/-- Exceptional ordered good pairs for the commutation test at `i`. -/
def w6CommBad (i : I) : Finset (I × I) :=
  (F.good ×ˢ F.good).filter fun p ↦
    8 * F.e < F.d (F.S i * F.w6Diff p.1 p.2) (F.w6Diff p.1 p.2 * F.S i)

/-- Exceptional ordered good triples `(a,d,e)` for the W6 trilinear test. -/
def w6TriBad : Finset (I × I × I) :=
  (F.good ×ˢ (F.good ×ˢ F.good)).filter fun p ↦
    8 * F.e < F.d (F.w6Diff p.2.1 p.2.2 * F.S p.1) (F.S p.1 * (F.S p.2.2)⁻¹ * F.S p.2.1)

/-- A good difference is in the unrounded difference set, not just near an element of it. -/
private def diffRep (d e : F.good) : F.T :=
  ⟨F.w6Diff d e, F.mem_ts.mpr ⟨e,e.2,d,d.2,rfl⟩⟩

private lemma mk_diffRep (d e : F.good) :
    Quotient.mk F.sr (F.diffRep d e) = F.ofGoodQ e * (F.ofGoodQ d)⁻¹ := by
  apply Quotient.sound
  exact F.tMul_dist (F.ofGood e) (F.tInv (F.ofGood d))

/-- At most `4*e` is spent rounding each binary product. The gap then makes the equality exact. -/
private lemma mk_mul_eq_of_dist (x y z t : F.T)
    (h : F.d ((x:M)*y) ((z:M)*t) ≤ 12*F.e) :
    Quotient.mk F.sr x * Quotient.mk F.sr y = Quotient.mk F.sr z * Quotient.mk F.sr t := by
  apply Quotient.sound
  apply F.gap
  have hx := F.tMul_dist x y
  rw [F.symm _ (F.tMul x y)] at hx
  have hz := F.tMul_dist z t
  have h₁ := F.tri (F.tMul x y) ((x:M)*y) ((z:M)*t)
  have h₂ := F.tri (F.tMul x y) ((z:M)*t) (F.tMul z t)
  omega

private lemma commute_ratio_of_dist (i d e : F.good)
    (h : F.d (F.S i * F.w6Diff d e) (F.w6Diff d e * F.S i) ≤ 8*F.e) :
    Commute (F.ofGoodQ i) (F.ofGoodQ e * (F.ofGoodQ d)⁻¹) := by
  rw [← F.mk_diffRep d e]
  apply F.mk_mul_eq_of_dist (F.ofGood i) (F.diffRep d e) (F.diffRep d e) (F.ofGood i)
  change F.d (F.S i * F.w6Diff d e) (F.w6Diff d e * F.S i) ≤ 12*F.e
  omega

private lemma tri_eq_of_dist (a d e : F.good)
    (h : F.d (F.w6Diff d e * F.S a) (F.S a * (F.S e)⁻¹ * F.S d) ≤ 8*F.e) :
    F.ofGoodQ e * (F.ofGoodQ d)⁻¹ * F.ofGoodQ a =
      F.ofGoodQ a * (F.ofGoodQ e)⁻¹ * F.ofGoodQ d := by
  rw [← F.mk_diffRep d e]
  let t := F.tMul (F.ofGood a) (F.tInv (F.ofGood e))
  apply F.mk_mul_eq_of_dist (F.diffRep d e) (F.ofGood a) t (F.ofGood d)
  change F.d (F.w6Diff d e * F.S a) ((t:M)*F.S d) ≤ 12*F.e
  have ht : F.d (F.S a * (F.S e)⁻¹) t ≤ 4*F.e := F.tMul_dist (F.ofGood a) (F.tInv (F.ofGood e))
  have hh := F.tri (F.w6Diff d e * F.S a) (F.S a * (F.S e)⁻¹ * F.S d) ((t:M)*F.S d)
  rw [F.right] at hh
  omega

/-- Useful coarse bounds: good points cover over `7/8` of the index set and the corrected
quotient has size at most `5/4` of it. -/
private lemma w6_sizes (hsmall : 24*F.b < Fintype.card I) :
    7*Fintype.card I < 8*F.good.card ∧ 4*Fintype.card F.Q ≤ 5*Fintype.card I := by
  let n := Fintype.card I
  let q := Fintype.card F.Q
  change 24*F.b < n at hsmall
  change 7*n < 8*F.good.card ∧ 4*q ≤ 5*n
  have hbad : n - F.good.card ≤ F.b := F.few_bad
  constructor
  · omega
  · have hq : q*(n-2*F.b) ≤ n^2 := F.qcard_le
    have hh : 4*n ≤ 5*(n-2*F.b) := by omega
    have hh' : (4*q)*n ≤ (5*n)*n := calc
      _ = q*(4*n) := by ring
      _ ≤ q*(5*(n-2*F.b)) := Nat.mul_le_mul_left _ hh
      _ = 5*(q*(n-2*F.b)) := by ring
      _ ≤ 5*n^2 := Nat.mul_le_mul_left _ hq
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hh' (by omega)

/-- Averaging one coordinate of a filtered product. Twice the row-family size being at least
`n` allows a loss of just a factor of two in the failure fraction. -/
private lemma exists_light_row {α β : Type*} (s : Finset α) (t : Finset β)
    (bad : α → β → Prop) (hs : s.Nonempty) {n k m : ℕ} (hsize : n ≤ 2*s.card)
    (h : 2*k*((s ×ˢ t).filter fun p ↦ bad p.1 p.2).card ≤ n*m) :
    ∃ a ∈ s, k*(t.filter (bad a)).card ≤ m := by
  classical
  by_contra! hnone
  have hsum : s.card*m < k*((s ×ˢ t).filter fun p ↦ bad p.1 p.2).card := calc
    _ = ∑ _a ∈ s, m := by simp
    _ < ∑ a ∈ s, k*(t.filter (bad a)).card := sum_lt_sum_of_nonempty hs hnone
    _ = _ := by simp only [← mul_sum, card_filter, sum_product]
  have hbound := Nat.mul_le_mul_right m hsize
  nlinarith

/-- Any injection covering more than half a finite group meets each of its left translates. -/
private lemma meet_translate {A G : Type*} [Fintype A] [Group G] [Fintype G]
    (f : A → G) (hf : Injective f) (hdense : Fintype.card G < 2*Fintype.card A) (x : G) :
    ∃ u v : A, x * f u = f v := by
  classical
  let P := univ.image f
  let T := P.map (Equiv.mulLeft x).toEmbedding
  have hc : P.card = Fintype.card A := by simp [P, card_image_of_injective _ hf]
  have ht : T.card = P.card := by simp [T]
  have := card_union_add_card_inter P T
  have := card_le_univ (P ∪ T)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (P ∩ T).card by omega)
  obtain ⟨hP,hT⟩ := mem_inter.mp ha
  obtain ⟨v,_,hv⟩ := mem_image.mp hP
  obtain ⟨b,hb,he⟩ := mem_map.mp hT
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  exact ⟨u,v,he.trans hv.symm⟩

/-- A good row with at most `n/4` exceptions supplies a difference representation of *every*
quotient element with both indices nonexceptional. `ofGoodQ` is injective, so this only needs
the elementary majority/translate argument; no uniformity assumption on the difference map. -/
private lemma meet_light_row (hsmall : 24*F.b < Fintype.card I) (bad : I → Prop)
    (hbad : 4*(F.good.filter bad).card ≤ Fintype.card I) (x : F.Q) :
    ∃ u v : F.good, ¬bad u ∧ ¬bad v ∧ x * F.ofGoodQ u = F.ofGoodQ v := by
  classical
  let s := F.good.filter fun i ↦ ¬bad i
  let lift (i : s) : F.good := ⟨i,(mem_filter.mp i.2).1⟩
  have hinj : Injective (fun i : s ↦ F.ofGoodQ (lift i)) := by
    intro i j h
    exact Subtype.ext (congrArg (fun a : F.good ↦ (a : I)) (F.ofGoodQ_injective h))
  have hdense : Fintype.card F.Q < 2*Fintype.card s := by
    rw [Fintype.card_coe]
    have hsplit : (F.good.filter bad).card + s.card = F.good.card :=
      card_filter_add_card_filter_not bad
    obtain ⟨hg,hq⟩ := F.w6_sizes hsmall
    omega
  obtain ⟨u,v,huv⟩ := meet_translate _ hinj hdense x
  exact ⟨lift u, lift v, (mem_filter.mp u.2).2, (mem_filter.mp v.2).2, huv⟩

private lemma light_pair (hsmall : 24*F.b < Fintype.card I) (bad : I → I → Prop)
    (h : 8*((F.good ×ˢ F.good).filter fun p ↦ bad p.1 p.2).card ≤ (Fintype.card I)^2) :
    ∃ d ∈ F.good, 4*(F.good.filter (bad d)).card ≤ Fintype.card I := by
  apply exists_light_row F.good F.good bad ⟨_,F.base_good⟩ (n := Fintype.card I)
  · have := (F.w6_sizes hsmall).1; omega
  · simpa only [pow_two] using h

/-- If each good index commutes approximately with most good differences, the entire corrected
group commutes exactly. For a typical fixed denominator the acceptable numerators cover more
than half of the quotient, so their ratios exhaust it. -/
theorem w6_commutative (hsmall : 24*F.b < Fintype.card I)
    (hc : ∀ i : F.good, 16*(F.w6CommBad i).card ≤ (Fintype.card I)^2)
    (x y : F.Q) : Commute x y := by
  classical
  have central (i : F.good) (z : F.Q) : Commute (F.ofGoodQ i) z := by
    let bad (d e : I) := 8*F.e < F.d (F.S i * F.w6Diff d e) (F.w6Diff d e * F.S i)
    have hcount : 8*((F.good ×ˢ F.good).filter fun p ↦ bad p.1 p.2).card ≤ _ :=
      le_trans (Nat.mul_le_mul_right (F.w6CommBad i).card (by decide : 8 ≤ 16)) (hc i)
    obtain ⟨d,hd,hrow⟩ := F.light_pair hsmall bad (by simpa [bad] using hcount)
    obtain ⟨u,v,hu,hv,hmul⟩ := F.meet_light_row hsmall (bad d) hrow z
    let den : F.good := ⟨d,hd⟩
    have cu := F.commute_ratio_of_dist i den u (le_of_not_gt hu)
    have cv := F.commute_ratio_of_dist i den v (le_of_not_gt hv)
    have hcomm := cv.mul_right cu.inv_right
    rw [← hmul] at hcomm
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
      using hcomm
  refine Quotient.inductionOn x fun t ↦ ?_
  obtain ⟨e,he,d,hd,hde⟩ := F.mem_ts.mp t.2
  have h : t = F.diffRep ⟨d,hd⟩ ⟨e,he⟩ := Subtype.ext hde.symm
  rw [h, F.mk_diffRep]
  exact (central _ y).mul_left (central _ y).inv_left

/-- The relation `E D⁻¹ A = A E⁻¹ D` detects equal squares once `A` is central. -/
private lemma square_eq_of_w6 {G : Type*} [Group G] {A D E : G} (ha : Commute A (E⁻¹*D))
    (h : E*D⁻¹*A = A*E⁻¹*D) : E^2 = D^2 := by
  have h' : E*D⁻¹ = E⁻¹*D := mul_right_cancel (h.trans <| (mul_assoc ..).trans ha.eq)
  simpa [pow_two, mul_assoc] using congrArg (fun z ↦ E*z*D) h'

/-- The averaged trilinear identity forces *every* square in the corrected quotient to be one. -/
theorem w6_square_eq_one (hsmall : 24*F.b < Fintype.card I)
    (hc : ∀ i : F.good, 16*(F.w6CommBad i).card ≤ (Fintype.card I)^2)
    (ht : 16*F.w6TriBad.card ≤ (Fintype.card I)^3) (x : F.Q) : x^2 = 1 := by
  classical
  let bad (a : I) (p : I × I) :=
    8*F.e < F.d (F.w6Diff p.1 p.2 * F.S a) (F.S a * (F.S p.2)⁻¹ * F.S p.1)
  obtain ⟨a,ha,hpair⟩ := exists_light_row F.good (F.good ×ˢ F.good) bad ⟨_,F.base_good⟩
    (n := Fintype.card I) (k := 8) (m := (Fintype.card I)^2)
    (by have := (F.w6_sizes hsmall).1; omega) (by simpa only [w6TriBad, pow_succ', bad] using ht)
  obtain ⟨d,hd,hrow⟩ := F.light_pair hsmall (fun d e ↦ bad a (d,e)) hpair
  obtain ⟨u,v,hu,hv,hx⟩ := F.meet_light_row hsmall _ hrow x
  have square (e : F.good) (he : ¬bad a (d,e)) : (F.ofGoodQ e)^2 = (F.ofGoodQ ⟨d,hd⟩)^2 :=
    square_eq_of_w6 (F.w6_commutative hsmall hc _ _)
      (F.tri_eq_of_dist ⟨a,ha⟩ ⟨d,hd⟩ e (le_of_not_gt he))
  exact mul_right_cancel (calc
    x^2 * (F.ofGoodQ u)^2 = (x * F.ofGoodQ u)^2 := ((F.w6_commutative hsmall hc x _).mul_pow 2).symm
    _ = (F.ofGoodQ v)^2 := by rw [hx]
    _ = (F.ofGoodQ u)^2 := (square v hv).trans (square u hu).symm
    _ = 1 * (F.ofGoodQ u)^2 := by simp)

/-- **Finite W6 order rigidity.** A separated almost-translation frame with fewer than `n/24`
outliers, at most `n²/16` commutation failures per good index and at most `n³/16` trilinear
failures admits a corrected elementary abelian 2-group of nearly the same size. Here a failure
means that the specified bi-invariant distance exceeds `8*F.e`. -/
theorem w6_two_pow (hsmall : 24*F.b < Fintype.card I)
    (hc : ∀ i : F.good, 16*(F.w6CommBad i).card ≤ (Fintype.card I)^2)
    (ht : 16*F.w6TriBad.card ≤ (Fintype.card I)^3) :
    ∃ k : ℕ, Fintype.card I - F.b ≤ 2^k ∧
      2^k*(Fintype.card I - 2*F.b) ≤ (Fintype.card I)^2 := by
  have hp : IsPGroup 2 F.Q := fun x ↦ ⟨1, by simpa using F.w6_square_eq_one hsmall hc ht x⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, Fintype.card F.Q = 2^k := by
    simpa only [Nat.card_eq_fintype_card] using hp.exists_card_eq
  refine ⟨k,?_,hk ▸ F.qcard_le⟩
  have := F.good_le_qcard; have := F.few_bad; omega

end Family
end Rigidity

#print axioms Rigidity.Family.w6_two_pow
