import Submission.Proof.FollowLocalClient
import Submission.Proof.FollowLocalSum

/-!
# Site-indexed aggregate pricing for `PoleLayer.Table`

The list of marks and its three pair-linear projections are physical. The *one*
mixed-site count at a place controls all three side counts there. Throughout,
prices are computed on the original pin portfolio `S`, which may be larger
than the pins of this table. No new place, site, or conjugate is selected.
-/

namespace Audit104.FollowLocal
open Audit104.Height Audit104.PoleLayer Finset
open scoped Classical
noncomputable section
variable {k F I H : Type*} [Field k] [Field F] [Algebra k F]

inductive Side | pq | pr | qr deriving DecidableEq

instance : Fintype Side := ⟨{.pq,.pr,.qr}, fun a ↦ by cases a <;> simp⟩

def sideKey (T : Table I H) : H × Side → I × I
  | (e,.pq) => (T.p e, T.q e)
  | (e,.pr) => (T.p e, T.r e)
  | (e,.qr) => (T.q e, T.r e)

private theorem sideKey_injective (T : Table I H) : Function.Injective (sideKey T) := by
  have hpq (u v : H) : T.p u ≠ T.q v := fun he ↦ disjoint_left.mp T.hl (T.p_mem u) (he ▸ T.q_mem v)
  have hqr (u v : H) : T.q u ≠ T.r v := fun he ↦ disjoint_left.mp T.lr (T.q_mem u) (he ▸ T.r_mem v)
  rintro ⟨u,a⟩ ⟨v,b⟩ he
  cases a <;> cases b
  · rw [T.pq_inj he]
  · exact (hqr u v (congrArg Prod.snd he)).elim
  · exact (hpq u v (congrArg Prod.fst he)).elim
  · exact (hqr v u (congrArg Prod.snd he.symm)).elim
  · rw [T.pr_inj he]
  · exact (hpq u v (congrArg Prod.fst he)).elim
  · exact (hpq v u (congrArg Prod.fst he.symm)).elim
  · exact (hpq v u (congrArg Prod.fst he.symm)).elim
  · rw [T.qr_inj he]

private theorem side_mem (T : Table I H) (u : H × Side) : sideKey T u ∈ T.pins.offDiag := by
  rcases u with ⟨e,a⟩
  have p : T.p e ∈ T.pins := mem_union_left _ (T.p_mem e)
  have q : T.q e ∈ T.pins := mem_union_right _ (T.q_end e)
  have r : T.r e ∈ T.pins := mem_union_right _ (T.r_end e)
  cases a with
  | pq => exact mem_offDiag.mpr ⟨p,q,fun (he : T.p e = T.q e) ↦ disjoint_left.mp T.hl (T.p_mem e) (he ▸ T.q_mem e)⟩
  | pr => exact mem_offDiag.mpr ⟨p,r,fun (he : T.p e = T.r e) ↦ disjoint_left.mp T.hr (T.p_mem e) (he ▸ T.r_mem e)⟩
  | qr => exact mem_offDiag.mpr ⟨q,r,T.qr_ne e⟩

variable [Fintype H] (T : Table I H) (S : Finset I) (pin : I → Point F) (site : H → Point F)

/-- All unequal-spoke-order marks; no view from a particular hub is selected in this count. -/
def mixedSites (P : Place k F) := univ.filter (T.Mixed (fun (v : Place k F) e i ↦ v.ord (spoke (pin i) (site e))) P)

private theorem mixed_of_nonzero (bars : Bars T pin site) (P : Place k F) (a : H × Side)
    (hk : turn P (pin (sideKey T a).1) (pin (sideKey T a).2) (site a.1) ≠ 0) : a.1 ∈ mixedSites T pin site P := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rintro ⟨h₁,h₂⟩; dsimp only at h₁ h₂
  apply hk
  rcases a with ⟨e,b⟩
  cases b with
  | pq => exact (turn_eq P (bars.hub e) (bars.left e)).trans (sub_eq_zero.mpr h₁)
  | pr => exact (turn_eq P (bars.hub e) (bars.right e)).trans (sub_eq_zero.mpr (h₁.trans h₂))
  | qr => exact (turn_eq P (bars.left e) (bars.right e)).trans (sub_eq_zero.mpr h₂)

/-- Formula (3), quantitatively and directly on the marks. If only `M` sites at
any one place have unequal orders, the exceptional part has coefficient
`18 M n / (β A²)`. `weight` is the sum of the two coordinate heights on `S`. -/
theorem table_binary_estimate_all [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (hS : T.pins ⊆ S) (sep : Separated S pin) (bars : Bars T pin site)
    (A : ℕ) (β : ℝ) (hA : 0 < A) (hAn : A ≤ S.card) (hβ : 0 < β) (hhalf : β < 1/2)
    (M : ℕ) (mix : ∀ v : Place k F, (mixedSites T pin site v).card ≤ M) :
    ∑ᶠ v : Place k F, ∑ e : H, ∑ a : Side,
        edgeError v S pin A β (sideKey T (e,a)).1 (sideKey T (e,a)).2 (site e) ≤
      (8*β*S.card + 24*(A : ℝ) + 18*M*S.card/(β*(A : ℝ)^2)) * weight k S pin := by
  let D := (univ : Finset H) ×ˢ (univ : Finset Side)
  let E := D.image (sideKey T)
  let f := Function.extend (sideKey T) (fun u : H × Side ↦ site u.1) (fun _ ↦ (⟨0,0⟩ : Point F))
  have he (a : H × Side) : f (sideKey T a) = site a.1 := (sideKey_injective T).extend_apply ..
  have hs : E ⊆ S.offDiag := by
    intro ij hij
    obtain ⟨a, _, rfl⟩ := mem_image.mp hij
    obtain ⟨hl,hr,hn⟩ := mem_offDiag.mp (side_mem T a)
    exact mem_offDiag.mpr ⟨hS hl, hS hr, hn⟩
  have hb (ij : I × I) (hij : ij ∈ E) : Bar (pin ij.1) (f ij) ∧ Bar (pin ij.2) (f ij) := by
    obtain ⟨⟨e,a⟩,_,rfl⟩ := mem_image.mp hij
    rw [he]; cases a
    · exact ⟨bars.hub e,bars.left e⟩
    · exact ⟨bars.hub e,bars.right e⟩
    · exact ⟨bars.left e,bars.right e⟩
  have hc (v : Place k F) : (mixedEdges v pin E f).card ≤ 3*M := by
    let B := mixedSites T pin site v ×ˢ (univ : Finset Side)
    have hsub : mixedEdges v pin E f ⊆ B.image (sideKey T) := by
      intro ij hij
      obtain ⟨hij,hk⟩ := mem_filter.mp hij
      obtain ⟨a, _, rfl⟩ := mem_image.mp hij
      rw [he] at hk
      exact mem_image.mpr ⟨a,mem_product.mpr ⟨mixed_of_nonzero T pin site bars v a hk, mem_univ _⟩,rfl⟩
    have h := (card_le_card hsub).trans card_image_le
    change _ ≤ (mixedSites T pin site v ×ˢ (univ : Finset Side)).card at h
    rw [card_product, card_univ, show Fintype.card Side = 3 by decide] at h
    have := mix v; omega
  have hr (v : Place k F) : errorSum v S pin A β E f = ∑ e : H, ∑ a : Side,
      edgeError v S pin A β (sideKey T (e,a)).1 (sideKey T (e,a)).2 (site e) := by
    unfold errorSum E; rw [sum_image (sideKey_injective T).injOn]; simp only [he, D, sum_product]
  have h := binary_estimate_all k S pin A β E f sep hs hA hAn hβ hhalf hb (3*M) hc
  simp only [hr, Nat.cast_mul, Nat.cast_ofNat] at h
  apply h.trans_eq; ring

/-- At a usable hub a single dirty partner can spoil the mark. Charge the hub's
*full mass* once, not a partner's price or just the number of spoiled sites. -/
def spoiledMass (P : Place k F) (A : ℕ) (β : ℝ) (e : H) : ℕ :=
  let i := T.p e
  let clean := NativeClean P (tolerance P β (pin i)) (pin i)
  if Active P S pin A β i ∧ (¬ clean (pin (T.q e)) ∨ ¬ clean (pin (T.r e))) then mass P (pin i) else 0

/-- The additional dirty-incidence assertion at the end of Branches §1. No
mixed-site bound, bars or separation needed for this charge. -/
theorem sum_spoiledMass_le [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F] (hS : T.pins ⊆ S) (A : ℕ) (β : ℝ)
    (V : Finset (Place k F)) : ∑ v ∈ V, ∑ e, spoiledMass T S pin v A β e ≤ 4*A*weight k S pin := by
  have hv (v : Place k F) : ∑ e, spoiledMass T S pin v A β e ≤ 4*A*∑ i ∈ S, mass v (pin i) := by
    let cost (i j : I) := if Active v S pin A β i ∧ ¬ NativeClean v (tolerance v β (pin i)) (pin i) (pin j)
      then mass v (pin i) else 0
    have hpair (m : H → I) (hm : ∀ e, m e ∈ T.pins) (hinj : Function.Injective (fun e ↦ (T.p e,m e))) :
        ∑ e, cost (T.p e) (m e) ≤ 2*A*∑ i ∈ S, mass v (pin i) := by
      calc
        _ = ∑ ij ∈ univ.image (fun e ↦ (T.p e,m e)), cost ij.1 ij.2 := by rw [sum_image hinj.injOn]
        _ ≤ ∑ ij ∈ S ×ˢ S, cost ij.1 ij.2 := by
          apply sum_le_sum_of_subset; rintro _ hij; obtain ⟨e,_,rfl⟩ := mem_image.mp hij
          exact mem_product.mpr ⟨hS (mem_union_left _ (T.p_mem e)), hS (hm e)⟩
        _ ≤ _ := by
          rw [sum_product, mul_sum]; apply sum_le_sum; intro i hi
          by_cases hu : Active v S pin A β i
          · simp only [cost, hu, true_and, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero]
            exact Nat.mul_le_mul_right _ (dirty_count v S pin hi hu)
          · simp [cost, hu]
    have he (e : H) : spoiledMass T S pin v A β e ≤ cost (T.p e) (T.q e) + cost (T.p e) (T.r e) := by
      unfold spoiledMass cost; dsimp only; split_ifs <;> grind
    have hh := sum_le_sum (s := univ) fun e _ ↦ he e
    rw [sum_add_distrib] at hh
    have hq := hpair T.q (fun e ↦ mem_union_right _ (T.q_end e)) T.pq_inj
    have hr := hpair T.r (fun e ↦ mem_union_right _ (T.r_end e)) T.pr_inj
    linarith
  have hc := sum_le_sum (s := V) fun v _ ↦ hv v
  rw [← mul_sum] at hc
  apply hc.trans (Nat.mul_le_mul_left _ ?_)
  rw [sum_comm]; apply sum_le_sum; intro i _
  unfold mass; rw [sum_add_distrib]
  exact Nat.add_le_add (sum_pole_le_height k V (pin i).x) (sum_pole_le_height k V (pin i).y)

end
end Audit104.FollowLocal
