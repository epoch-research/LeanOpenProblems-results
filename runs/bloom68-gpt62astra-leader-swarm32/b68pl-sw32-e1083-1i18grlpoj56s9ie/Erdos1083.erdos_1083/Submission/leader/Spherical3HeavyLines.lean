import Submission.HopfClassInterface
import Submission.HopfPartitionPinned

/-!
# A square-root cap on great-circle occupancy in the unit three-sphere

This is the finite point-pruning input to three-dimensional spherical localization. It
uses the original `distinctDistances` function and actual rank-two real subspaces. Under
a strict `2/3` distance deficit, the displayed numerical cutoff eventually holds.
-/
namespace Erdos1083.Spherical3HeavyLines

open Matrix Hopf4 HopfFiberMass Module

/-- Increase a smaller subspace to the desired dimension, keeping the ambient space. -/
private lemma enlarge (U : Submodule ℝ (E 4)) (k : ℕ) (hk : k ≤ 4) (hlo : finrank ℝ U ≤ k) :
    ∃ V : Submodule ℝ (E 4), U ≤ V ∧ finrank ℝ V = k := by
  induction k with
  | zero => exact ⟨U,le_rfl,by omega⟩
  | succ k ih =>
    by_cases hd : finrank ℝ U = k+1
    · exact ⟨U,le_rfl,hd⟩
    obtain ⟨V,hUV,hkV⟩ := ih (by omega) (by omega)
    obtain ⟨v,hv⟩ := V.exists_of_finrank_lt (by simpa [hkV] using (show k < 4 by omega))
    have e : v ∉ V := by simpa only [one_smul] using hv 1 one_ne_zero
    exact ⟨V ⊔ Submodule.span ℝ {v},hUV.trans le_sup_left,(Submodule.finrank_sup_span_singleton e).trans (by simp [hkV])⟩

/-- An inner-product palette for a unit cloud, including the value one on the diagonal. -/
private noncomputable def palette (P : Finset (E 4)) : Finset ℝ :=
  insert 1 ((distanceSet P).image fun r ↦ 1-r^2/2)

private lemma palette_size (P : Finset (E 4)) : (palette P).card ≤ distinctDistances P + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private lemma inner_mem_palette (P : Finset (E 4)) (hu : ∀ x ∈ P, ‖x‖ = 1)
    {x y : E 4} (hx : x ∈ P) (hy : y ∈ P) : inner ℝ x y ∈ palette P := by
  classical
  by_cases he : x = y
  · subst y; simp [palette,hu x hx]
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr ⟨dist x y,Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr
      ⟨hx,hy,he⟩,rfl⟩,?_⟩
    rw [dist_eq_norm,norm_sub_sq_real,hu x hx,hu y hy]; ring

/-- Absolute constant in the finite pruning criterion; no unspecified geometric
or incidence-theory constants occur. -/
abbrev cutoff : ℕ := max 1048576000 (96*massConstant)

open Classical in
/-- If `cutoff*(s+2)^3<n²`, at least half the points of a unit cloud in ℝ⁴ can be
retained with at most `⌊√n⌋` retained points on every great circle of the 3-sphere.
The bound holds on any linear subspace of dimension at most two; the loss estimate
before simplification is proportional to `(s+1)^3/n`. -/
theorem prune (P : Finset (E 4)) (hu : ∀ x ∈ P, ‖x‖ = 1)
    (hgap : cutoff * (distinctDistances P + 2)^3 < P.card^2) :
    ∃ Q ⊆ P, P.card ≤ 2*Q.card ∧
      P.card * (P.card-Q.card) ≤ 48 * massConstant * (distinctDistances P + 1)^3 ∧
      ∀ U : Submodule ℝ (E 4), finrank ℝ U ≤ 2 →
        (Q.filter fun q ↦ q ∈ U).card ≤ P.card.sqrt := by
  classical
  let A := P.image (WithLp.ofLp : E 4 → V 4)
  have hA : A.card = P.card := Finset.card_image_of_injective _ (WithLp.ofLp_injective 2)
  let m := P.card.sqrt+1
  have hmn : P.card < m^2 := Nat.lt_succ_sqrt' _
  have hg : 1048576000 * ((palette P).card+1)^3 < m^4 := calc
    _ ≤ cutoff * (distinctDistances P+2)^3 := by
      exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (by have := palette_size P; omega) 3)
    _ < P.card^2 := hgap
    _ ≤ (m^2)^2 := Nat.pow_le_pow_left hmn.le _
    _ = m^4 := by ring
  obtain ⟨T,hT,hLoss,hBags⟩ := HopfFiberMass.prune_of_palette partition pinned A (by
    intro z hz; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← inner_eq_dot p p,real_inner_self_eq_norm_sq,hu p hp]; norm_num) (palette P) (by
    intro z hz z' hz'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz'
    rw [← inner_eq_dot p q]; exact inner_mem_palette P hu hp hq) hg
  let Q := T.image (WithLp.toLp 2)
  have hQ : Q.card = T.card := Finset.card_image_of_injective _ (WithLp.toLp_injective 2)
  have hQP : Q ⊆ P := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hT hz)
    exact hp
  rw [hA, ← hQ] at hLoss
  have hloss' : P.card*(P.card-Q.card) ≤ 48 * massConstant * (distinctDistances P + 1)^3 := calc
    _ ≤ m^2*(P.card-Q.card) := Nat.mul_le_mul_right _ hmn.le
    _ ≤ 48 * (massConstant * (palette P).card^3) := hLoss
    _ ≤ 48 * (massConstant * (distinctDistances P + 1)^3) := by gcongr; exact palette_size P
    _ = _ := by ring
  have hhalf : P.card ≤ 2 * Q.card := by
    have hQle := Finset.card_mono hQP
    have hd : 96 * massConstant * (distinctDistances P+1)^3 ≤
        cutoff * (distinctDistances P+2)^3 := by
      exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (by omega) _)
    have hx : P.card * (2*(P.card-Q.card)) < P.card * P.card := by
      have e := hd.trans_lt hgap
      nlinarith
    have hp : 0 < P.card := by by_contra! e; simp_all
    have := (Nat.mul_lt_mul_left hp).mp hx
    omega
  refine ⟨Q,hQP,hhalf,hloss',?_⟩
  intro U hU
  obtain ⟨V,hUV,hV⟩ := enlarge U 2 (by decide) hU
  let F := Frame.ofPlane V hV
  have hi : (Q.filter fun x ↦ x ∈ U).card ≤ (bag T F).card := by
    apply Finset.card_le_card_of_injOn WithLp.ofLp _ (WithLp.ofLp_injective 2).injOn
    intro x hx
    obtain ⟨hxQ,hxU⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxQ
    obtain ⟨t,eq,_⟩ := exists_point_ofPlane V hV _ (hUV hxU)
    exact Finset.mem_filter.mpr ⟨hy,t,eq⟩
  exact Nat.lt_succ_iff.mp (hi.trans_lt (hBags F))

end Erdos1083.Spherical3HeavyLines
