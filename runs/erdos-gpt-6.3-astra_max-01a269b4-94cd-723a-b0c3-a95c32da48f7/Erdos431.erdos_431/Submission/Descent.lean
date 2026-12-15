import Submission.Iteration

/-!
# Clearing the dilation parameters

A dense system of simultaneous derivative-frequency incidences forces an
ordinary box constraint on the selected frequencies. In particular, the
number of possible errors only costs a power exponential in the dimension.
-/
namespace Erdos431.Cube
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {J ι K I : Type} [DecidableEq J] [Fintype J] [Field K]

def box (α : (J → K) → K) (f : I → K) (p : K) (h : J → K) (k : J → I) : K :=
  ∑ s ∈ (univ : Finset J).powerset, (-1:K)^#s * α (shift f p s h k)

def mixed (β : (J → I) → K) (k v : J → I) : K :=
  ∑ t ∈ (univ : Finset J).powerset, (-1:K)^#t * β (mix t k v)

private theorem cancel_faces {s : Finset J} (hs : s ≠ univ) (α : (J → K) → K)
    (f : I → K) (p : K) (h : J → K) (k v : J → I) :
    (∑ t ∈ (univ : Finset J).powerset, (-1:K)^#t * α (shift f p s h (mix t k v))) = 0 := by
  obtain ⟨j,hj,hjs⟩ := not_subset.mp (show ¬(univ : Finset J) ⊆ s from
    fun h ↦ hs (Subset.antisymm (subset_univ _) h))
  rw [← insert_erase hj,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  have hn : j ∉ t := fun h ↦ notMem_erase j univ (mem_powerset.mp ht h)
  change _ + (-1:K)^#(insert j t) * α (corner f p s (insert j t) (h,k,v)) = 0
  rw [drop_bit hjs,card_insert_of_notMem hn,pow_succ]
  simp [corner]

theorem mixed_box (α : (J → K) → K) (f : I → K) (p : K) (h : J → K) (k v : J → I) :
    mixed (box α f p h) k v = (-1:K)^Fintype.card J * alt α f p univ (h,k,v) := by
  simp only [mixed,box,mul_sum]
  rw [sum_comm,sum_eq_single univ]
  · simp only [alt,corner,mul_sum,card_univ]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  · intro s _ hs
    have ht := cancel_faces hs α f p h k v
    rw [← mul_zero ((-1:K)^#s),← ht,mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  · simp

variable [Fintype ι] [DecidableEq ι]

def reciprocal (p : Vertex ι → K) : K := ∑ i, walsh univ i / p i

abbrev Errors (J ι : Type) (E : Finset K) := Finset J → Vertex ι → ↥E

def offset (p : Vertex ι → K) {E : Finset K} (e : Errors J ι E) : K :=
  -(∑ i, walsh univ i / p i * (∑ t ∈ (univ : Finset J).powerset, (-1:K)^#t * (e t i).val)) /
    reciprocal p

theorem box_constraint {α : (J → K) → K} {f : I → K} {p : Vertex ι → K}
    {G : (J → K) → (J → I) → Prop} {E : Finset K} {β : (J → I) → K}
    (hg : ∀ h k, G h k → ∀ i, p i * box α f (p i) h k - β k ∈ E)
    (hp : ∀ i, p i ≠ 0) (hr : reciprocal p ≠ 0) (hj : Fintype.card J < Fintype.card ι)
    {h : J → K} {k v : J → I} (hx : Family α f p G univ (h,k,v)) :
    ∃ e : Errors J ι E, mixed β k v = offset p e := by
  let e : Errors J ι E := fun t i ↦ ⟨_,hg h _ (hx.1 t (subset_univ _)) i⟩
  have he (i : Vertex ι) : mixed β k v +
      (∑ t ∈ (univ : Finset J).powerset, (-1:K)^#t * (e t i).val) =
      p i * ((-1:K)^Fintype.card J * alt α f (p i) univ (h,k,v)) := by
    rw [← mixed_box]
    simp only [mixed,mul_sum,← sum_add_distrib,e]
    exact sum_congr rfl fun t _ ↦ by ring
  have hc := hx.2 univ (by simpa using hj)
  refine ⟨e,?_⟩
  unfold offset
  rw [eq_div_iff hr,← add_eq_zero_iff_eq_neg]
  unfold reciprocal
  rw [mul_sum,← sum_add_distrib]
  calc
    _ = (-1:K)^Fintype.card J * coeff (fun i ↦ alt α f (p i) univ (h,k,v)) univ := by
      unfold coeff; rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (mixed β k v),← mul_add,he,← mul_assoc,div_mul_cancel₀ _ (hp i)]
      ring
    _ = 0 := by rw [hc,mul_zero]

variable [Fintype K] [Fintype I] [Nonempty I]

theorem Dense.fix {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    {P : X → Y → Prop} {b : ℕ} (h : Dense (fun w : X × Y ↦ P w.1 w.2) b) :
    ∃ x, Dense (P x) b := by
  unfold Dense at *
  rw [Fintype.card_prod,Fintype.sum_prod_type,mul_sum] at h
  have hu : (∑ _x : X, Fintype.card Y) ≤ ∑ x, b * ∑ y, ind (P x y) := by simpa using h
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hu
  exact ⟨x,hx⟩

theorem Dense.witness {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {P : X → Prop} {b : ℕ} (h : Dense P b) {R : Y → X → Prop} (hR : ∀ x, P x → ∃ y, R y x) :
    ∃ y, Dense (R y) (b * Fintype.card Y) := by
  have hu : (∑ x, ind (P x)) ≤ ∑ y, ∑ x, ind (R y x) := by
    rw [sum_comm]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : P x
    · obtain ⟨y,hy⟩ := hR x hx
      have hs := single_le_sum (s := univ) (f := fun y ↦ ind (R y x))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ y)
      rwa [ind_pos hy,← ind_pos hx] at hs
    · rw [ind_neg hx]; exact Nat.zero_le _
  apply Dense.fix
  unfold Dense at *
  rw [Fintype.card_prod,Fintype.sum_prod_type,mul_comm b, mul_assoc]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ hu))

theorem Dense.ignore {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {P : X → Y → Prop} {b : ℕ} (h : Dense (fun x : X × Y ↦ P x.1 x.2) b) :
    Dense (fun x : X × Y × Z ↦ P x.1 x.2.1) b := by
  unfold Dense at *
  rw [Fintype.card_prod,Fintype.sum_prod_type] at h
  simp only [Fintype.card_prod,Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul,← mul_sum]
  rw [← mul_assoc,mul_comm _ (Fintype.card Z),mul_left_comm b]
  exact Nat.mul_le_mul_left _ h

variable [DecidableEq K] [NeZero (2:K)] {a b : ℕ}

/-- The final constraint is exact and holds on a large subset of the original
increment domain. No anchors occur in the conclusion. -/
theorem descent {V : Finset (J → K)} {α : (J → K) → K} {f : I → K} {p₀ : K} {p : ι → K}
    {G : (J → K) → (J → I) → Prop} {E : Finset K} {β : (J → I) → K} {R : (J → I) → Prop}
    (hL : Lines V α a) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : E.Nonempty)
    (hc : ∀ h k, G h k → Corners V f (affine p₀ p) h k)
    (hg : ∀ h k, G h k → ∀ i, affine p₀ p i * box α f (affine p₀ p i) h k - β k ∈ E)
    (hR : ∀ h k, G h k → R k)
    (hp : ∀ i, affine p₀ p i ≠ 0) (hr : reciprocal (affine p₀ p) ≠ 0)
    (hj : Fintype.card J < Fintype.card ι)
    (hd : Dense (fun x : (J → K) × (J → I) ↦ G x.1 x.2) b) :
    ∃ v c, Dense (fun k ↦ R k ∧ mixed β k v = c)
      (cost (2^Fintype.card ι) a b (Fintype.card J) * (#E^(2^Fintype.card ι))^(2^Fintype.card J)) := by
  classical
  have : Nonempty ↥E := he.to_subtype
  have h := iteration hL ha hb hc (hd.ignore (Z := J → I)) univ
  rw [card_univ] at h
  let D (w : (J → K) × (J → I)) (k : J → I) := Family α f (affine p₀ p) G univ (w.1,k,w.2)
  have hD : Dense (fun x : ((J → K) × (J → I)) × (J → I) ↦ D x.1 x.2) (cost
      (2^Fintype.card ι) a b (Fintype.card J)) := by
    unfold Dense Space at h
    unfold Dense D
    rw [Fintype.card_prod,Fintype.card_prod,mul_assoc]
    rw [Fintype.card_prod,Fintype.card_prod] at h
    simp only [Fintype.sum_prod_type] at h ⊢
    refine h.trans (le_of_eq (congrArg (_ * ·) (sum_congr rfl fun i _ ↦ ?_)))
    exact sum_comm
  obtain ⟨w,hw⟩ := hD.fix (P := D)
  let Q (e : Errors J ι E) (k : J → I) := R k ∧ mixed β k w.2 = offset (affine p₀ p) e
  have hk (k : J → I) (hx : D w k) : ∃ e, Q e k := by
    obtain ⟨e,he⟩ := box_constraint hg hp hr hj hx
    have hm : mix ∅ k w.2 = k := by funext i; simp [mix]
    have hv := hx.1 ∅ (empty_subset _)
    change G w.1 (mix ∅ k w.2) at hv
    rw [hm] at hv
    exact ⟨e,hR _ _ hv,he⟩
  obtain ⟨e,hu⟩ := hw.witness (R := Q) hk
  refine ⟨w.2,offset (affine p₀ p) e,?_⟩
  simpa only [Q,Errors,Vertex,Fintype.card_fun,Fintype.card_finset,Fintype.card_bool,
    Fintype.card_coe] using hu
end
end Erdos431.Cube
