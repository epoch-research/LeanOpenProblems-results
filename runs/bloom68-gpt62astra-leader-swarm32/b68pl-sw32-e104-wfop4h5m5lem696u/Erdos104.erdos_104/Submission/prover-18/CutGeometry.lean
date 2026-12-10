import Submission.HalfspaceVertex

/-! # Small sampled hyperplane certificates for occupied sign cells -/

namespace Erdos104.CutGeometry
noncomputable section
open Set Finset Filter HalfspaceVertex
open scoped Topology

variable {I V J : Type*}

/-- A strictly positive convex combination of *all* listed points. -/
def PositiveCombo [Fintype J] [AddCommGroup V] [Module ℝ V] (v : J → V) (x : V) : Prop :=
  ∃ w : J → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • v j = x

section Representation
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite I]

omit [FiniteDimensional ℝ V] [Finite I] in
private theorem convex_poly (H : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Convex ℝ (poly H b) := by
  intro x hx y hy c e hc he h i
  simp only [map_add, map_smul, smul_eq_mul]
  calc c * H i x + e * H i y ≤ c * b i + e * b i := by gcongr <;> first | exact hx i | exact hy i
       _ = b i := by rw [← add_mul, h, one_mul]

/-- A compact polyhedron is covered by the relative interiors of simplexes of sparse
certified vertices; a different small simplex may be used at each point. -/
theorem compact_certificate (H : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) {x : V}
    (hx : x ∈ poly H b) (hk : IsCompact (poly H b)) :
    ∃ r ≤ Module.finrank ℝ V + 1, ∃ S : Fin r → Finset I,
      (∀ j, (S j).card ≤ Module.finrank ℝ V) ∧
      (∀ j, meet H b (S j) ∈ poly H b) ∧ PositiveCombo (fun j => meet H b (S j)) x := by
  have hcl := Set.Finite.isClosed_convexHull ℝ (finite_extreme H b)
  have hh := closure_convexHull_extremePoints hk (convex_poly H b)
  rw [hcl.closure_eq] at hh
  have hx' : x ∈ convexHull ℝ ((poly H b).extremePoints ℝ) := hh.symm ▸ hx
  obtain ⟨κ,inst,z,w,hz,ha,hw,hs,hs'⟩ := eq_pos_convex_span_of_mem_convexHull hx'
  choose Q hQ he hu using fun i : κ => vertex_certificate H b (hz (Set.mem_range_self i))
  have ev (i : κ) : meet H b (Q i) = z i := meet_eq H b _ (he i) (hu i)
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    fun j => Q (e j), fun j => hQ _, fun j => ?_, fun j => w (e j), fun j => hw _, ?_, ?_⟩
  · rw [ev]; exact (hz (Set.mem_range_self _)).1
  · exact (Equiv.sum_comp e w).trans hs
  · simp only [ev]; exact (Equiv.sum_comp e (fun i => w i • z i)).trans hs'

end Representation

section Sign
variable [AddCommGroup V] [Module ℝ V] [Fintype J]

/-- The form crosses strictly between listed vertices. Zero at a vertex is not a crossing. -/
def Cross (H : V →ₗ[ℝ] ℝ) (b : ℝ) (v : J → V) : Prop :=
  (∃ i, H (v i) < b) ∧ (∃ j, b < H (v j))

/-- If there is no crossing, a positive barycenter is strictly above the plane exactly
when at least one of its vertices is strictly above. -/
theorem strict_above (H : V →ₗ[ℝ] ℝ) (b : ℝ) (v : J → V) {x : V}
    (hx : PositiveCombo v x) (hn : ¬ Cross H b v) : b < H x ↔ ∃ i, b < H (v i) := by
  classical
  rcases hx with ⟨w,hw,hs,hs'⟩
  have gap : H x - b = ∑ i, w i * (H (v i)-b) := by
    rw [← hs', map_sum]
    simp only [map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  constructor
  · contrapose!
    intro h
    have h' : H x - b ≤ 0 := by
      rw [gap]; exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le (sub_nonpos.mpr (h i))
    exact sub_nonpos.mp h'
  · intro he
    have h : ∀ i, b ≤ H (v i) := fun i => le_of_not_gt (fun hi => hn ⟨⟨i,hi⟩,he⟩)
    apply sub_pos.mp
    rw [gap]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (h i)))
    obtain ⟨j,hj⟩ := he
    exact ⟨j,Finset.mem_univ _,mul_pos (hw j) (sub_pos.mpr hj)⟩

/-- The sign (including equality) of every noncrossing form is constant on all
points assigned the same vertex tuple. -/
theorem constant_sign (H : V →ₗ[ℝ] ℝ) (b : ℝ) (v : J → V) {x y : V}
    (hx : PositiveCombo v x) (hy : PositiveCombo v y) (hn : ¬ Cross H b v) :
    (H x < b ↔ H y < b) ∧ (b < H x ↔ b < H y) := by
  constructor
  · have hn' : ¬ Cross (-H) (-b) v := by simpa [Cross, and_comm] using hn
    simpa using (strict_above (-H) (-b) v hx hn').trans (strict_above (-H) (-b) v hy hn').symm
  · exact (strict_above H b v hx hn).trans (strict_above H b v hy hn).symm

end Sign

section Box
variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ
/-- The sampled indices together with the `2d` permanent walls. -/
abbrev Index (d : ℕ) (I : Type*) := I ⊕ (Fin d × Bool)

/-- The unoriented left sides; independent of the location of the assigned point. -/
def boxForms (H : I → Vec d →ₗ[ℝ] ℝ) : Index d I → Vec d →ₗ[ℝ] ℝ
  | .inl i => H i
  | .inr (j,true) => LinearMap.proj j
  | .inr (j,false) => -LinearMap.proj j

/-- The unoriented right sides for the sample and permanent walls. -/
def boxBounds (b : I → ℝ) (R : ℝ) : Index d I → ℝ
  | .inl i => b i
  | .inr _ => R

private theorem isClosed_poly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (H : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : IsClosed (poly H b) := by
  rw [show poly H b = ⋂ i, {x | H i x ≤ b i} by ext; simp [poly]]
  exact isClosed_iInter fun i => isClosed_le (H i).continuous_of_finiteDimensional continuous_const

private def scatter {α : Type*} (L : Fin d → Option α) : Finset α := by
  classical exact (Finset.univ.image L).eraseNone

private theorem exists_scatter {α : Type*} (S : Finset α) (hS : S.card ≤ d) :
    ∃ L : Fin d → Option α, scatter L = S := by
  classical
  let v := S.equivFin.symm
  let L (i : Fin d) : Option α := if h : i.val < S.card then some (v ⟨i.val,h⟩) else none
  refine ⟨L, Finset.ext fun x => ?_⟩
  change x ∈ (Finset.univ.image L).eraseNone ↔ _
  rw [Finset.mem_eraseNone, Finset.mem_image]
  constructor
  · rintro ⟨i,-,hi⟩
    simp only [L] at hi
    split at hi <;> simp_all
    rename_i hc
    exact hi ▸ (v ⟨i,hc⟩).prop
  · intro hx
    let j := S.equivFin ⟨x,hx⟩
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hS⟩, Finset.mem_univ _, by simp [L, v, j.isLt,j]⟩

/-- Decode a vertex from `d` optional defining planes. -/
def decode (H : I → Vec d →ₗ[ℝ] ℝ) (b : I → ℝ) (R : ℝ) (L : Fin d → Option (Index d I)) : Vec d :=
  meet (boxForms H) (boxBounds b R) (scatter L)

/-- The decoder only reads forms that actually occur in `L`. -/
theorem decode_congr (H H' : I → Vec d →ₗ[ℝ] ℝ) (b b' : I → ℝ) (R : ℝ)
    (L : Fin d → Option (Index d I))
    (h : ∀ j i, L j = some (.inl i) → H i = H' i ∧ b i = b' i) :
    decode H b R L = decode H' b' R L := by
  classical
  apply meet_congr
  intro x
  refine forall_congr' fun id => forall_congr' fun hi => ?_
  rcases id with i | p
  · obtain ⟨j,hj⟩ : ∃ j, L j = some (.inl i) := by simpa [scatter] using hi
    simp only [boxForms,boxBounds,(h j i hj).1,(h j i hj).2]
  · rcases p with ⟨j,_|_⟩ <;> rfl

/-- For each point of the bounding cube, find a bounded witness template for its occupied cell.
No unselected sample hyperplane is used to compute the decoded vertices. -/
theorem box_certificate [Finite I] (H : I → Vec d →ₗ[ℝ] ℝ) (b : I → ℝ) {R : ℝ} (p : Vec d)
    (hp : ∀ j, |p j| ≤ R) : ∃ r ≤ d+1, ∃ L : Fin r → Fin d → Option (Index d I),
      PositiveCombo (fun j => decode H b R (L j)) p ∧
      ∀ i, ¬ Cross (H i) (b i) (fun j => decode H b R (L j)) := by
  classical
  let q := boxForms H
  let u := boxBounds (d:=d) b R
  let h i := q i p ≤ u i
  let G (i : Index d I) := if h i then q i else -(q i)
  let c (i : Index d I) := if h i then u i else -(u i)
  have hwpos (j : Fin d) : h (.inr (j,true)) := (abs_le.mp (hp j)).2
  have hwneg (j : Fin d) : h (.inr (j,false)) := by
    change -p j ≤ R
    linarith [(abs_le.mp (hp j)).1]
  have hp' : p ∈ poly G c := by
    intro i
    by_cases h' : h i
    · simp only [G,c,if_pos h']; exact h'
    · simp [G,c,h', le_of_not_ge h']
  have hk : IsCompact (poly G c) := by
    apply (isCompact_Icc (a:=(fun _ : Fin d => -R)) (b:=(fun _ => R))).of_isClosed_subset (isClosed_poly G c)
    intro x hx
    constructor <;> intro j
    · have hn := hx (.inr (j,false))
      simpa [G,c,hwneg j, q,u,boxForms,boxBounds, neg_le] using hn
    · have hn := hx (.inr (j,true))
      simpa [G,c,hwpos j, q,u,boxForms,boxBounds] using hn
  obtain ⟨r,hr,S,hS,hP,hC⟩ := compact_certificate G c hp' hk
  simp only [Module.finrank_fin_fun] at hr hS
  choose L hL using fun i => exists_scatter (S i) (hS i)
  have eq (i : Fin r) : decode H b R (L i) = meet G c (S i) := by
    rw [decode, hL]
    apply meet_congr
    intro x
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    by_cases he : h j <;> simp [G,c,he,q,u]
  refine ⟨r,hr,L, by simpa only [eq] using hC, ?_⟩
  simp only [eq]
  rintro i ⟨⟨j,hj⟩,⟨k,hk'⟩⟩
  by_cases he : h (Sum.inl i)
  · have h₁ := hP k (Sum.inl i)
    exact (not_lt_of_ge (show H i _ ≤ b i by simpa [G,c,he,q,u,boxForms,boxBounds] using h₁)) hk'
  · have h₁ := hP j (Sum.inl i)
    exact (not_lt_of_ge (show b i ≤ H i _ by simpa [G,c,he,q,u,boxForms,boxBounds] using h₁)) hj

/-- Bounded family of sample-independent descriptions. -/
abbrev Template (d : ℕ) (I : Type*) := Σ r : Fin (d+2), Fin (r : ℕ) → Fin d → Option (Index d I)

/-- Polynomial cardinality in the number of hyperplanes for fixed dimension. -/
theorem card_templates [Fintype I] : Fintype.card (Template d I) ≤
    (d+2) * (Fintype.card I + d*2 + 1)^(d*(d+1)) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Index, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, ← pow_mul]
  calc _ ≤ ∑ _ : Fin (d+2), (Fintype.card I + d*2 + 1)^(d*(d+1)) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Nat.pow_le_pow_right (by omega)
          exact Nat.mul_le_mul_left d (Nat.le_of_lt_succ i.isLt)
       _ = _ := by simp

def points (H : I → Vec d →ₗ[ℝ] ℝ) (b : I → ℝ) (R : ℝ) (T : Template d I) (j : Fin T.1) : Vec d :=
  decode H b R (T.2 j)

/-- Requested sample labels. `owner` can identify several linear features supplied by a single
query. Permanent walls have no owner. -/
def requests {Q : Type*} (owner : I → Q) (T : Template d I) : Finset Q := by
  classical
  exact (Finset.univ.image fun ij : Fin T.1 × Fin d =>
    (T.2 ij.1 ij.2).bind (Sum.elim (some ∘ owner) (fun _ => none))).eraseNone

theorem requests_card {Q : Type*} (owner : I → Q) (T : Template d I) :
    (requests owner T).card ≤ (d+1)*d := by
  classical
  apply (Finset.card_eraseNone_le _).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_right d (Nat.le_of_lt_succ T.1.isLt)

theorem points_local {Q : Type*} (owner : I → Q) {H H' : I → Vec d →ₗ[ℝ] ℝ} {b b' : I → ℝ}
    {R : ℝ} (T : Template d I)
    (h : ∀ i : I, owner i ∈ requests owner T → H i = H' i ∧ b i = b' i) :
    points H b R T = points H' b' R T := by
  classical
  funext j
  apply decode_congr
  intro n i hn
  apply h
  have hmem : ∃ a : Fin T.1 × Fin d,
      (T.2 a.1 a.2).bind (Sum.elim (some ∘ owner) (fun _ => none)) = some (owner i) :=
    ⟨(j,n), by simp [hn]⟩
  simpa [requests] using hmem

/-- Ready-to-sample geometric certificate. -/
theorem template_exists [Finite I] (H : I → Vec d →ₗ[ℝ] ℝ) (b : I → ℝ) {R : ℝ} (p : Vec d)
    (hp : ∀ j, |p j| ≤ R) : ∃ T : Template d I,
      PositiveCombo (points H b R T) p ∧ ∀ i, ¬ Cross (H i) (b i) (points H b R T) := by
  obtain ⟨r,hr,L,hp',hn⟩ := box_certificate H b p hp
  exact ⟨⟨⟨r,Nat.lt_succ_of_le hr⟩,L⟩,hp',hn⟩

end Box
end
end Erdos104.CutGeometry
