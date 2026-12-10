import Submission.E101.Camera.BreadthCluster

/-! # Affine chart on the three outside ports

`Frame` is internal to a single true pencil. Its fourth label is only a
*direction*. The coefficient survives every common projectivity. The same
wire occurring at two cells gets the same `aff` reading under one covector.
-/
namespace E101.Camera.Breadth
open Process Submodule Module Function
open scoped Classical
noncomputable section
variable {k : Subfield ℝ} {m : ℕ} {v w u : V k m}

theorem ray_refl (v : V k m) : RayEq v v := ⟨1,by simp⟩
theorem ray_symm (h : RayEq v w) : RayEq w v := by
  obtain ⟨a,rfl⟩ := h; exact ⟨a⁻¹,by simp [smul_smul]⟩
theorem ray_trans (h : RayEq u v) (e : RayEq v w) : RayEq u w := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := e; exact ⟨a*b,by simp only [Units.val_mul,smul_smul]⟩
theorem ray_map (T : V k m ≃ₗ[k] V k m) (h : RayEq v w) : RayEq (T v) (T w) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨a,T.map_smul _ _⟩

def aff (f : V k m →ₗ[k] k) (v : V k m) := (f v)⁻¹ • v

theorem aff_ray {f : V k m →ₗ[k] k} (h : f v ≠ 0) : RayEq (aff f v) v := ⟨(Units.mk0 _ h)⁻¹,rfl⟩
theorem aff_named {f : V k m →ₗ[k] k} (h : RayEq v w) : aff f v = aff f w := by
  obtain ⟨a,rfl⟩ := h; simp [aff,map_smul,smul_smul]

theorem aff_one {f : V k m →ₗ[k] k} (h : f v ≠ 0) : f (aff f v) = 1 := by simp [aff,h]

/-- Normalization by a covector on the ambient chart, even if the
hyperplane is only codimension one in the (smaller) name span. -/
theorem exists_covector {S E : Flat k m} (hs : S ≤ E) (dim : finrank k S+1 = finrank k E) :
    ∃ f : V k m →ₗ[k] k, E ⊓ LinearMap.ker f = S := by
  have lt : S < E := lt_of_le_of_ne hs (fun h => by rw [h] at dim; omega)
  obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt lt
  obtain ⟨f,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hn
  have strict : E ⊓ LinearMap.ker f < E := lt_of_le_of_ne inf_le_left fun h => nz (LinearMap.mem_ker.mp
    (show x ∈ E ⊓ LinearMap.ker f from h.symm ▸ hx).2)
  refine ⟨f,(Submodule.eq_of_le_of_finrank_le (le_inf hs ker) ?_).symm⟩
  have := Submodule.finrank_lt_finrank_of_lt strict; omega

/-- A projectively invariant finite-coordinate test; `A,B,C` here are
row-local scaffolding, **not** the final named labels. -/
def Frame (v : Role → V k m) (α : k) := ∃ A B C : V k m, RayEq A (v 0) ∧ RayEq B (v 1) ∧ RayEq C (v 2) ∧
  RayEq (B-A) (v 3) ∧ C = α • A + (1-α) • B

private theorem map_frame {v w : Role → V k m} {α : k} (T : V k m ≃ₗ[k] V k m) (hw : ∀ i, RayEq (w i) (T (v i))) :
    Frame v α → Frame w α := by
  rintro ⟨A,B,C,hA,hB,hC,hD,hE⟩
  refine ⟨T A,T B,T C,ray_trans (ray_map T hA) (ray_symm (hw _)),ray_trans (ray_map T hB) (ray_symm (hw _)),
    ray_trans (ray_map T hC) (ray_symm (hw _)),?_,by rw [hE,map_add,map_smul,map_smul]⟩
  rw [← map_sub]; exact ray_trans (ray_map T hD) (ray_symm (hw _))

theorem frame_iff {v w : Role → V k m} {α : k} (T : V k m ≃ₗ[k] V k m) (hw : ∀ i, RayEq (w i) (T (v i))) :
    Frame w α ↔ Frame v α := ⟨map_frame T.symm (fun i => ray_symm (by simpa using ray_map T.symm (hw i))),map_frame T hw⟩

/-- A projective row test becomes one affine interpolation and one *ray*
of differences on the actual externally normalized names. -/
theorem Frame.read {v : Role → V k m} {α : k} (h : Frame v α) (f : V k m →ₗ[k] k) (h0 : f (v 0) ≠ 0) (hd : f (v 3) = 0) :
    aff f (v 2) = α • aff f (v 0) + (1-α) • aff f (v 1) ∧ RayEq (aff f (v 1) - aff f (v 0)) (v 3) := by
  obtain ⟨A,B,C,hA,hB,hC,hD,hE⟩ := h
  rw [← aff_named hA,← aff_named hB,← aff_named hC]
  have hn : f A ≠ 0 := fun e => h0 (LinearMap.mem_ker.mp ((ray_mem_iff hA _).1 (LinearMap.mem_ker.mpr e)))
  have eqB : f B = f A := sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp ((ray_mem_iff hD _).2 (LinearMap.mem_ker.mpr hd)))
  have eqC : f C = f A := by rw [hE,map_add,map_smul,map_smul,eqB]; simp only [smul_eq_mul]; ring
  unfold aff; rw [eqC,eqB]; constructor
  · rw [hE,smul_add,smul_comm (f A)⁻¹ α,smul_comm (f A)⁻¹ (1-α)]
  · rw [← smul_sub]; exact ray_trans (show RayEq ((f A)⁻¹ • (B-A)) (B-A) from ⟨(Units.mk0 _ hn)⁻¹,rfl⟩) hD

/-- Every actual four-ray pencil in the indicated stratum passes a test with
nondegenerate coefficient. Proved over `k`, not in a quotient of ray names. -/
theorem exists_frame {v : Role → V k m} {P : Flat k m} (pair : ∀ i j : Role, i ≠ j →
    LinearIndependent k ![v i,v j] ∧ P = span k (Set.range ![v i,v j])) (mem : ∀ i, v i ∈ P)
    (f : V k m →ₗ[k] k) (outside : ∀ i : Role, i ≠ 3 → f (v i) ≠ 0) (inside : f (v 3) = 0) :
    ∃ α : k, α ≠ 0 ∧ 1-α ≠ 0 ∧ Frame v α := by
  let w i := aff f (v i)
  have one (i : Role) (hi : i ≠ 3) : f (w i) = 1 := aff_one (outside i hi)
  have ray (i : Role) (hi : i ≠ 3) : RayEq (w i) (v i) := aff_ray (outside i hi)
  have wm (i : Role) : w i ∈ P := P.smul_mem _ (mem i)
  have repr (i j : Role) (ne : i ≠ j) (x : V k m) (hx : x ∈ P) : ∃ l r : k, l • v i + r • v j = x := by
    rw [(pair i j ne).2,Matrix.range_cons_cons_empty] at hx; exact mem_span_pair.mp hx
  have diff (i j : Role) (ne : i ≠ j) (hi : i ≠ 3) (hj : j ≠ 3) : w i ≠ w j := by
    intro h
    obtain ⟨c,hc⟩ := ray_trans (ray_symm (ray i hi)) (h ▸ ray j hj : RayEq (w i) (v j))
    have li := (pair j i ne.symm).1
    exact (LinearIndependent.pair_iff' (by simpa using li.ne_zero (0 : Fin 2))).mp li c hc.symm
  obtain ⟨u,t,he⟩ := repr 0 3 (by decide) (w 1-w 0) (P.sub_mem (wm 1) (wm 0))
  have hv : u = 0 := by
    have h := congrArg f he; simp only [map_add,map_smul,map_sub,one 1 (by decide),one 0 (by decide),inside,smul_eq_mul,mul_zero,add_zero,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (outside _ (by decide))
  rw [hv,zero_smul,zero_add] at he
  have ht : t ≠ 0 := fun h => diff 1 0 (by decide) (by decide) (by decide) (sub_eq_zero.mp (by simpa [h] using he.symm))
  obtain ⟨l,r,h⟩ := repr 0 1 (by decide) (w 2) (wm 2)
  let α := l*f (v 0); let β := r*f (v 1)
  have sum : α+β = 1 := by simpa only [α,β,map_add,map_smul,smul_eq_mul,one 2 (by decide)] using congrArg f h
  have eqn : w 2 = α • w 0 + β • w 1 := by
    simp only [w,aff,α,β,smul_smul,mul_assoc,mul_inv_cancel₀ (outside 0 (by decide)),mul_inv_cancel₀ (outside 1 (by decide)),mul_one]; exact h.symm
  have ha : α ≠ 0 := by
    intro e; have : β = 1 := by linear_combination sum - e
    exact diff 2 1 (by decide) (by decide) (by decide) (by simpa [e,this] using eqn)
  have hb : β ≠ 0 := by
    intro e; have : α = 1 := by linear_combination sum - e
    exact diff 2 0 (by decide) (by decide) (by decide) (by simpa [e,this] using eqn)
  have hβ : 1-α = β := by linear_combination -sum
  exact ⟨α,ha,hβ ▸ hb,w 0,w 1,w 2,ray 0 (by decide),ray 1 (by decide),ray 2 (by decide),⟨Units.mk0 t ht,he.symm⟩,hβ ▸ eqn⟩

end
end E101.Camera.Breadth
