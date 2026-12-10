import Submission.E773.PolarAPI
import Submission.E773.PolarCube
import Submission.E773.PolarAlgebra

/-! Physical product rays via polarisation, uniform in the common index. -/
namespace E773.Polar7
noncomputable section
open scoped Pointwise

private noncomputable def chosen {N K P : ℕ} (X Y Z : Piece N K) {k : ℤ} {E : Finset Ang}
    (hh : ∀ a ∈ E, hitErr (2/(P:ℝ)) a k (X.pts-X.pts) (Y.pts-Y.pts) (Z.pts-Z.pts)) :
    Chosen X Y Z k P E := by
  classical
  have hex : ∀ a ∈ E, ∃ xD xU xV t : T, (D a*k,xD) ∈ X.pts-X.pts ∧
      (U a*k,xU) ∈ Y.pts-Y.pts ∧ (V a*k,xV) ∈ Z.pts-Z.pts ∧
      ‖xD-D a•t‖≤2/(P:ℝ) ∧ ‖xU-U a•t‖≤2/(P:ℝ) ∧ ‖xV-V a•t‖≤2/(P:ℝ) := by
    intro a ha
    obtain ⟨t,⟨x,hx,ex⟩,⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩ := hh a ha
    exact ⟨x,y,z,t,hx,hy,hz,ex,ey,ez⟩
  choose! x y z t hx hy hz hErr using hex
  exact ⟨fun h j => x (h,j), fun h j => y (h,j), fun h j => z (h,j),
    fun h j => hx (h,j), fun h j => hy (h,j), fun h j => hz (h,j),
    fun h j hE => ⟨_, hErr _ hE⟩⟩

private lemma pair_sub_mem {N K : ℕ} (Z : Piece N K) {x y : Plane}
    (hx : x ∈ Z.pts-Z.pts) (hy : y ∈ Z.pts-Z.pts) : x-y ∈ Z.layer 2 2 := by
  have hf : (Z.pts-Z.pts) - (Z.pts-Z.pts) = Z.layer 2 2 := by
    rw [sub_eq_add_neg, neg_sub]; simpa using Z.layer_add 1 1 1 1
  rw [← hf]; exact Finset.sub_mem_sub hx hy

/-- `freeze` only counts second differences in actual pure piece layers, while `fin`
only sharpens two affine laws at the columns. This composition keeps their witnesses
in the original product difference layer, with no scaling by the long conductor. -/
theorem fixedLaw_of_freeze_finish (freeze : FreezeLaw) (fin : FinishLaw) : FixedLaw := by
  intro M S N K P J X Y Z k E hN hKJ hJ hS hSM hJM hJP hbox hd hh
  let w := chosen X Y Z hh
  obtain ⟨d,_,v,s,t,m,n,A,hA,hAC,hv,hvL,hs,ht,hm,hmL,hn,hnL,hcube⟩ :=
    dense_row_cube_at (C := 125) le_rfl hJ hbox hd hS hSM
  obtain ⟨F,hFA,hAF,z,c,hfreeze⟩ := freeze X Y Z w hN hcube
  have hF : M ≤ J^323 * F.card := calc
    M ≤ J^125 * A.card := hAC
    _ ≤ J^125 * (K^198 * F.card) := Nat.mul_le_mul_left _ hAF
    _ ≤ J^125 * (J^198 * F.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left hKJ _))
    _ = J^323 * F.card := by rw [← mul_assoc, ← pow_add]
  let H : ℤ → ℤ → T := fun r e => w.xD r e + w.xU r e
  have hrow : ∀ j ∈ F, ∀ a ∈ shifts [v,s,t,m,n],
      ‖(d+a)•w.xV (d+a) j - j • H (d+a) j‖ ≤ (6*(M:ℝ)/P) := by
    intro j hj a ha
    have hE := hcube j (hFA hj) a ha
    obtain ⟨ea,ej⟩ := Finset.mem_product.mp (hbox hE)
    obtain ⟨ar₁,ar₂⟩ := Finset.mem_Icc.mp ea
    obtain ⟨jr₁,jr₂⟩ := Finset.mem_Icc.mp ej
    obtain ⟨t₀, h₁,h₂,h₃⟩ := w.sync _ _ hE
    have hrel : (d+a)*V (d+a,j) = j*(D (d+a,j)+U (d+a,j)) := by simp [D,U,V]; ring
    apply (row_relation_le hrel h₁ h₂ h₃).trans
    rw [abs_of_nonneg (by omega : 0 ≤ d+a), abs_of_nonneg (by omega : 0≤j)]
    have har : ((d+a:ℤ):ℝ) ≤ M := by exact_mod_cast ar₂
    have hjr : (j:ℝ) ≤ M := by exact_mod_cast jr₂
    calc
      (((d+a:ℤ):ℝ) + 2*j)*(2/(P:ℝ)) ≤ ((M:ℝ) + 2*M)*(2/P) := by gcongr
      _ = _ := by ring
  obtain ⟨a,b,a',b',hfit⟩ := two_affine_fits d v s t m n F w.xV H (6*(M:ℝ)/P)
    hrow z c hfreeze
  have hmem : ∀ e ∈ F, (2*v*k*e, w.xV (d+v) e - w.xV d e) ∈ Z.layer 2 2 := by
    intro e he
    have hzero : (0:ℤ) ∈ shifts [v,s,t,m,n] := by simp [shifts]
    have hv0 : v ∈ shifts [v,s,t,m,n] := by
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨0, by simp [shifts], add_zero v⟩
    have h_d := w.v_mem _ _ (by simpa using hcube e (hFA he) 0 hzero)
    have h_v := w.v_mem _ _ (hcube e (hFA he) v hv0)
    have eqn : 2*v*k*e = V (d+v,e)*k - V (d,e)*k := by simp [V]; ring
    simpa only [eqn, Prod.mk_sub_mk] using pair_sub_mem Z h_v h_d
  exact ⟨v,hv,hvL, fin _ hJ hS hSM hJM hJP hv hs ht hm hmL hn hnL (hFA.trans hA) hF hmem hfit⟩

end
end E773.Polar7
