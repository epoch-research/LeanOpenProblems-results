import Submission.E101.Weld.TileBasis
import Submission.E101.Weld.TileLocal

/-! # A foreign field form cuts out at most `m` proper hyperplanes

All calculations take place *in the source form*. A matrix over `L` carries
a `K`-basis of rays to `K`-rays precisely by a rational change of bases and
a diagonal of `L`-scalars. One further common ray with no zero coordinate
makes those diagonal entries rational up to a common multiplier. -/
namespace E101.Weld.SubfieldTest
open Matrix Finset Module Function Submodule Local
open scoped Classical
noncomputable section
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m : ℕ}

/-- The cone over the standard subform, allowing zero for convenience. -/
def Rational (q : Vec m L) : Prop := ∃ c : L, c ≠ 0 ∧ ∃ y : Vec m K, q = c • (φ ∘ y)

def Descends (M : Mat m L) : Prop := ∃ c : L, c ≠ 0 ∧ ∃ U : (Mat m K)ˣ, M = c • (↑U : Mat m K).map φ

theorem rational_smul {q : Vec m L} {c : L} (hc : c ≠ 0) : Rational φ (c • q) ↔ Rational φ q := by
  constructor
  · rintro ⟨a,ha,y,e⟩; exact ⟨c⁻¹*a,mul_ne_zero (inv_ne_zero hc) ha,y,by rw [mul_smul,← e,inv_smul_smul₀ hc]⟩
  · rintro ⟨a,ha,y,rfl⟩; exact ⟨c*a,mul_ne_zero hc ha,y,(mul_smul ..).symm⟩

theorem rational_map {U : Mat m K} {q : Vec m L} (hq : Rational φ q) : Rational φ ((U.map φ).mulVec q) := by
  obtain ⟨c,hc,y,rfl⟩ := hq
  refine ⟨c,hc,U.mulVec y,?_⟩; rw [mulVec_smul]; congr 1; exact funext fun i => (φ.map_mulVec U y i).symm

/-- On the all side this is equality of the whole field-form cones, not
agreement on just the listed rays. -/
theorem Descends.form_eq {M : (Mat m L)ˣ} (h : Descends φ (M:Mat m L)) :
    (M:Mat m L).mulVec '' {q | Rational φ q} = {q | Rational φ q} := by
  obtain ⟨c,hc,U,e⟩ := h
  have iff' (q : Vec m L) : Rational φ ((M:Mat m L).mulVec q) ↔ Rational φ q := by
    rw [e,smul_mulVec,rational_smul φ hc]; constructor
    · intro hq
      have back := rational_map φ (U := (↑(U⁻¹) : Mat m K)) hq
      change Rational φ ((φ.mapMatrix (↑(U⁻¹) : Mat m K)).mulVec ((φ.mapMatrix (U:Mat m K)).mulVec q)) at back
      rwa [mulVec_mulVec,← map_mul,Units.inv_mul,map_one,one_mulVec] at back
    · exact rational_map φ
  ext q; constructor
  · rintro ⟨x,hx,rfl⟩; exact (iff' x).mpr hx
  · intro hq; obtain ⟨x,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr M.isUnit q
    exact ⟨x,(iff' x).mp hq,rfl⟩

theorem unit_of_map {U : Mat m K} (h : IsUnit (U.map φ)) : IsUnit U := by
  have hd := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det] at hd
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun e => hd (e ▸ map_zero φ))

/-- The frame calculation; `B` consists of common basis rays and `q` is
the last common ray in `B` coordinates. -/
theorem frame_descent (M : (Mat m L)ˣ) (B : (Mat m K)ˣ)
    (basis : ∀ j, Rational φ ((M:Mat m L).mulVec (φ ∘ (B:Mat m K).col j)))
    (q : Vec m K) (all : ∀ j, q j ≠ 0)
    (extra : Rational φ ((M:Mat m L).mulVec (φ ∘ (B:Mat m K).mulVec q))) : Descends φ (M:Mat m L) := by
  choose a ha y hy using basis
  let Y : Mat m K := of fun i j => y j i
  let A := (M:Mat m L) * φ.mapMatrix (B:Mat m K)
  have splitA : A = φ.mapMatrix Y * diagonal a := by
    ext i j
    rw [mul_diagonal]; have e := congrFun (hy j) i
    change _ = φ (y j i)*a j; rw [mul_comm]; exact e
  have unitA : IsUnit A := M.isUnit.mul (B.isUnit.map φ.mapMatrix)
  have yu : IsUnit Y := by
    apply unit_of_map φ
    have e := (isUnit_iff_isUnit_det _).mp unitA
    rw [splitA,det_mul] at e; exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul e.ne_zero))
  let Y' := yu.unit
  let Yinv : Mat m K := ↑(Y'⁻¹)
  have cancel : φ.mapMatrix Yinv * φ.mapMatrix Y = 1 := by
    rw [← map_mul]; change φ.mapMatrix ((↑(Y'⁻¹) : Mat m K) * (↑Y' : Mat m K)) = 1; simp
  have ext' : Rational φ (A.mulVec (φ ∘ q)) := by
    have mapB : (φ.mapMatrix (B:Mat m K)).mulVec (φ ∘ q) = φ ∘ (B:Mat m K).mulVec q := funext fun i => (φ.map_mulVec _ _ i).symm
    unfold A; rw [← mulVec_mulVec,mapB]; exact extra
  have diag : Rational φ ((diagonal a).mulVec (φ ∘ q)) := by
    have h := rational_map φ (U := Yinv) ext'; rw [splitA,mulVec_mulVec,← Matrix.mul_assoc] at h
    change Rational φ (((φ.mapMatrix Yinv * φ.mapMatrix Y) * diagonal a).mulVec (φ ∘ q)) at h
    simpa only [cancel,one_mul] using h
  obtain ⟨c,hc,w,hw⟩ := diag
  let d j := w j/q j
  have rel : ∀ j, a j = c * φ (d j) := by
    intro j; have ee := congrFun hw j
    rw [mulVec_diagonal] at ee; change a j * φ (q j) = c * φ (w j) at ee
    rw [show φ (d j) = φ (w j)/φ (q j) by simp [d],← mul_div_assoc]
    exact (eq_div_iff ((map_ne_zero φ).mpr (all j))).2 ee
  have eqdiag : diagonal a = c • φ.mapMatrix (diagonal d) := by
    ext i j; by_cases h : i = j
    · subst j; simp [rel]
    · simp [h]
  let B' : Mat m K := ↑(B⁻¹)
  let U := Y * diagonal d * B'
  have eqn : (M:Mat m L) = c • φ.mapMatrix U := calc
    _ = A * φ.mapMatrix B' := by dsimp only [A,B']; rw [mul_assoc,← map_mul]; simp
    _ = _ := by rw [splitA,eqdiag,Matrix.mul_smul,Matrix.smul_mul]; simp only [U,map_mul]
  have uu : IsUnit U := by
    apply unit_of_map φ; apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr; intro h
    have hd := ((isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
    rw [eqn,det_smul] at hd; exact hd (by simp [RingHom.mapMatrix_apply,h])
  exact ⟨c,hc,uu.unit,eqn⟩

/-- Either the relative matrix is rational up to scalar, or the full trace
of the intersection on the source form lies in ≤ `m` proper hyperplanes. -/
theorem all_or_cover [NeZero m] (M : (Mat m L)ˣ) : Descends φ (M:Mat m L) ∨
    ∃ f : Fin m → Vec m K →ₗ[K] K, (∀ j, f j ≠ 0) ∧
      ∀ x, Rational φ ((M:Mat m L).mulVec (φ ∘ x)) → ∃ j, f j x = 0 := by
  let S := {x : Vec m K | Rational φ ((M:Mat m L).mulVec (φ ∘ x))}
  by_cases hs : span K S = ⊤
  · obtain ⟨b,hb,hspan,hb'⟩ := exists_fun_fin_finrank_span_eq K S
    have sz : finrank K (span K S) = m := by rw [hs,finrank_top,finrank_fin_fun]
    let g := Fin.cast sz.symm
    let B₀ : Mat m K := of fun i j => b (g j) i
    have bu : IsUnit B₀ := linearIndependent_cols_iff_isUnit.mp (hb'.comp g (Fin.cast_injective _))
    let B := bu.unit
    let Bi : Mat m K := ↑(B⁻¹)
    have cancel (x : Vec m K) : (B:Mat m K).mulVec (Bi.mulVec x) = x := by rw [mulVec_mulVec]; simp [Bi]
    by_cases frame : ∃ x ∈ S, ∀ j, Bi.mulVec x j ≠ 0
    · obtain ⟨x,hx,full⟩ := frame
      exact Or.inl (frame_descent φ M B (fun j => hb (g j)) _ full (by rw [cancel]; exact hx))
    · right
      let f (j : Fin m) := (LinearMap.proj (R := K) (φ := fun _ : Fin m => K) j).comp Bi.mulVecLin
      refine ⟨f,fun j e => ?_,fun x hx => by by_contra! h; exact frame ⟨x,hx,h⟩⟩
      obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (B⁻¹).isUnit (fun _ => (1:K))
      have bad := LinearMap.congr_fun e x
      change Bi.mulVec x j = 0 at bad; rw [show Bi.mulVec x = _ from hx] at bad; exact one_ne_zero bad
  · obtain ⟨f,hf,le⟩ := (span K S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
    exact Or.inr ⟨fun _ => f,fun _ => hf,fun x hx => ⟨0,le (subset_span (show x ∈ S from hx))⟩⟩

end
end E101.Weld.SubfieldTest
