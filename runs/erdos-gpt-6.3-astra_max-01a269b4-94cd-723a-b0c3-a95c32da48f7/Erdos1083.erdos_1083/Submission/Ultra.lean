import Submission.Null

/-! # Taking ultrafilter limits of subspaces -/
noncomputable section
namespace Erdos1083
open Filter Module
variable {J I T E : Type} {V : Ultrafilter J}

lemma star_exists (a : Star V) : ∃ f : J → ℝ, star V f = a :=
  Germ.inductionOn a fun x => ⟨x,rfl⟩
lemma vec_exists (x : I → Star V) : ∃ v : J → I → ℝ, vec V v = x := by
  choose v hv using fun i => star_exists (x i)
  exact ⟨fun j i => v i j,funext hv⟩

lemma star_eq (V : Ultrafilter J) (u v : J → ℝ) :
    star V u = star V v ↔ ∀ᶠ i in (V : Filter J), u i = v i := Germ.coe_eq
lemma star_zero (V : Ultrafilter J) (u : J → ℝ) :
    star V u = 0 ↔ ∀ᶠ i in (V : Filter J), u i = 0 := Germ.coe_eq
lemma star_lt (V : Ultrafilter J) (u v : J → ℝ) :
    star V u < star V v ↔ ∀ᶠ i in (V : Filter J), u i < v i := Germ.coe_lt
lemma star_le (V : Ultrafilter J) (u v : J → ℝ) :
    star V u ≤ star V v ↔ ∀ᶠ i in (V : Filter J), u i ≤ v i := Germ.coe_le

lemma ul_finite (V : Ultrafilter J) [Finite T] {p : J → T → Prop}
    (h : ∀ᶠ j in (V : Filter J), ∃ t, p j t) : ∃ t, ∀ᶠ j in (V : Filter J), p j t := by
  by_contra! he
  have h' := eventually_all.mpr he
  obtain ⟨j,⟨t,ht⟩,hh⟩ := (h.and h').exists
  exact hh t ht

lemma star_sum [Fintype T] (V : Ultrafilter J) (u : J → T → ℝ) :
    star V (fun j => ∑ i, u j i) = ∑ i, star V (fun j => u j i) := by
  rw [show (fun j => ∑ i, u j i) = ∑ i, (fun j => u j i) from by ext; simp]
  exact map_sum (Germ.coeRingHom (V : Filter J)) (fun i j => u j i) _

lemma vec_sum [Fintype T] (V : Ultrafilter J) (u : J → T → I → ℝ) (c : J → T → ℝ) :
    vec V (fun j => ∑ i, c j i • u j i) = ∑ i, vec V c i • vec V (fun j => u j i) := by
  funext k
  simp only [vec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum]
  rfl

lemma vec_eq [Finite I] (V : Ultrafilter J) (u v : J → I → ℝ) :
    vec V u = vec V v ↔ ∀ᶠ j in (V : Filter J), u j = v j := by
  simp only [vec, funext_iff, star_eq,eventually_all]

lemma vec_zero [Finite I] (V : Ultrafilter J) (u : J → I → ℝ) :
    vec V u = 0 ↔ ∀ᶠ j in (V : Filter J), u j = 0 := vec_eq V u 0

/-- The ultrafilter limit of subspaces in finite dimensions. -/
def ulPlane (V : Ultrafilter J) (A : J → Plane I ℝ) : Plane I (Star V) where
  carrier := {x | ∃ v, vec V v = x ∧ ∀ᶠ j in (V : Filter J), v j ∈ A j}
  zero_mem' := ⟨0,rfl, Eventually.of_forall fun i => (A i).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    exact ⟨u+v,rfl,(hu.and hv).mono fun i h => (A i).add_mem h.1 h.2⟩
  smul_mem' := by
    rintro a _ ⟨u,rfl,hu⟩
    obtain ⟨v,rfl⟩ := star_exists a
    exact ⟨fun i => v i • u i,rfl,hu.mono fun i h => (A i).smul_mem (v i) h⟩

lemma mem_ul [Finite I] (V : Ultrafilter J) (A : J → Plane I ℝ) (v : J → I → ℝ) :
    vec V v ∈ ulPlane V A ↔ ∀ᶠ j in (V : Filter J), v j ∈ A j := by
  refine ⟨?_,fun h => ⟨v,rfl,h⟩⟩
  rintro ⟨u,he,hu⟩
  exact (hu.and ((vec_eq ..).mp he)).mono fun i h => h.2 ▸ h.1

lemma ul_le [Finite I] (V : Ultrafilter J) (A C : J → Plane I ℝ) :
    ulPlane V A ≤ ulPlane V C ↔ ∀ᶠ j in (V : Filter J), A j ≤ C j := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_contra he
    have hw : ∀ᶠ j in (V : Filter J), ∃ x ∈ A j, x ∉ C j := by
      filter_upwards [Ultrafilter.eventually_not.mpr he] with j hj
      by_contra! hh
      exact hj (fun x hx => hh x hx)
    obtain ⟨v,hv⟩ := hw.choice
    exact Ultrafilter.eventually_not.mp (hv.mono fun i hi => hi.2)
      ((mem_ul ..).mp (h ((mem_ul ..).mpr (hv.mono fun i hi => hi.1))))
  · intro x hx
    obtain ⟨u,rfl⟩ := vec_exists x
    exact (mem_ul ..).mpr ((h.and ((mem_ul ..).mp hx)).mono fun j hj => hj.1 hj.2)

lemma ul_eq [Finite I] (V : Ultrafilter J) (A C : J → Plane I ℝ) :
    ulPlane V A = ulPlane V C ↔ ∀ᶠ j in (V : Filter J), A j = C j := by
  simp only [le_antisymm_iff,ul_le,eventually_and]

/-- Embed the reals by constant sequences. -/
def realEmb (V : Ultrafilter J) : ℝ →+* Star V where
  toFun x := star V fun _ => x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable [Fintype I]
/-- The constant form lifted to the star field. -/
def sform (V : Ultrafilter J) (B : LinearMap.BilinForm ℝ (I → ℝ)) := sendB (realEmb V) B

lemma sform_apply (V : Ultrafilter J) (B : LinearMap.BilinForm ℝ (I → ℝ)) (u v : J → I → ℝ) :
    sform V B (vec V u) (vec V v) = star V (fun i => B (u i) (v i)) := by
  classical
  rw [sform,sendB,Matrix.toBilin'_apply]
  conv_rhs => rw [← Matrix.toBilin'_toMatrix' B]
  simp only [Matrix.toBilin'_apply, Matrix.map_apply, star_sum, vec]
  rfl

omit [Fintype I] in
lemma base_vec (V : Ultrafilter (ℕ × E)) (u : ℕ → I → ℝ) : Over (base V) (vec V (fun j => u j.1)) :=
  fun i => ⟨fun n => u n i,rfl⟩

omit [Fintype I] in
lemma vec_of_base {W : Ultrafilter (ℕ × E)} {x : I → Star W} (h : Over (base W) x) :
    ∃ u : ℕ → I → ℝ, vec W (fun j => u j.1) = x := by
  choose f hf using (show ∀ i, ∃ u : ℕ → ℝ, star W (fun j => u j.1) = x i from h)
  exact ⟨fun n i => f i n,funext hf⟩

lemma sform_over (V : Ultrafilter (ℕ × E)) (B : LinearMap.BilinForm ℝ (I → ℝ)) :
    BOver (base V) (sform V B) := by
  intro u v hu hv
  obtain ⟨x,rfl⟩ := vec_of_base hu
  obtain ⟨y,rfl⟩ := vec_of_base hv
  rw [sform_apply]
  exact ⟨fun n => B (x n) (y n),rfl⟩

end Erdos1083
