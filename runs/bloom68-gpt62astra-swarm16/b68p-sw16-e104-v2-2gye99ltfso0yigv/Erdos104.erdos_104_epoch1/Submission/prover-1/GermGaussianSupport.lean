import Submission.GermSupport

open Filter MvPolynomial Set Erdos104.Gaussian
open scoped Erdos104.Gaussian
namespace Erdos104.GermSupport

variable {ι R : Type*} [CommRing R]

/-- Gaussian complexification commutes with germs over an **arbitrary** real field;
useful at the second ultraproduct of finite patches of an already nonarchimedean real plane. -/
def germGauss (l : Filter ι) : Germ l (G R) ≃+* G (Germ l R) where
  toFun z := ⟨Germ.map QuadraticAlgebra.re z,Germ.map QuadraticAlgebra.im z⟩
  invFun z := Germ.map₂ QuadraticAlgebra.mk z.re z.im
  left_inv z := Germ.inductionOn z fun _ ↦ rfl
  right_inv := fun ⟨a,b⟩ ↦ Germ.inductionOn₂ a b fun _ _ ↦ rfl
  map_add' z w := Germ.inductionOn₂ z w fun _ _ ↦ rfl
  map_mul' z w := Germ.inductionOn₂ z w fun _ _ ↦ rfl

lemma germGauss_bar (l : Filter ι) (x : ι → G R) :
    germGauss l (Germ.ofFun (bar R ∘ x)) = bar _ (germGauss l (Germ.ofFun x)) := by
  ext <;> rfl

section Support
variable {T : Type*} [Field T] [LinearOrder T] [IsStrictOrderedRing T] (u : Ultrafilter ι)
local notation "U" => Germ (u : Filter ι) T
local notation "W" => Germ (u : Filter ι) (G T)

/-- A polynomial relation on **all endpoint germs** in split coordinates of nonempty
carriers descends to single nonzero real Cartesian support polynomials on whole carriers for
eventually all rows. No growth bound on the sizes of the carriers, countability or QE needed. -/
theorem eventually_split_captured {α : Type*} [Nonempty α] (A : ι → Set α) (z : ι → α → G T)
    (p : Cartesian.P W) (hp : p ≠ 0)
    (h : ∀ a : ι → α, (∀ᶠ i in u, a i ∈ A i) →
      let x := fun i ↦ z i (a i)
      eval ![Germ.ofFun (l := (u:Filter ι)) x,Germ.ofFun (bar T ∘ x)] p = 0) :
    ∀ᶠ i in u, ∃ q : Cartesian.P T, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ a ∈ A i, eval ![(z i a).re,(z i a).im] q = 0 := by
  let e := germGauss (R := T) (u : Filter ι)
  let P := map e.toRingHom p
  have hdeg : P.totalDegree ≤ p.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have h0 : P ≠ 0 := (map_injective e.toRingHom e.injective).ne (by simpa using hp)
  obtain ⟨q,hq,hqd,hqHit⟩ := Cartesian.exists_real_support P h0
  apply Filter.Eventually.mono (eventually_captured u A (fun i a ↦ ![(z i a).re,(z i a).im]) q hq ?_)
  · rintro i ⟨Q,hQ,hQd,hE⟩; exact ⟨Q,hQ,hQd.trans (hqd.trans hdeg),hE⟩
  · intro a ha
    let x := fun i ↦ z i (a i)
    let v : G U := e (Germ.ofFun x)
    have hc := MvPolynomial.map_eval e.toRingHom ![Germ.ofFun (l := (u:Filter ι)) x,Germ.ofFun (bar T ∘ x)] p
    rw [h a ha,map_zero] at hc
    have hE : e.toRingHom ∘ ![Germ.ofFun (l := (u:Filter ι)) x,Germ.ofFun (bar T ∘ x)] = ![v,bar _ v] := by
      funext j; fin_cases j
      · rfl
      · exact germGauss_bar _ _
    rw [hE] at hc
    have hh := hqHit v hc.symm
    have he2 : (fun j ↦ Germ.ofFun (l := (u:Filter ι)) (fun i ↦ ![(z i (a i)).re,(z i (a i)).im] j)) = ![v.re,v.im] := by
      funext j; fin_cases j <;> rfl
    rw [he2]; exact hh

end Support
end Erdos104.GermSupport
