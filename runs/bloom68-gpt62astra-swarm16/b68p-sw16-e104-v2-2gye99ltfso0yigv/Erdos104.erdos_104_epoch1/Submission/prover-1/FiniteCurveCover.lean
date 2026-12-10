import Submission.CurveCoverLimit
import Submission.SnapshotIsometry
import Submission.TensorIsDomain
import Submission.FF.FFEndpoint

/-!
# Uniform four-plane curve cover for a mobile square template

In a complete rectangle of a fixed cleared distance-discriminant relation, suppose the
rational readout has nonzero denominator on a matched list and the squared distances
change there. Four plane curves of uniformly bounded degree cover that matching via its
two endpoints at the two observations. The input field may be any algebraically closed
field of characteristic zero. There is no bounded-complexity hypothesis on the lists.
-/

namespace Erdos104.FiniteCurveCover

open Filter Finset MvPolynomial ProductExtraction CurveCoverLimit FFEndpoint SquareTaylor
open scoped TensorProduct

attribute [local instance] germAlgebra
set_option maxSynthPendingDepth 9

universe u
variable {k : Type u} [Field k] {m : ℕ} {I : Type*}

local notation "VP" => Fin (4+m)
local notation "BV" => VP ⊕ VP

noncomputable def distancePoly (m : ℕ) (j l : Fin 4) : MvPolynomial (Fin (4+m) ⊕ Fin (4+m)) k :=
  (X (Sum.inl (Fin.castAdd m j))-X (Sum.inr (Fin.castAdd m j))) *
  (X (Sum.inl (Fin.castAdd m l))-X (Sum.inr (Fin.castAdd m l)))

lemma discAt_eq (i j : Fin 4) : (discAt m i j : MvPolynomial BV k) = disc (distancePoly m i j) := rfl

/-- Ordering the locations as left old, right old, left new, right new. -/
def planes {R : Type*} (x y : VP → I → R) : Fin 4 → Fin 2 → I → R :=
  ![![x (Fin.castAdd m 0), x (Fin.castAdd m 1)], ![y (Fin.castAdd m 0), y (Fin.castAdd m 1)],
    ![x (Fin.castAdd m 2), x (Fin.castAdd m 3)], ![y (Fin.castAdd m 2), y (Fin.castAdd m 3)]]

abbrev readPair {R : Type*} [CommSemiring R] (x y : VP → I → R) (i j : I) :=
  eval (Sum.elim (fun a => x a i) (fun a => y a j))

variable {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra k L]

lemma tensorEval_distance (f : VP → E) (g : VP → L) (i j : Fin 4) :
    tensorEval (k := k) f g (distancePoly m i j) =
      tensorD k (f (Fin.castAdd m i)) (f (Fin.castAdd m j)) (g (Fin.castAdd m i)) (g (Fin.castAdd m j)) := by
  simp [distancePoly,tensorD,splitD,tensorEval]

lemma map_distance {F : Type*} [Field F] (φ : k →+* F) (i j : Fin 4) :
    map φ (distancePoly m i j) = distancePoly m i j := by simp [distancePoly]

lemma map_discAt {F : Type*} [Field F] (φ : k →+* F) (i j : Fin 4) :
    map φ (discAt m i j) = discAt m i j := by simp [discAt_eq,disc,map_distance]

variable [IsAlgClosed k] [CharZero k]

/-- Infinite generic matchings are impossible for a mobile complete template. Each of
four observed planes only has to be generic on its own, on a single common ultrafilter. -/
theorem no_generic {J : Type} (x y : VP → J → k) (P Q : MvPolynomial BV k)
    (hc : ∀ i j, readPair x y i j (P^2-discAt m 0 1 * discAt m 2 3 * Q^2) = 0)
    (hq : ∀ i, readPair x y i i Q ≠ 0)
    (hmob : ∀ i, readPair x y i i (distancePoly m 0 1 - distancePoly m 2 3) ≠ 0)
    (v : Ultrafilter J)
    (gen : ∀ a, AlgebraicIndependent k (germHom (v : Filter J) ∘ planes x y a)) : False := by
  let V : Filter J := v
  let M := Germ V k
  let f : VP → M := germHom V ∘ x
  let g : VP → M := germHom V ∘ y
  let z : Fin 4 → M := f ∘ Fin.castAdd m
  let w : Fin 4 → M := g ∘ Fin.castAdd m
  have hz (c i j : Fin 4) (hij : planes x y c = ![x (Fin.castAdd m i), x (Fin.castAdd m j)]) :
      AlgebraicIndependent k ![z i,z j] := by
    convert gen c using 1
    rw [hij]; funext l; fin_cases l <;> rfl
  have hw (c i j : Fin 4) (hij : planes x y c = ![y (Fin.castAdd m i), y (Fin.castAdd m j)]) :
      AlgebraicIndependent k ![w i,w j] := by
    convert gen c using 1
    rw [hij]; funext l; fin_cases l <;> rfl
  let T := M ⊗[k] M
  let : IsDomain T := tensor_isDomain k M M
  have h := square_tensor_of_cleared (F := FractionRing T) v x y P Q _ hc (Eventually.of_forall hq)
  have hs : IsSquare (algebraMap T (FractionRing T)
      (disc (tensorD k (z 0) (z 1) (w 0) (w 1)) * disc (tensorD k (z 2) (z 3) (w 2) (w 3)))) := by
    simpa only [discAt_eq,disc,map_mul,map_sub,map_ofNat,tensorEval_distance,z,w,f,g,V,Function.comp_apply] using h
  have he := SnapshotIsometry.tensor_distance_eq (hz 0 0 1 rfl) (hw 1 0 1 rfl)
    (hz 2 2 3 rfl) (hw 3 2 3 rfl) hs
  exact tensorEval_ne_zero_of_diagonal v x y _ (Eventually.of_forall hmob)
    (by rw [map_sub,sub_eq_zero,tensorEval_distance,tensorEval_distance]; exact he)

/-- Uniform finite curve-cover theorem. `Q` and the distance change need only be nonzero
on the matching, NOT on the entire complete rectangle. -/
theorem exists_degree (P Q : MvPolynomial BV k) :
    ∃ D : ℕ, ∀ (N : ℕ) (x y : VP → Fin N → k),
      (∀ i j, readPair x y i j (P^2-discAt m 0 1 * discAt m 2 3 * Q^2) = 0) →
      (∀ i, readPair x y i i Q ≠ 0) →
      (∀ i, readPair x y i i (distancePoly m 0 1 - distancePoly m 2 3) ≠ 0) →
      ∃ f : Fin 4 → MvPolynomial (Fin 2) k, (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ D) ∧
        ∀ i, ∃ a, eval (fun j => planes x y a j i) (f a) = 0 := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose N x y hc hq hm hno using h
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by simpa only [← Nat.cofinite_eq_atTop] using hyperfilter_le_cofinite (α := ℕ)
  let G := Germ (U : Filter ℕ) k
  let I := (n : ℕ) → Fin (N n)
  let f : VP → I → G := starCoords (U : Filter ℕ) x
  let g : VP → I → G := starCoords (U : Filter ℕ) y
  let p : MvPolynomial BV G := starPoly (U : Filter ℕ) P
  let q : MvPolynomial BV G := starPoly (U : Filter ℕ) Q
  have hz (a : Fin 4) : starCoords (U : Filter ℕ) (fun n => planes (x n) (y n) a) = planes f g a := by
    funext i j; fin_cases a <;> fin_cases i <;> rfl
  have hcov := liftFiniteTests U hU (fun n => planes (x n) (y n)) (fun n => (not_cover_iff _).mp (not_exists.mpr (hno n)))
  obtain ⟨v,hv⟩ := exists_plane_generic (planes f g) (fun s => by
    obtain ⟨i,hi⟩ := hcov s
    exact ⟨i, fun t ht => by rw [← hz t.1]; exact hi t ht⟩)
  apply no_generic f g p q _ _ _ v hv
  · intro i j
    simpa only [p,q,f,g,starPoly,map_sub,map_pow,map_mul,map_discAt] using star_rectangle_zero
      (U : Filter ℕ) x y _ hc i j
  · exact star_matching_ne_zero U x y Q hq
  · intro i
    simpa only [f,g,map_distance,map_sub] using star_matching_ne_zero U x y _ hm i

end Erdos104.FiniteCurveCover
