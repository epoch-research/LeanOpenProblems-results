import Submission.VW.Defs
import Submission.VW.NamesReturn

/-!
# Global and local counts of packet names

* `VW.names_card_le` counts all joint names in the three groups of `VW.key`.
* `VW.names_local_card_le` counts the names visiting a specified key and
  having any return of the unscaled chart. Its bound does not use `Q`.

Both proofs allow independent real starts and slopes in every coordinate.
For a local name only three times (one visit and two distinct return times)
are specified for the entire unscaled chart, not once per coordinate.
-/

namespace VW

/-- The product of one-coordinate unscaled and scaled readout counts. -/
def globalNameBound (h k Q R b : ℕ) : ℕ :=
  (circleNameBound k Q * circleNameBound k (R+b))^h

/-- Three specified times, two winding tapes per unscaled coordinate, and a
complete scaled readout. In particular there is no unscaled grid parameter. -/
def localNameBound (h k R b : ℕ) : ℕ :=
  k^3 * (circleNameBound k 0 ^ 2 * circleNameBound k (R+b))^h

private lemma circleNameBound_le_pow {k m S : ℕ} (hS : 2 ≤ S) (hk : k < S) (hm : m < S) :
    circleNameBound k m ≤ S^7 := by
  have hpos : 0 < S := by omega
  have h : k*(k+1)*(m+1) < S^3 := calc
    _ ≤ k*S*S := Nat.mul_le_mul (Nat.mul_le_mul_left k hk) hm
    _ < S^3 := by simpa [pow_succ] using Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hk hpos) hpos
  calc
    circleNameBound k m ≤ S*(S^3)^2 := Nat.mul_le_mul hS (Nat.pow_le_pow_left h 2)
    _ = S^7 := by ring

/-- A single-base cap with an explicit linear exponent. -/
theorem globalNameBound_le_pow (h k Q R b : ℕ) :
    globalNameBound h k Q R b ≤ (k+Q+R+b+2)^(14*h) := by
  let S := k+Q+R+b+2
  have hu : circleNameBound k Q ≤ S^7 := circleNameBound_le_pow (by dsimp [S]; omega)
    (by dsimp [S]; omega) (by dsimp [S]; omega)
  have hv : circleNameBound k (R+b) ≤ S^7 := circleNameBound_le_pow (by dsimp [S]; omega)
    (by dsimp [S]; omega) (by dsimp [S]; omega)
  calc
    globalNameBound h k Q R b ≤ (S^7*S^7)^h := Nat.pow_le_pow_left (Nat.mul_le_mul hu hv) h
    _ = S^(14*h) := by rw [← pow_add, ← pow_mul]

/-- The local single-base cap is independent of `Q`, even in its base. -/
theorem localNameBound_le_pow (h k R b : ℕ) :
    localNameBound h k R b ≤ (k+R+b+2)^(3+21*h) := by
  let S := k+R+b+2
  have hu : circleNameBound k 0 ≤ S^7 := circleNameBound_le_pow (by dsimp [S]; omega)
    (by dsimp [S]; omega) (by dsimp [S]; omega)
  have hv : circleNameBound k (R+b) ≤ S^7 := circleNameBound_le_pow (by dsimp [S]; omega)
    (by dsimp [S]; omega) (by dsimp [S]; omega)
  have hk : k ≤ S := by dsimp [S]; omega
  calc
    localNameBound h k R b ≤ S^3 * ((S^7)^2 * S^7)^h := Nat.mul_le_mul (Nat.pow_le_pow_left hk 3)
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) hv) h)
    _ = S^(3+21*h) := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]

open NameCount

private noncomputable def joint {h : ℕ} (k Q R : ℕ) (B : Finset ℝ)
    (u v : Fin h → PhasePair) : Fin k → Key h := fun t ↦
  (fun i ↦ uniform k Q (u i) t,
   fun i ↦ (readout k R B (v i) t).1,
   fun i ↦ (readout k R B (v i) t).2)

private lemma joint_eq {h k Q R : ℕ} {B : Finset ℝ} {u v u' v' : Fin h → PhasePair}
    (hu : ∀ i, uniform k Q (u i) = uniform k Q (u' i))
    (hv : ∀ i, readout k R B (v i) = readout k R B (v' i)) :
    joint k Q R B u v = joint k Q R B u' v' := by
  funext t
  exact Prod.ext (funext fun i ↦ congrFun (hu i) t)
    (Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun (hv i) t))
      (funext fun i ↦ congrArg Prod.snd (congrFun (hv i) t)))

private noncomputable def axis {h : ℕ} (p M a d : ℕ) (i : Fin h) : PhasePair :=
  normal (phase p M a (i.val+1)) (phase p M d (i.val+1))

private lemma axis_fract {h k : ℕ} (p M a d : ℕ) (i : Fin h) (t : Fin k) :
    Int.fract (phase p M (a+t.val*d) (i.val+1)) = Int.fract (sample (axis p M a d i) t) := by
  unfold axis
  rw [← fract_normal]
  congr 1
  simp only [phase, Nat.cast_mul, Nat.cast_add, div_eq_mul_inv]
  ring

private lemma represented {h k p L R Q N : ℕ} {B : Finset ℝ} {w : Fin k → Key h}
    (hw : w ∈ names (key h p L R Q B) k N) :
    ∃ u v : Fin h → PhasePair, w = joint k Q R B u v := by
  simp only [names, Finset.mem_image] at hw
  obtain ⟨⟨a,d⟩, _, rfl⟩ := hw
  refine ⟨axis p 1 a d, axis p L a d, ?_⟩
  funext t
  apply Prod.ext
  · exact funext fun i ↦ congrArg (fun x : ℝ ↦ ⌊(Q:ℝ)*x⌋₊) (axis_fract p 1 a d i t)
  · exact Prod.ext (funext fun i ↦ congrArg (fun x : ℝ ↦ ⌊(R:ℝ)*x⌋₊) (axis_fract p L a d i t))
      (funext fun i ↦ congrArg (fun x : ℝ ↦ B.filter (fun b ↦ b ≤ x)) (axis_fract p L a d i t))

/-- The global count, with no dependence on `p`, `L`, or `N` in the bound. -/
theorem names_card_le {h p L R Q k N : ℕ} (B : Finset ℝ) (hQ : 0 < Q) (hR : 0 < R) :
    (names (key h p L R Q B) k N).card ≤ globalNameBound h k Q R B.card := by
  let S := names (key h p L R Q B) k N
  change S.card ≤ _
  choose u v hw using fun w : S ↦ represented w.property
  let C (w : S) (i : Fin h) := (uniform k Q (u w i), readout k R B (v w i))
  have hc : Cover C (globalNameBound h k Q R B.card) := Cover.coords fun i ↦
    ((uniform_cover k Q hQ).pull (fun w ↦ u w i)).pair ((readout_cover k R B hR).pull (fun w ↦ v w i))
  apply Cover.card_le (S := S)
  apply hc.factor
  intro x y H
  calc
    x.val = joint k Q R B (u x) (v x) := hw x
    _ = joint k Q R B (u y) (v y) := joint_eq (fun i ↦ congrArg Prod.fst (congrFun H i))
      (fun i ↦ congrArg Prod.snd (congrFun H i))
    _ = y.val := (hw y).symm

open Classical in
/-- Local count at any visit to `g`. The unscaled return can be at two
entirely different times. `Q` does not occur in the bound. -/
theorem names_local_card_le {h p L R Q k N : ℕ} (B : Finset ℝ) (hR : 0 < R) (g : Key h) :
    ((names (key h p L R Q B) k N).filter (fun w ↦
      (∃ t, w t = g) ∧ ¬ Function.Injective (fun t ↦ (w t).1))).card ≤ localNameBound h k R B.card := by
  let S := (names (key h p L R Q B) k N).filter (fun w ↦
    (∃ t, w t = g) ∧ ¬ Function.Injective (fun t ↦ (w t).1))
  change S.card ≤ _
  have mem_names (w : S) : w.val ∈ names (key h p L R Q B) k N := (Finset.mem_filter.mp w.property).1
  have visit (w : S) : ∃ t, w.val t = g := (Finset.mem_filter.mp w.property).2.1
  have repeatPair (w : S) : ∃ r s : Fin k, (w.val r).1 = (w.val s).1 ∧ r ≠ s :=
    Function.not_injective_iff.mp (Finset.mem_filter.mp w.property).2.2
  choose u v hw using fun w : S ↦ represented (mem_names w)
  choose a ha using visit
  choose r s hret hne using repeatPair
  have atVisit (w : S) (i : Fin h) : uniform k Q (u w i) (a w) = g.1 i := by
    have H := ha w
    rw [hw w] at H
    exact congrArg (fun x : Key h ↦ x.1 i) H
  have atReturn (w : S) (i : Fin h) : uniform k Q (u w i) (r w) = uniform k Q (u w i) (s w) := by
    have H := congrFun (hret w) i
    rw [hw w] at H
    exact H
  let T (w : S) := (a w, r w, s w)
  let C (w : S) (i : Fin h) := (returnCode k Q (u w i), readout k R B (v w i))
  have ht : Cover T (k^3) := by simpa [pow_succ, Nat.mul_assoc] using Cover.fintype T
  have hc : Cover C ((circleNameBound k 0 ^ 2 * circleNameBound k (R+B.card))^h) := Cover.coords fun i ↦
    ((returnCode_cover k Q).pull (fun w ↦ u w i)).pair ((readout_cover k R B hR).pull (fun w ↦ v w i))
  apply Cover.card_le (S := S)
  apply (ht.pair hc).factor
  intro x y H
  have hT : T x = T y := congrArg Prod.fst H
  have hC : C x = C y := congrArg Prod.snd H
  have e₀ : a x = a y := congrArg Prod.fst hT
  have e₁ : r x = r y := congrArg (fun z ↦ z.2.1) hT
  have e₂ : s x = s y := congrArg (fun z ↦ z.2.2) hT
  calc
    x.val = joint k Q R B (u x) (v x) := hw x
    _ = joint k Q R B (u y) (v y) := by
      apply joint_eq _ (fun i ↦ congrArg Prod.snd (congrFun hC i))
      intro i
      apply uniform_eq_of_return (a := a x) (congrArg Prod.fst (congrFun hC i)) (hne x)
      · calc
          _ = g.1 i := atVisit x i
          _ = _ := by rw [e₀]; exact (atVisit y i).symm
      · exact atReturn x i
      · rw [e₁,e₂]
        exact atReturn y i
    _ = y.val := (hw y).symm

end VW
