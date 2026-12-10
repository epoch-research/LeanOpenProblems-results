import Submission.HNCat.C4Apply
import Submission.HNCat.ArmSign
import Submission.HNCat.C4Projective

/-! # No actual four-cycle in a link

Opposite diagonal/spare ends constrain both perpendicular arms into the other
diagonal. Its two digits occur on a rim arc, so the arms cannot both use the
second one. Orient each of these projective lines into the first support. The
strict crossing test makes the dot signs compatible at every other diagonal.
-/
noncomputable section
namespace HNCat.NoC4
open Set Filter Topology Wheel Wheel.Letter Wheel.C4

private abbrev θ (x : ℝ) := x*(Real.pi/3)
private abbrev L (M : OpenModel) (o : ℂ) (x : ℝ) := allowed M (circleMap o 1 (θ x))
private abbrev D (v : ℝ) := Complex.I * circleMap 0 1 (θ v)

private theorem half (x : ℝ) : θ (x+3) = θ x + Real.pi := by dsimp [θ]; ring

variable {M : OpenModel} {o : ℂ} {e : Fin 5 ≃ Digit} {R : Rim Letter}

private theorem oriented_arm (T : C4Trace M o e R) (hA : (R.region A).Nonempty) {v : ℝ}
    (hv : (v : Axis) ∈ axes R B) : Arm M o (e 0) (D v) ∨ Arm M o (e 0) (-(D v)) := by
  have hs : v ∈ angular R B := hv
  obtain ⟨hg, hh⟩ := hs
  have hg3 : v + 3 ∈ R.G := R.add_nat_mem hg 3
  have hcomp : (({e 1,e 3} : Set Digit) ∪ {e 4})ᶜ ⊆ {e 0,e 2} := by
    intro d; obtain ⟨i,rfl⟩ := e.surjective d; fin_cases i <;> simp
  have hc : (L M o v ∪ L M o (v+3))ᶜ ⊆ {e 0,e 2} := by
    apply subset_trans _ hcomp
    apply compl_subset_compl.mpr
    rcases hh with ⟨h0,h3⟩ | ⟨h0,h3⟩
    · rw [show L M o v = {e 1,e 3} from (T.diagB hg).mp h0]
      exact union_subset_union_right _ (singleton_subset_iff.mpr ((T.spare hg3).mp h3))
    · rw [show L M o (v+3) = {e 1,e 3} from (T.diagB hg3).mp h3, union_comm (L M o v)]
      exact union_subset_union_right _ (singleton_subset_iff.mpr ((T.spare hg).mp h0))
  obtain ⟨w,hw,ht⟩ := hA
  have hp := (T.diagA hw).mp ht
  have hb3 : ∀ᶠ t in 𝓝 (θ v + Real.pi), allowed M (circleMap o 1 t) = L M o (v+3) := by
    rw [← half]; exact T.regular hg3
  have harm := opposite_arms (T.regular hg) hb3 hc ⟨θ w,hp⟩
  rcases harm with ⟨h1|h1,h2|h2⟩
  · exact Or.inl h1
  · exact Or.inl h1
  · exact Or.inr h2
  · apply False.elim
    apply not_opposite_arms (a := θ w) _ h1 h2
    filter_upwards [T.regular hw] with z hz; rw [hz, hp]; simp

/-- The full tangent-axis rule from the actual closed supports, with no regularity at singular angles. -/
theorem noThree (T : C4Trace M o e R) (hA : (R.region A).Nonempty) :
    Wheel.C4.NoThree (axes R A) (axes R B) := by
  classical
  let orient (v : ℝ) : ℝ := if Arm M o (e 0) (D v) then 1 else -1
  have hos (v : ℝ) : orient v = 1 ∨ orient v = -1 := by simp only [orient]; split_ifs <;> simp
  have harm (v : ℝ) (hv : (v : Axis) ∈ axes R B) : Arm M o (e 0) ((orient v : ℂ)*D v) := by
    dsimp only [orient]; split_ifs with h
    · simpa using h
    · simpa using (oriented_arm T hA hv).resolve_left h
  apply noThree_of_sign orient (fun v _ => hos v)
  intro a ha v hv w hw
  have hh : a ∈ angular R A := ha
  obtain ⟨hg,h3⟩ := hh
  have hs {b : ℝ} (hb : b ∈ R.G) (ht : R.tag b = A) : e 0 ∈ L M o b := by
    rw [show L M o b = {e 0,e 2} from (T.diagA hb).mp ht]; simp
  have hsin (x y : ℝ) : θ x - θ y = (x-y)*(Real.pi/3) := by dsimp [θ]; ring
  rcases h3 with ⟨ht,_⟩ | ⟨_,ht⟩
  · simpa only [hsin] using arm_signs (hos v) (hos w) (harm v hv) (harm w hw) (hs hg ht)
  · have hb := arm_signs (hos v) (hos w) (harm v hv) (harm w hw) (hs (R.add_nat_mem hg 3) ht)
    have he (x : ℝ) : θ (a+3) - θ x = (a-x)*(Real.pi/3) + Real.pi := by dsimp [θ]; ring
    change 0 ≤ (orient v * Real.sin (θ (a+3)-θ v)) * (orient w * Real.sin (θ (a+3)-θ w)) at hb
    simpa only [he, Real.sin_add_pi, mul_neg, neg_mul, neg_neg] using hb

/-- In particular the actual link graph admits no copy of the four-cycle (induced or otherwise). -/
theorem free (M : OpenModel) (o : ℂ) (G : SimpleGraph Digit)
    (edge : ∀ {i j}, G.Adj i j → Link M o i j) : (SimpleGraph.cycleGraph 4).Free G :=
  c4Free_of_noThree M o G edge (fun _ _ _ _ _ _ T hA _ => noThree T hA)

end HNCat.NoC4
