import Submission.PairFold
import Submission.StreamEdges

/-! # Graph moments from half-rows of expected and collision-marked representations

Numeric orientation of the two input integers must not be confused with strict
orientation of the two *keys*. The former loses at most one arithmetic midpoint.
The latter gives the graph mean, with separate losses from loops and excess edges. -/

namespace Erdos66.Stream.GraphHalf
open Finset ProductBernoulli

/-- Definitionally the expected half-row `HalfRows.pairMass`. -/
noncomputable def pairMass (C : Configuration) (p : Key → ℝ) (n : ℕ) (a : ℕ × ℕ) : ℝ :=
  ∑ z ∈ PairFold.lowerPairs C a.1 a.2 n, p (C.key a.1 z.1) * p (C.key a.2 z.2)

/-- Definitionally `HalfRows.subMass`. -/
noncomputable def subMass (C : Configuration) (p : Key → ℝ) (mark : ℕ × ℕ → ℕ × ℕ → Prop)
    (n : ℕ) (a : ℕ × ℕ) : ℝ := by classical
  exact ∑ z ∈ (PairFold.lowerPairs C a.1 a.2 n).filter (mark a), p (C.key a.1 z.1) * p (C.key a.2 z.2)

lemma rows_eq (C : Configuration) (idx : ℕ → ℕ) (R : ℕ × ℕ → Prop) (n : ℕ) :
    C.rows idx n R = PairFold.ordered C idx (fun i l => R (i,l)) n := by
  ext z; rw [C.mem_rows,PairFold.mem_ordered,Configuration.rowIndex]

lemma raw_between (C : Configuration) {idx : ℕ → ℕ} {R : ℕ × ℕ → Prop} (n : ℕ) (T : Finset (ℕ×ℕ))
    (p : Key → ℝ) (hp : Legal p) (hj : C.ValidIndex idx) (hR : ∀ i l, R (i,l) → R (l,i))
    (hT : PairFold.Represents C idx (fun i l => R (i,l)) n T) :
    C.rawMean idx R n p ∈ Set.Icc (2*(∑ ij∈T, pairMass C p n ij)-1) (2*∑ ij∈T, pairMass C p n ij) := by
  unfold Configuration.rawMean pairMass
  rw [rows_eq]
  exact PairFold.ordered_fold C (fun {i l} => hR i l) n T hj hT
    (fun ij z => p (C.key ij.1 z.1) * p (C.key ij.2 z.2)) (fun _ _ => mul_comm ..)
    (fun _ _ _ => mul_nonneg (hp _).1 (hp _).1) (fun _ _ _ => mul_le_one₀ (hp _).2 (hp _).1 (hp _).2)

lemma marked_between (C : Configuration) {idx : ℕ → ℕ} {R : ℕ × ℕ → Prop} (n : ℕ) (T : Finset (ℕ×ℕ))
    (p : Key → ℝ) (hp : Legal p) (hj : C.ValidIndex idx) (hR : ∀ i l, R (i,l) → R (l,i))
    (hT : PairFold.Represents C idx (fun i l => R (i,l)) n T)
    (mark : ℕ×ℕ → ℕ×ℕ → Prop) [∀ ij, DecidablePred (mark ij)]
    (hm : ∀ ij z, mark ij.swap z.swap ↔ mark ij z) :
    (∑ z ∈ (C.rows idx n R).filter (fun z => mark (idx z.1,idx z.2) z), p (C.keyAt idx z.1)*p (C.keyAt idx z.2)) ≤
      2*∑ ij ∈ T, subMass C p mark n ij := by
  classical
  let F (ij z : ℕ×ℕ) : ℝ := if mark ij z then p (C.key ij.1 z.1)*p (C.key ij.2 z.2) else 0
  have hf (z : ℕ×ℕ) : F (idx z.2,idx z.1) z.swap = F (idx z.1,idx z.2) z := by
    have h := hm (idx z.1,idx z.2) z
    dsimp [F] at h ⊢; rw [if_congr h (mul_comm ..) rfl]
  have h := (PairFold.ordered_fold C (fun {i l} => hR i l) n T hj hT F (fun z _ => hf z)
    (fun z _ _ => by dsimp [F]; split <;> first | exact mul_nonneg (hp _).1 (hp _).1 | exact le_rfl)
    (fun z _ _ => by dsimp [F]; split <;> first | exact mul_le_one₀ (hp _).2 (hp _).1 (hp _).2 | norm_num)).2
  calc
    _ ≤ 2*∑ ij ∈ T, ∑ z ∈ PairFold.lowerPairs C ij.1 ij.2 n, F ij z := by
      simpa only [sum_filter,rows_eq,Configuration.keyAt,F] using h
    _ = _ := by
      congr 1
      apply sum_congr rfl; intro ij _
      unfold subMass; rw [sum_filter]
      apply sum_congr rfl; intro z _
      by_cases hz : mark ij z <;> simp [F,hz]

/-- Get the *actual* graph expectation and tilted-excess mass from the two
expected half-rows. No cost proportional to a loop or midpoint error enters
the excess bound. -/
theorem graph_moments (C : Configuration) {idx : ℕ → ℕ} {R : ℕ × ℕ → Prop} (n : ℕ) (T : Finset (ℕ×ℕ))
    (p : Key → ℝ) (hp : Legal p) (hj : C.ValidIndex idx) (hR : ∀ i l, R (i,l) → R (l,i))
    (hT : PairFold.Represents C idx (fun i l => R (i,l)) n T)
    (mark : ℕ×ℕ → ℕ×ℕ → Prop) (hm : ∀ ij z, mark ij.swap z.swap ↔ mark ij z)
    (hd : ∀ i l, R (i,l) → ∀ x ∈ C.rawPairs i l n, ∀ y ∈ C.rawPairs i l n,
      x ≠ y → C.pairKey i l x = C.pairKey i l y → mark (i,l) x) :
    let H := ∑ ij ∈ T, pairMass C p n ij
    let M := ∑ ij ∈ T, subMass C p mark n ij
    let E := C.graphKeys idx R n
    let μ := ∑ e ∈ E, coeff p e
    let X := ∑ e ∈ E, C.extra idx R n e * coeff p e
    X ≤ 2*M ∧ 2*μ ∈ Set.Icc (2*H-1-(C.loopPairs idx R n).card-4*M) (2*H) := by
  classical
  dsimp only
  have he := (C.extra_mean_le idx R n p hp).trans <| C.heavy_mean_bound idx R n hj p hp (fun i l z => mark (i,l) z) hd
  have hx := he.trans (marked_between C n T p hp hj hR hT mark hm)
  have ⟨hl,hu⟩ := C.mean_between idx R n hR p hp hx
  have ⟨hr,hr'⟩ := raw_between C n T p hp hj hR hT
  exact ⟨hx, (by linarith), hu.trans hr'⟩

/-- The symmetrization of a finite ordered stage list. -/
def symmList (T : Finset (ℕ×ℕ)) (ij : ℕ×ℕ) : Prop := ij ∈ T ∨ ij.swap ∈ T

lemma symmList_swap (T : Finset (ℕ×ℕ)) (i l : ℕ) : symmList T (i,l) → symmList T (l,i) := Or.symm

/-- A half-list sorted by increasing stages automatically represents its
symmetric graph relation, even when it contains dummy rows. -/
theorem represents_symmList (C : Configuration) (hm : Monotone (place C.B)) (idx : ℕ → ℕ) (n : ℕ)
    (T : Finset (ℕ×ℕ)) (hT : ∀ u∈T, u.1 ≤ u.2) :
    PairFold.Represents C idx (fun i l => symmList T (i,l)) n T := by
  intro x y hx hy _ hxy
  have hi := mem_Ico.mp hx.1
  have hj := mem_Ico.mp hy.1
  have hs : idx x ≤ idx y := by
    by_contra! h
    have hh := hm (show idx y + 1 ≤ idx x from h)
    omega
  refine ⟨?_,Or.inl⟩
  rintro (hr|hr)
  · exact hr
  · have h := hT _ hr
    have e : idx x=idx y := le_antisymm hs h
    simpa only [e,Prod.swap_prod_mk] using hr

end Erdos66.Stream.GraphHalf
