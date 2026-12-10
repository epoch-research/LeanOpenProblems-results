import Submission.Proof.PacketBlockFiber

/-! # Compact tubes for projected sign formulas
For a finite list of successful lifted rows, use two numerical levels for every
defining test. A nonzero test keeps a fixed margin `h`, a zero test is relaxed
to `|A| < e`. Compactness permits one `0 < e < h` for the entire list. A
witness variable need *not* have finite fibers: it is boxed, while the finite
projection isolates the measured cut values. The boundary polynomials do not
record the chosen zero subsets, so the estimate is not exponential in the
number of atoms.
-/
namespace PacketBlock
noncomputable section
open Set MvPolynomial Finset Metric
open scoped Classical
variable {b f J I A : Type*} [Fintype b] [Fintype f] [Fintype J] [Fintype I] [Fintype A]

/-- `orient s v` is `v` with the sign of the nonzero sample `s` taken as positive. -/
def orient (s v : ℝ) := if 0 < s then v else -v

theorem orient_self (s : ℝ) : orient s s = |s| := by
  by_cases h : 0 < s
  · simp [orient,h,abs_of_pos h]
  · simp [orient,h,abs_of_nonpos (le_of_not_gt h)]

theorem abs_orient (s v : ℝ) : |orient s v| = |v| := by unfold orient; split <;> simp

theorem continuous_orient (s : ℝ) : Continuous (orient s) := by unfold orient; split <;> fun_prop

/-- The two cut-value predicates suffice for *any* Boolean sign formula. -/
def agrees (s t : ℝ) := (s = 0 ↔ t = 0) ∧ (0 < s ↔ 0 < t)

theorem agrees_of_pos {s t : ℝ} (hs : s ≠ 0) (ht : 0 < orient s t) : agrees s t := by
  unfold orient at ht; split at ht
  · rename_i h; simp [agrees,h,ht,hs,ht.ne']
  · rename_i h; have ht' : t < 0 := by linarith
    simp [agrees,h,hs,ht'.ne,not_lt.mpr ht'.le]

/-- The open test requested at the end holds throughout a closed ball on
which there is only one successful measured value. -/
theorem isolate_output {o : Type*} [PseudoMetricSpace o] [T1Space o]
    {S U : Set o} (hs : S.Finite) (hu : IsOpen U) {v : o} (hv' : v ∈ U) :
    ∃ r > (0:ℝ), closedBall v r ⊆ U ∧ ∀ y ∈ closedBall v r, y ∈ S → y = v := by
  have op : IsOpen (U ∩ (S \ {v})ᶜ) := hu.inter hs.sdiff.isClosed.isOpen_compl
  obtain ⟨d,hd,hm⟩ := Metric.isOpen_iff.mp op v (by simp [hv'])
  have h := (closedBall_subset_ball (half_lt_self hd)).trans hm
  exact ⟨d/2,half_pos hd,fun _ hy => (h hy).1, fun y hy hS => by
    by_contra he; exact (h hy).2 ⟨hS,he⟩⟩

omit [Fintype A] in
/-- On a compact forbidden boundary, some designated zero test has positive
absolute value. This persists under a common sufficiently small thickening. -/
theorem compact_margin {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (p : A → X → ℝ) (hp : ∀ j, Continuous (p j)) (s : Finset A)
    (hn : ∀ x ∈ K, ∃ j ∈ s, p j x ≠ 0) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, ∃ j ∈ s, δ ≤ |p j x| := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1,one_pos,by simp [he]⟩
  let F (x : X) := ∑ j ∈ s, |p j x|
  have cf : Continuous F := continuous_finsetSum _ (fun j _ => (hp j).abs)
  obtain ⟨w,hw,hm⟩ := hK.exists_isMinOn hne cf.continuousOn
  obtain ⟨i,hi,hp0⟩ := hn w hw
  have hpos : 0 < F w := sum_pos' (fun _ _ => abs_nonneg _) ⟨i,hi,abs_pos.mpr hp0⟩
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  refine ⟨F w / s.card,div_pos hpos hc,fun x hx => ?_⟩
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun j => |p j x|) ⟨i,hi⟩
  refine ⟨j,hj,(div_le_iff₀ hc).mpr ((hm hx).trans ?_)⟩
  simpa [F,mul_comm] using sum_le_sum (s := s) (fun k hk => hmax k hk)

/-- The tube boundary is defined by a *single* low-degree polynomial
independently of which of the tests vanish at a given row. -/
def tubePoly (P : A → Pol (b ⊕ f)) (R h e : ℝ) : Pol (b ⊕ f) :=
  ((∏ i : f, (C (R^2) - X (Sum.inr i)^2)) *
    (∏ j, ((P j)^2-C (h^2))*((P j)^2-C (e^2))))^2

omit [Fintype b] in
theorem tube_degree (P : A → Pol (b ⊕ f)) (R h e : ℝ) :
    (tubePoly P R h e).totalDegree ≤ 4*Fintype.card f + 8*cost P := by
  let a (i : f) : Pol (b ⊕ f) := C (R^2) - X (.inr i)^2
  let g (j : A) (v : ℝ) := (P j)^2 - C (v^2)
  have h₁ (i : f) : (a i).totalDegree ≤ 2 := (totalDegree_sub ..).trans (by simp only [totalDegree_C,totalDegree_X_pow]; decide)
  have h₂ (j : A) (v : ℝ) : (g j v).totalDegree ≤ 2*(P j).totalDegree :=
    (totalDegree_sub ..).trans (max_le (totalDegree_pow ..) (by simp only [totalDegree_C,Nat.zero_le]))
  have d₁ : (∏ i, a i).totalDegree ≤ Fintype.card f * 2 := by
    simpa using (totalDegree_finsetProd univ a).trans (sum_le_sum (fun i _ => h₁ i))
  have d₂ : (∏ j, g j h*g j e).totalDegree ≤ 4*cost P := by
    apply (totalDegree_finsetProd ..).trans; rw [cost,mul_sum]; apply sum_le_sum
    intro j _; exact (totalDegree_mul ..).trans (by have := h₂ j h; have := h₂ j e; omega)
  have hd := totalDegree_mul (∏ i, a i) (∏ j, g j h*g j e)
  have hh := totalDegree_pow ((∏ i, a i)*(∏ j, g j h*g j e)) 2
  change (((∏ i, a i)*(∏ j, g j h*g j e))^2).totalDegree ≤ _; omega

end
end PacketBlock
