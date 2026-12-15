import Submission.Bright

/-! # Bounded Gram entries in a nonpositive cone

On each face of the coefficient simplex we choose a direction over the base
field pairing nonpositively with every generator of the face. Removing a
multiple of that direction puts the remaining coefficients on a smaller face.
-/
noncomputable section
namespace Erdos1083
open Module

namespace NSimplex
variable {I E J : Type}

/-- First variation at the maximizing endpoint of a segment. We keep both
mixed terms because the real representatives need not be symmetric. -/
private lemma variation (A : LinearMap.BilinForm ℝ (J → ℝ)) (x y : J → ℝ)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      A ((1-t) • x + t • y) ((1-t) • x + t • y) ≤ A x x) :
    A x y + A y x ≤ A x x + A x x := by
  let S := {t : ℝ | A x y + A y x ≤
    A x x + A x x + t * (A x y + A y x - A x x - A y y)}
  have hclosed : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hs : Set.Ioc (0 : ℝ) 1 ⊆ S := by
    intro t ht
    have hm := h t ht
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at hm
    refine le_of_mul_le_mul_left ?_ ht.1
    linear_combination hm
  have h0 : (0 : ℝ) ∈ S := by
    apply closure_minimal hs hclosed
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  simpa [S] using h0

/-- Evaluation of a real sequence at the first coordinate of the generic index. -/
private def ofSeq (V : Ultrafilter (ℕ × E)) : (ℕ → ℝ) →+* Star V :=
  (Filter.Germ.coeRingHom (V : Filter (ℕ × E))).comp
    (RingHom.pi fun i => Pi.evalRingHom (fun _ : ℕ => ℝ) i.1)

private lemma ofSeq_le (V : Ultrafilter (ℕ × E)) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    ofSeq V f ≤ ofSeq V g := by
  change star V (fun i => f i.1) ≤ star V (fun i => g i.1)
  exact Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun i => h i.1)

private lemma ofSeq_sum (V : Ultrafilter (ℕ × E)) (s : Finset J) (f : ℕ → J → ℝ) :
    ofSeq V (fun n => ∑ i ∈ s, f n i) = ∑ i ∈ s, ofSeq V (fun n => f n i) := by
  rw [← map_sum]
  congr 1
  funext n
  rw [Finset.sum_apply]

private lemma ofSeq_mul (V : Ultrafilter (ℕ × E)) (f g : ℕ → ℝ) :
    ofSeq V (fun n => f n * g n) = ofSeq V f * ofSeq V g := map_mul _ _ _

private lemma ofSeq_add (V : Ultrafilter (ℕ × E)) (f g : ℕ → ℝ) :
    ofSeq V (fun n => f n + g n) = ofSeq V f + ofSeq V g := map_add _ _ _

section Selection
variable [Fintype J]

/-- Maximize the real quadratic on the face supported in `s`. -/
private lemma real_weights (M : Matrix J J ℝ) (s : Finset J) (hne : s.Nonempty) :
    ∃ x : J → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i ∈ s, x i) = 1 ∧ (∀ i ∉ s, x i = 0) ∧
      ∀ k ∈ s, (∑ i, x i * M i k) + (∑ i, M k i * x i) ≤
        (∑ i, ∑ j, x i * M i j * x j) + (∑ i, ∑ j, x i * M i j * x j) := by
  classical
  let S := stdSimplex ℝ J ∩ {x : J → ℝ | ∀ i ∉ s, x i = 0}
  have hcompact : IsCompact S := by
    refine (isCompact_stdSimplex ℝ J).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have hvertex (k : J) (hk : k ∈ s) : Pi.single k 1 ∈ S := by
    refine ⟨single_mem_stdSimplex ℝ k, fun i hi => ?_⟩
    exact Pi.single_eq_of_ne (show i ≠ k from fun e => hi (e.symm ▸ hk)) _
  have hcont : Continuous (fun x => M.toBilin' x x) := by
    simp only [Matrix.toBilin'_apply]
    fun_prop
  obtain ⟨k, hk⟩ := hne
  obtain ⟨x, hx, hm⟩ := hcompact.exists_isMaxOn ⟨_, hvertex k hk⟩ hcont.continuousOn
  have hsum : (∑ i ∈ s, x i) = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hx.2 i hi)).trans hx.1.2
  refine ⟨x, hx.1.1, hsum, hx.2, fun j hj => ?_⟩
  have hy := hvertex j hj
  have hvar := variation M.toBilin' x (Pi.single j 1) (by
    intro t ht
    apply hm
    refine ⟨convex_stdSimplex ℝ J hx.1 hy.1 (sub_nonneg.mpr ht.2) ht.1.le (by ring), ?_⟩
    intro i hi
    simp [hx.2 i hi, hy.2 i hi])
  simpa [Matrix.toBilin'_apply, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_irrel]
    using hvar

/-- Transfer only the linear and quadratic inequalities at a maximizer, not
maximality or nonpositivity of any individual real matrix. -/
private lemma weights [Fintype I] {V : Ultrafilter (ℕ × E)}
    {B : LinearMap.BilinForm (Star V) (I → Star V)}
    (hb : BOver (base V) B) (hs : B.IsSymm) (v : J → I → Star V)
    (hv : ∀ i, Over (base V) (v i))
    (hcone : ∀ r : J → Star V, (∀ i, 0 ≤ r i) → B (∑ i, r i • v i) (∑ i, r i • v i) ≤ 0)
    (s : Finset J) (hne : s.Nonempty) :
    ∃ a : J → Star V, (∀ i, a i ∈ base V) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i ∈ s, a i) = 1 ∧
      ∀ k ∈ s, B (∑ i ∈ s, a i • v i) (v k) ≤ 0 := by
  have hrep : ∀ i j, ∃ f : ℕ → ℝ, ofSeq V f = B (v i) (v j) :=
    fun i j => hb _ _ (hv i) (hv j)
  choose m hm using hrep
  let M (n : ℕ) : Matrix J J ℝ := Matrix.of fun i j => m i j n
  choose x hx hsum hzero hvar using fun n => real_weights (M n) s hne
  let a (i : J) := ofSeq V (fun n => x n i)
  have ha (i : J) : 0 ≤ a i := by
    rw [← map_zero (ofSeq V)]
    exact ofSeq_le V (f := 0) (g := fun n => x n i) (fun n => hx n i)
  refine ⟨a, fun i => ⟨fun n => x n i, rfl⟩, ha, ?_, ?_⟩
  · have he : (fun n => ∑ i ∈ s, x n i) = (1 : ℕ → ℝ) := funext hsum
    simpa only [ofSeq_sum, map_one] using congrArg (ofSeq V) he
  · have he : (∑ i ∈ s, a i • v i) = ∑ i, a i • v i := by
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
      have hz : (fun n => x n i) = (0 : ℕ → ℝ) := funext fun n => hzero n i hi
      simp [a, hz]
    intro k hk
    rw [he]
    refine le_trans ?_ (hcone a ha)
    have h := ofSeq_le V (fun n => hvar n k hk)
    simp only [M, Matrix.of_apply, ofSeq_add, ofSeq_sum, ofSeq_mul, hm] at h
    let u := ∑ i, a i • v i
    have hmix : B u (v k) + B (v k) u ≤ B u u + B u u := by
      unfold u a
      rw [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
        LinearMap.BilinForm.sum_left]
      simpa only [LinearMap.BilinForm.sum_right, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, mul_assoc, mul_comm, mul_left_comm] using h
    rw [hs.eq (v k) u] at hmix
    exact le_of_not_gt fun hgt => (add_lt_add hgt hgt).not_ge hmix

end Selection

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The minimum ratio puts the residual on a facet, allowing ratios of zero. -/
private lemma facet (s : Finset J) (a c : J → K) (ha : ∀ i, 0 ≤ a i)
    (ha1 : (∑ i ∈ s, a i) = 1) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∃ k ∈ s, ∃ d : K, 0 ≤ d ∧ c k - d * a k = 0 ∧ ∀ i ∈ s, 0 ≤ c i - d * a i := by
  have hp : ∃ i ∈ s, 0 < a i :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => ha i)).mp (by rw [ha1]; exact zero_lt_one)
  have hf : (s.filter fun i => 0 < a i).Nonempty := Finset.filter_nonempty_iff.mpr hp
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun i => c i / a i) hf
  obtain ⟨hk, hak⟩ := Finset.mem_filter.mp hk
  refine ⟨k, hk, c k / a k, div_nonneg (hc k hk) hak.le,
    sub_eq_zero.mpr (div_mul_cancel₀ _ hak.ne').symm, fun i hi => sub_nonneg.mpr ?_⟩
  rcases (ha i).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    exact hc i hi
  · exact (le_div_iff₀ hpos).mp (hmin i (Finset.mem_filter.mpr ⟨hi, hpos⟩))

/-- Use the slot of the removed generator for the chosen direction. The last
invariant keeps every nonpositive pairing with the generators, so in particular
it controls pairings with all directions chosen earlier in the induction. -/
private lemma decompose {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}
    (hs : B.IsSymm) (v : J → I → K) (hv : ∀ i, Over F (v i)) (hw : ∀ i, v i ∈ W)
    (pick : ∀ s : Finset J, s.Nonempty →
      ∃ a : J → K, (∀ i, a i ∈ F) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i ∈ s, a i) = 1 ∧
        ∀ k ∈ s, B (∑ i ∈ s, a i • v i) (v k) ≤ 0)
    (s : Finset J) (c : J → K) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∃ (u : J → I → K) (t : J → K), (∀ i, Over F (u i)) ∧ (∀ i, u i ∈ W) ∧
      (∑ i ∈ s, t i • u i) = (∑ i ∈ s, c i • v i) ∧
      (∀ i j, B (t i • u i) (t j • u j) ≤ 0) ∧
      (∀ p, (∀ i ∈ s, B p (v i) ≤ 0) → ∀ i, B p (t i • u i) ≤ 0) := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨v, fun _ => 0, hv, hw, by simp, by simp, by simp⟩
    obtain ⟨a, haF, ha, ha1, hav⟩ := pick s hne
    obtain ⟨k, hk, d, hd, hzero, hrest⟩ := facet s a c ha ha1 hc
    obtain ⟨u, t, hu, huW, hsum, hneg, hprev⟩ :=
      ih (s.erase k) (Finset.erase_ssubset hk) (fun i => c i - d * a i)
        (fun i hi => hrest i (Finset.mem_of_mem_erase hi))
    let y := ∑ i ∈ s, a i • v i
    have hyF : Over F y := by
      intro j
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact F.sum_mem fun i _ => F.mul_mem (haF i) (hv i j)
    have hyW : y ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hw i)
    have hscale (p : I → K) (hp : ∀ i ∈ s, B p (v i) ≤ 0) : B p (d • y) ≤ 0 := by
      rw [LinearMap.BilinForm.smul_right]
      refine mul_nonpos_of_nonneg_of_nonpos hd ?_
      unfold y
      rw [LinearMap.BilinForm.sum_right]
      refine Finset.sum_nonpos fun i hi => ?_
      rw [LinearMap.BilinForm.smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (ha i) (hp i hi)
    have hyneg (i : J) (hi : i ∈ s) : B (d • y) (v i) ≤ 0 := by
      rw [LinearMap.BilinForm.smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hd (hav i hi)
    have hcross := hprev (d • y) fun i hi => hyneg i (Finset.mem_of_mem_erase hi)
    refine ⟨fun i => if i = k then y else u i, fun i => if i = k then d else t i,
      ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro i
      split_ifs
      · exact hyF
      · exact hu i
    · intro i
      split_ifs
      · exact hyW
      · exact huW i
    · rw [← Finset.add_sum_erase _ _ hk, if_pos rfl, if_pos rfl]
      calc
        _ = d • y + ∑ i ∈ s.erase k, t i • u i := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [if_neg (Finset.ne_of_mem_erase hi)]
        _ = d • y + ∑ i ∈ s, (c i - d * a i) • v i := by
          rw [hsum, ← Finset.add_sum_erase _ (fun i => (c i - d * a i) • v i) hk,
            hzero, zero_smul, zero_add]
        _ = _ := by
          simp only [y, sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
          abel
    · intro i j
      split_ifs
      · exact hscale _ hyneg
      · exact hcross j
      · rw [hs.eq]
        exact hcross i
      · exact hneg i j
    · intro p hp i
      split_ifs
      · exact hscale _ hp
      · exact hprev p (fun j hj => hp j (Finset.mem_of_mem_erase hj)) i

/-- A nonpositive array of total mass `-1` has each entry in `[-1, 0]`. -/
private lemma entry_bound [Fintype J] (G : J → J → K) (hn : ∀ i j, G i j ≤ 0)
    (hsum : (∑ i, ∑ j, G i j) = -1) (i j : J) : |G i j| ≤ 1 := by
  rw [abs_of_nonpos (hn i j)]
  have h0 (i j : J) : 0 ≤ -G i j := neg_nonneg.mpr (hn i j)
  calc
    -G i j ≤ ∑ k, -G i k :=
      Finset.single_le_sum (f := fun k => -G i k) (fun k _ => h0 i k) (Finset.mem_univ j)
    _ ≤ ∑ k, ∑ l, -G k l :=
      Finset.single_le_sum (f := fun k => ∑ l, -G k l)
        (fun k _ => Finset.sum_nonneg fun l _ => h0 k l) (Finset.mem_univ i)
    _ = 1 := by simp only [Finset.sum_neg_distrib, hsum, neg_neg]

end NSimplex

variable {I E J : Type} [Fintype I] [Fintype J] {V : Ultrafilter (ℕ × E)}
  {B : LinearMap.BilinForm (Star V) (I → Star V)} {W : Plane I (Star V)} {z : I → Star V}

lemma cone_gram (hb : BOver (base V) B) (hs : B.IsSymm) (hz : B z z = -1)
    (v : J → I → Star V) (c : J → Star V)
    (hv : ∀ j, Over (base V) (v j)) (hw : ∀ j, v j ∈ W)
    (hc : ∀ j, 0 ≤ c j) (he : (∑ j, c j • v j) = z)
    (hcone : ∀ r : J → Star V, (∀ j, 0 ≤ r j) → B (∑ j, r j • v j) (∑ j, r j • v j) ≤ 0) :
    ∃ (u : J → I → Star V) (t : J → Star V), (∀ j, Over (base V) (u j)) ∧ (∀ j, u j ∈ W) ∧
      (∑ j, t j • u j) = z ∧ (∀ i j, StdBound (B (t i • u i) (t j • u j))) := by
  obtain ⟨u, t, hu, huW, hrepr, hneg, _⟩ := NSimplex.decompose hs v hv hw
    (NSimplex.weights hb hs v hv hcone) Finset.univ c (fun i _ => hc i)
  have hsum := hrepr.trans he
  have hall : (∑ i, ∑ j, B (t i • u i) (t j • u j)) = -1 := by
    have h : B (∑ i, t i • u i) (∑ i, t i • u i) = -1 := by rw [hsum, hz]
    rw [LinearMap.BilinForm.sum_left] at h
    simpa only [LinearMap.BilinForm.sum_right] using h
  refine ⟨u, t, hu, huW, hsum, fun i j => ⟨1, ?_⟩⟩
  rw [Nat.cast_one]
  exact NSimplex.entry_bound (fun k l => B (t k • u k) (t l • u l)) hneg hall i j

end Erdos1083
