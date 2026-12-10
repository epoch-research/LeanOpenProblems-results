import Submission.Core

/-! Turn a shuffled system with separated leading data into a convex unit-distance graph. -/

namespace E97
open Filter EuclideanGeometry
open scoped Topology RealInnerProductSpace

noncomputable section

structure AngleKit where
  arg : ℝ → ℝ → ℝ → ℝ → ℝ
  lim : ∀ u v x, Tendsto (fun e : ℝ => arg u v x e / e) (𝓝[>] 0) (𝓝 x)
  law : ∀ u v x : ℝ, x^2 = u + v → ∀ᶠ e : ℝ in 𝓝[>] 0,
    (rad u e)^2 + (rad v e)^2 + 2 * rad u e * rad v e * Real.cos (arg u v x e) = 1
  support : ∀ (u v x : ℝ) (f : ℝ → ℝ), v - u < 2*x^2 →
    Tendsto (fun e => f e / e) (𝓝[>] 0) (𝓝 x) → ∀ᶠ e : ℝ in 𝓝[>] 0,
      rad v e * Real.cos (f e) < rad u e

private def polar (r t : ℝ) : ℝ² := !₂[r * Real.cos t, r * Real.sin t]

private theorem inner_polar (r s t u : ℝ) : inner ℝ (polar r t) (polar s u) =
    r * (s * Real.cos (t-u)) := by
  simp [polar, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

private theorem sq_polar (r t : ℝ) : ‖polar r t‖ ^ 2 = r^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_polar]
  simp [sq]

private theorem self_polar (r t : ℝ) : inner ℝ (polar r t) (polar r t) = r*r := by
  rw [inner_polar, sub_self, Real.cos_zero, mul_one]

private theorem same_radius_support {p q : ℝ²} (h : ‖q‖ ^ 2 = ‖p‖ ^ 2) (hpq : p ≠ q) :
    inner ℝ p q < inner ℝ p p := by
  have hp : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
  rw [norm_sub_sq_real, h] at hp
  rw [real_inner_self_eq_norm_sq]
  linarith

private theorem radial_convex {S : Finset ℝ²}
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → inner ℝ p q < inner ℝ p p) : ConvexIndep (S : Set ℝ²) := by
  intro p hp hm
  have H := convexHull_min (t := {q : ℝ² | inner ℝ p q < inner ℝ p p})
    (s := (S : Set ℝ²) \ {p}) (fun q hq => h p hp q hq.1 (Ne.symm hq.2))
    (convex_halfSpace_lt ((innerₗ ℝ² p).isLinear) (inner ℝ p p)) hm
  exact lt_irrefl (inner ℝ p p) (show inner ℝ p p < inner ℝ p p from H)

private theorem rad_pos (u : ℝ) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < rad u e := by
  have h0 : Continuous (rad u) := by unfold rad; fun_prop
  have h := (h0.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  exact h.eventually_const_lt (by norm_num [rad])

private theorem weighted_lim (D : Seed) (K : AngleKit) (w : D.R × D.L → ℕ) :
    Tendsto (fun e => weighted D w (fun r j => K.arg (D.U j) (D.V r) (D.X j - D.Y r) e) / e)
      (𝓝[>] 0) (𝓝 (weighted D w (fun r j => D.X j - D.Y r))) := by
  simp only [weighted, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun p _ => (tendsto_const_nhds.mul (K.lim _ _ _))

private theorem zero_of_quot_lim {f : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun e => f e / e) (𝓝[>] 0) (𝓝 x)) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh := h.mul he
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with e he
  exact div_mul_cancel₀ _ (ne_of_gt he)

private theorem packet_support {I J : Type} [Finite I] (K : AngleKit) (lab : I → J)
    (U X : J → ℝ) (f : I → ℝ → ℝ) (c s : ℝ) (hs : s = 1 ∨ s = -1)
    (sep : ∀ j k, j ≠ k → U k - U j < 2*(X k-X j)^2)
    (hf : ∀ i, Tendsto (fun e => f i e / e) (𝓝[>] 0) (𝓝 (c + X (lab i)))) :
    let P := fun e i => polar (s * rad (U (lab i)) e) (f i e)
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i k, lab i ≠ lab k ∨ P e i ≠ P e k →
      inner ℝ (P e i) (P e k) < inner ℝ (P e i) (P e i) := by
  dsimp only
  apply eventually_all.2; intro i; apply eventually_all.2; intro k
  by_cases hik : lab i = lab k
  · filter_upwards with e hne
    exact same_radius_support (by simp only [sq_polar, hik]) (hne.resolve_left (not_not_intro hik))
  · have hsub := (hf i).sub (hf k)
    simp only [← sub_div, add_sub_add_left_eq_sub] at hsub
    have hsep := K.support (U (lab i)) (U (lab k)) (X (lab i) - X (lab k))
      (fun e => f i e - f k e) (by nlinarith [sep _ _ hik]) hsub
    filter_upwards [hsep,rad_pos (U (lab i))] with e he hpos _
    rw [inner_polar, self_polar]
    rcases hs with rfl | rfl <;> simpa using (mul_lt_mul_of_pos_left he hpos)


/-- A geometric graph in the Euclidean plane with four common-unit neighbors at every site. -/
theorem realize (D : Seed) (N : Net D) (K : AngleKit) :
    ∃ S : Finset ℝ², S.Nonempty ∧ ConvexIndep (S : Set ℝ²) ∧
      ∀ p ∈ S, ∃ f : Fin 4 → ℝ², Function.Injective f ∧ ∀ k, f k ∈ S ∧ dist p (f k) = 1 := by
  classical
  let g := fun e r j => K.arg (D.U j) (D.V r) (D.X j-D.Y r) e
  let fA := fun a e => weighted D (N.wA a) (g e)
  let fB := fun b e => weighted D (N.wB b) (g e)
  let A := fun e a => polar (rad (D.U (N.lab a)) e) (fA a e)
  let B := fun e b => polar (-rad (D.V (N.slot b)) e) (fB b e)
  have hA a : Tendsto (fun e => fA a e / e) (𝓝[>] 0) (𝓝 (N.C+D.X (N.lab a))) := by
    rw [← N.sumA]; exact weighted_lim D K _
  have hB b : Tendsto (fun e => fB b e / e) (𝓝[>] 0) (𝓝 (N.C+D.Y (N.slot b))) := by
    rw [← N.sumB]; exact weighted_lim D K _
  have sa : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ a a', N.lab a ≠ N.lab a' ∨ A e a ≠ A e a' →
      inner ℝ (A e a) (A e a') < inner ℝ (A e a) (A e a) := by
    simpa only [one_mul] using packet_support K N.lab D.U D.X fA N.C 1 (Or.inl rfl) D.sepL hA
  have sb : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ b b', N.slot b ≠ N.slot b' ∨ B e b ≠ B e b' →
      inner ℝ (B e b) (B e b') < inner ℝ (B e b) (B e b) := by
    simpa only [neg_one_mul] using packet_support K N.slot D.V D.Y fB N.C (-1) (Or.inr rfl) D.sepR hB
  have sc : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ a b, inner ℝ (A e a) (B e b) < 0 := by
    apply eventually_all.2; intro a; apply eventually_all.2; intro b
    have h := (zero_of_quot_lim (hA a)).sub (zero_of_quot_lim (hB b))
    have hcos := Real.continuous_cos.continuousAt.tendsto.comp h
    simp only [sub_self,Real.cos_zero] at hcos
    filter_upwards [rad_pos (D.U (N.lab a)),rad_pos (D.V (N.slot b)),
      hcos.eventually_const_lt (zero_lt_one : (0:ℝ)<1)] with e h1 h2 h3
    dsimp [A,B]; rw [inner_polar]
    exact mul_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h2) h3)
  have unit : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ a b, N.adj a b → dist (A e a) (B e b) = 1 := by
    apply eventually_all.2; intro a; apply eventually_all.2; intro b
    by_cases hab : N.adj a b
    · have H := K.law _ _ _ (D.law _ _ (N.valid a b hab))
      filter_upwards [H] with e he _
      have hdiff : fA a e - fB b e = g e (N.slot b) (N.lab a) := N.diff a b hab (g e)
      have sqd := norm_sub_sq_real (A e a) (B e b)
      rw [show ‖A e a‖^2 = _ from sq_polar _ _, show ‖B e b‖^2 = _ from sq_polar _ _,
        show inner ℝ (A e a) (B e b) = _ from inner_polar _ _ _ _, hdiff] at sqd
      change (rad _ e)^2 + (rad _ e)^2 + 2 * rad _ e * rad _ e * Real.cos (g e (N.slot b) (N.lab a)) = 1 at he
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (A e a - B e b)]
    · exact .of_forall fun _ h => (hab h).elim
  obtain ⟨e, hSA, hSB, hSC, hunit⟩ := (sa.and (sb.and (sc.and unit))).exists
  let S : Finset ℝ² := Finset.univ.image (A e) ∪ Finset.univ.image (B e)
  have memA a : A e a ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have memB b : B e b ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have casesS {p} (hp : p ∈ S) : (∃ a, A e a = p) ∨ (∃ b, B e b = p) := by
    simpa [S] using hp
  refine ⟨S, ⟨_, memA (Classical.choice N.nonemptyA)⟩, radial_convex ?_, ?_⟩
  · intro p hp q hq hn
    rcases casesS hp with ⟨a,rfl⟩ | ⟨b,rfl⟩ <;> rcases casesS hq with ⟨a',rfl⟩ | ⟨b',rfl⟩
    · exact hSA _ _ (Or.inr hn)
    · exact (hSC _ _).trans_le (real_inner_self_nonneg)
    · rw [real_inner_comm]; exact (hSC _ _).trans_le real_inner_self_nonneg
    · exact hSB _ _ (Or.inr hn)
  · intro p hp
    rcases casesS hp with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · obtain ⟨f,hf,ha⟩ := N.manyA a
      refine ⟨fun k => B e (f k), ?_, fun k => ⟨memB _, hunit _ _ (ha k)⟩⟩
      intro i j hij
      by_contra hne
      have hs := hSB (f i) (f j) (Or.inl (fun eq => hne (hf eq)))
      change B e (f i) = B e (f j) at hij
      rw [hij] at hs
      exact (lt_irrefl _ hs)
    · obtain ⟨f,hf,hb⟩ := N.manyB b
      refine ⟨fun k => A e (f k), ?_, fun k => ⟨memA _, (dist_comm _ _).trans (hunit _ _ (hb k))⟩⟩
      intro i j hij
      by_contra hne
      have hs := hSA (f i) (f j) (Or.inl (fun eq => hne (hf eq)))
      change A e (f i) = A e (f j) at hij
      rw [hij] at hs
      exact (lt_irrefl _ hs)

end
end E97
