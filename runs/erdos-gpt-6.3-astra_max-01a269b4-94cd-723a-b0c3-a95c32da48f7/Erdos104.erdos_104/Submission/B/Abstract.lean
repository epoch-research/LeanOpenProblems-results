import Submission.B.Rank

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

omit [Fintype ι] in
private lemma integral_finset {f : ι → Vec ι → ℝ} {r : ι → ℝ}
    (hf : ∀ j, integral h z (f j) (r j)) (s : Finset ι) :
    integral h z (fun x => ∑ j ∈ s, f j x) (∑ j ∈ s, r j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Z.Sum.zero.cong fun l => by simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((hf j).add ih).cong fun l => by by_cases hl : central l <;> simp [hl]

-- Central lines approximate every supported label, by taking offsets close to zero.
private lemma central_full (hh : EquippedLab h C) (hf : Full h z) (u : Vec ι)
    (hu : ∀ l : Line z, central l → u ⬝ᵥ h.val l = 0) : u = 0 := by
  apply hf u
  intro r x hx
  by_contra hn
  have hc : Continuous (fun y : Vec ι => u ⬝ᵥ y) := continuous_const.dotProduct continuous_id
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x))
    (dist 0 (u ⬝ᵥ x)) (dist_pos.mpr (Ne.symm hn))
  obtain ⟨l,ha,_,hb,hl⟩ := (L.cover hh hx 0 (lt_min hδ one_pos)).witness
  have hb' : l.b^2 < 1 := by simpa using (lt_min_iff.mp hb).2
  have hcl := central_of ha (hb'.trans_le (le_add_of_nonneg_right (sq_nonneg l.m)))
  have hd : dist (u ⬝ᵥ h.val l) (u ⬝ᵥ x) < dist 0 (u ⬝ᵥ x) := hball (lt_min_iff.mp hl).1
  rw [hu l hcl] at hd
  exact lt_irrefl _ hd

theorem rank_le (hh : EquippedLab h C) (hf : Full h z)
    (hint : ∀ f : Vec ι → ℝ, Continuous f → ∃ r, integral h z f r)
    {p D : ℝ} (hp : 0 < p) (hD : 0 < D)
    (hm : integral h z (fun _ => 1) p)
    (hq : ∀ u : Vec ι, ∀ r, integral h z (fun x => (u ⬝ᵥ x)^2) r →
      ∀ l : Line z, central l → p * (u ⬝ᵥ h.val l)^2 ≤ D*r) :
    (Fintype.card ι:ℝ) ≤ D := by
  classical
  -- Form the Gram map from the continuous coordinate tests.
  choose g hg using fun (v : Vec ι) (j : ι) => hint (fun x => x j * (v ⬝ᵥ x))
    ((continuous_apply j).mul (continuous_const.dotProduct continuous_id))
  let G : Vec ι →ₗ[ℝ] Vec ι :=
    { toFun := g
      map_add' := by
        intro u v
        funext j
        exact (hg (u+v) j).eq ((hg u j).add (hg v j)) fun l => by
          by_cases hl : central l <;> simp [hl, add_dotProduct, mul_add]
      map_smul' := by
        intro c u
        funext j
        change g (c • u) j = c * g u j
        exact (hg (c • u) j).eq ((hg u j).mul c) fun l => by
          by_cases hl : central l <;> simp [hl, smul_dotProduct, mul_left_comm] }
  have hG (v : Vec ι) (j : ι) : integral h z (fun x => x j * (v ⬝ᵥ x)) (G v j) := hg v j
  have hbil (u v : Vec ι) : integral h z (fun x => (u ⬝ᵥ x) * (v ⬝ᵥ x)) (u ⬝ᵥ G v) := by
    have hu (j : ι) : integral h z (fun x => u j * (x j * (v ⬝ᵥ x))) (u j * G v j) :=
      ((hG v j).mul (u j)).cong fun l => by by_cases hl : central l <;> simp [hl]
    apply (integral_finset hu Finset.univ).cong
    intro l
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  have hsq (u : Vec ι) : integral h z (fun x => (u ⬝ᵥ x)^2) (u ⬝ᵥ G u) := by
    simpa only [pow_two] using hbil u u
  have hinj : Function.Injective G := by
    intro u v he
    apply sub_eq_zero.mp
    apply central_full hh hf
    intro l hl
    have ht := hq (u-v) _ (hsq (u-v)) l hl
    rw [map_sub, he, sub_self, dotProduct_zero, mul_zero] at ht
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right ht hp) (sq_nonneg _))
  -- The trace of the leverage function is the number of coordinates.
  choose w hw using fun j : ι => LinearMap.surjective_of_injective hinj (Pi.single j 1)
  let P : Vec ι → ℝ := fun x => ∑ j, x j * (w j ⬝ᵥ x)
  have hP : integral h z P (Fintype.card ι : ℝ) := by
    have h1 (j : ι) : integral h z (fun x => x j * (w j ⬝ᵥ x)) 1 := by
      have hj := hG (w j) j
      rwa [hw, Pi.single_eq_same] at hj
    simpa [P] using integral_finset h1 Finset.univ
  -- For a central label x, test the quadratic estimate on its preimage under G.
  have bound (l : Line z) (hl : central l) : p * P (h.val l) ≤ D := by
    let x := h.val l
    let u := ∑ j, x j • w j
    have hu : G u = x := by
      unfold u
      rw [map_sum]
      funext i
      simp [map_smul, hw, Finset.sum_apply, Pi.single_apply]
    have hux : u ⬝ᵥ x = P x := by simp [u, sum_dotProduct, smul_dotProduct, P]
    have ht : p * (u ⬝ᵥ x)^2 ≤ D * (u ⬝ᵥ G u) := hq u _ (hsq u) l hl
    rw [hu, hux, pow_two, ← mul_assoc] at ht
    rcases le_or_gt (P x) 0 with hx | hx
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le hx).trans hD.le
    · exact le_of_mul_le_mul_right ht hx
  apply le_of_mul_le_mul_left _ hp
  rw [mul_comm p D]
  apply (hP.mul p).mono (hm.mul D)
  intro l
  by_cases hl : central l
  · simpa only [if_pos hl, mul_one] using bound l hl
  · simp [hl]

end Erdos104.B
