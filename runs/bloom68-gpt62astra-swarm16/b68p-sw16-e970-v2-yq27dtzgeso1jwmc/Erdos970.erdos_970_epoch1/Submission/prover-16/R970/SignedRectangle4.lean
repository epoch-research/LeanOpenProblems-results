import Submission.R970.EndpointInverse4
import Submission.R970.ListGrid4

/-!
# Endpoint inverse on the actual signed translate and the producer's free prime lists

The phase is computed directly at `r (d*h) = ((z : ZMod (d*h)).val)` with
`d = m*P*g.prod`, for every list in the producer's grid. No pair/row projection
hypotheses or list sampling assumptions remain.
-/
namespace Erdos970.EndpointInverse4
open Finset Grid4 DigitalCRT4 DigitalDecode4 RadialFreeze4
open scoped BigOperators Classical
noncomputable section

variable {s v P h m : ℕ} {D : PrimeBox (Fin s)} {G : Finset (List ℕ)}

/-- Both first-block coprimalities of the primitive digital CRT are consequences
of the actual squarefree parent and its disjointness from the tested core factor. -/
theorem leaf_splits (grid : D.IsListGrid G) (sq : ∀ g ∈ G, Squarefree (m*P*g.prod))
    (cop : ∀ g ∈ G, (m*P*g.prod).Coprime h) :
    (m*h).Coprime P ∧ ∀ x r, ((m*h)*P).Coprime (D.radius x r) := by
  have localSplit (g : List ℕ) (hg : g ∈ G) :
      (m*h).Coprime P ∧ ((m*h)*P).Coprime g.prod := by
    obtain ⟨hMPG,hMP,_⟩ := Nat.squarefree_mul_iff.mp (sq g hg)
    have hMP' := (Nat.squarefree_mul_iff.mp hMP).1
    obtain ⟨hA,hB⟩ := Nat.coprime_mul_iff_left.mp (cop g hg)
    obtain ⟨_,hp⟩ := Nat.coprime_mul_iff_left.mp hA
    refine ⟨Nat.coprime_mul_iff_left.mpr ⟨hMP', hp.symm⟩, ?_⟩
    rw [Nat.mul_right_comm m h P]
    exact Nat.coprime_mul_iff_left.mpr ⟨hMPG,hB.symm⟩
  obtain ⟨g,hg⟩ := grid.nonempty
  exact ⟨(localSplit g hg).1,(grid.forall_radius_iff _).mpr fun u hu ↦ (localSplit u hu).2⟩

/-- A real signed-translate Fourier column in exactly the old list coordinates.
The inner value uses the combined conductor at each list, not the sum of
separately represented digits. -/
def signedListMean (G : Finset (List ℕ)) (m P h : ℕ) (z k : ℤ) (e : ℝ) : ℂ :=
  (∑ g ∈ G, let N := m*P*g.prod*h
    phase ((k:ℝ)*(((z : ZMod N).val : ℝ) - e) / N)) / G.card

/-- Exact complex identity, prior to the norm or any estimate. -/
theorem physicalMean_eq_signedListMean [NeZero (m*h)] [NeZero P] (grid : D.IsListGrid G)
    (hv : (m*h).Coprime P) (hg : ∀ x r, ((m*h)*P).Coprime (D.radius x r)) (z k : ℤ) (e : ℝ) :
    D.physicalMean hv hg (z : ZMod (m*h)) (fun q ↦ (z : ZMod q)) k e = signedListMean G m P h z k e := by
  rw [grid.physicalMean_eq_sum_div_residue hv hg (fun q ↦ (z:ZMod q)) ?_ k e]
  · unfold signedListMean
    congr 1
    refine sum_congr rfl fun g _ ↦ ?_
    rw [show m * h * P * g.prod = m * P * g.prod * h by ac_rfl]
  · intro g hg q hmem
    have hn : NeZero (m*h*P*g.prod) := ⟨(Nat.mul_pos (Nat.pos_of_neZero _) (grid.prod_pos hg)).ne'⟩
    have hd : q ∣ m*h*P*g.prod := by
      rcases hmem with rfl | rfl | hq
      · exact (dvd_mul_right ..).trans (dvd_mul_right ..)
      · exact (dvd_mul_left ..).trans (dvd_mul_right ..)
      · exact (List.dvd_prod hq).trans (dvd_mul_left ..)
    rw [← ZMod.cast_eq_val (R := ZMod q), ZMod.cast_intCast hd]

/-- No terminal-dependent kernel data other than the original translate and the
finite row. Density and template are the same as on the genuine product grid. -/
theorem Rectangle.dense_signed {n H : ℕ} {δ U T W : ℝ} (R : Rectangle D n δ H U T W)
    {m P h : ℕ} [NeZero m] [NeZero P] [NeZero h] (grid : D.IsListGrid G)
    (sq : ∀ g ∈ G, Squarefree (m*P*g.prod)) (cop : ∀ g ∈ G, (m*P*g.prod).Coprime h)
    (z k : ℤ) (hk : k ≠ 0) (hk' : |(k:ℝ)| ≤ T) (e : ℝ) (he : e ∈ Set.Icc 0 (H:ℝ))
    (hrow : ∀ g ∈ G, (H:ℝ) / ((m*P*g.prod:ℕ):ℝ) ≤ W)
    (bias : δ ≤ ‖signedListMean G m P h z k e‖) :
    ∃ θ ∈ templates D n δ k, (δ^3/1000)*D.R.card ≤
      ((matchSet D.R (pre (z:ZMod (m*h)) (fun q ↦ (z:ZMod q))) θ P
        (pre (z:ZMod (m*h)) (fun q ↦ (z:ZMod q)) P)).card : ℝ) := by
  obtain ⟨hv,hg⟩ := leaf_splits grid sq cop
  refine R.dense hv hg _ _ _ hk hk' _ he ?_ ?_
  · let x : D.Vertex := fun a ↦ Classical.choice (D.axis_ne a).to_subtype
    let r : D.R := Classical.choice D.row_ne.to_subtype
    refine ⟨x,r, le_trans (b := (H:ℝ)/(m * P * D.radius x r : ℕ)) ?_ ?_⟩
    · apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_neZero _) (D.radius_pos x r)))
      have hh : m*P*D.radius x r ≤ m*h*P*D.radius x r := by
        gcongr
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_neZero h)
      exact_mod_cast hh
    · simpa only [PrimeBox.prod_encode] using hrow _ (grid.encode_mem x r)
  · simpa only [physicalMean_eq_signedListMean grid hv hg] using bias

end
end Erdos970.EndpointInverse4
