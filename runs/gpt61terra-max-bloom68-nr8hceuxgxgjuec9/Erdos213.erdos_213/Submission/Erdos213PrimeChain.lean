import Submission.Erdos213UnitObstruction
import Submission.Erdos213ParityResearch

/-! Divisibility-chain obstruction. -/
namespace Erdos213PrimeChain
open EuclideanGeometry Erdos213ParityResearch Erdos213UnitObstruction
open scoped EuclideanGeometry

lemma noncollinear_scale (c : ℝ) (hc : c ≠ 0) (a b x : ℝ²)
    (h : ¬ Collinear ℝ ({a,b,x} : Set ℝ²)) :
    ¬ Collinear ℝ ({c • a,c • b,c • x} : Set ℝ²) := by
  intro hh
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (show c • a ∈ ({c • a,c • b,c • x} : Set ℝ²) by simp)).mp hh
  apply h
  apply (collinear_iff_of_mem (show a ∈ ({a,b,x} : Set ℝ²) by simp)).mpr
  refine ⟨c⁻¹ • v, ?_⟩
  intro z hz
  have hz' : c • z ∈ ({c • a,c • b,c • x} : Set ℝ²) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  obtain ⟨r,hr⟩ := hv (c • z) hz'
  refine ⟨r, ?_⟩
  have hR := congrArg (fun w : ℝ² => c⁻¹ • w) hr
  simpa [vadd_eq_add, smul_add, smul_smul, hc, mul_comm, mul_left_comm] using hR

lemma scaled_distance (m : ℝ) (hm : 0 < m) (a b : ℝ²) :
    dist (m⁻¹ • a) (m⁻¹ • b) = dist a b / m := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
  ring

/-- If some nonzero distance divides all distances, scaling it to one gives
an integral-distance set with a unit edge, so there are at most three points
in semi-general position.  No circle hypothesis is needed. -/
theorem edge_divides_all_implies_at_most_three {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (h : DistanceIntegral S)
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (m : ℤ) (hm : 0 < m)
    (hbase : intDist a b = m)
    (hdiv : ∀ x ∈ S, ∀ y ∈ S, m ∣ intDist x y) : S.ncard ≤ 3 := by
  by_contra hn
  have hc : 4 ≤ S.ncard := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbaseR : dist a b = (m : ℝ) := by rw [←intDist_cast h ha hb, hbase]
  have hab : a ≠ b := by
    intro hh
    subst b
    simp at hbaseR
    linarith
  have hpair : ({a,b} : Set ℝ²) ⊆ S := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  have hc' : (S \ {a,b}).ncard = S.ncard - 2 := by
    rw [Set.ncard_sdiff hpair (by simp), Set.ncard_pair hab]
  have hlarge : 1 < (S \ {a,b}).ncard := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := (Set.one_lt_ncard_iff (hf.subset Set.sdiff_subset)).mp hlarge
  obtain ⟨hxS,hxnot⟩ := hx
  obtain ⟨hyS,hynot⟩ := hy
  have hxne : x ≠ a ∧ x ≠ b := by simpa using hxnot
  have hyne : y ≠ a ∧ y ≠ b := by simpa using hynot
  have hcolx := htri ha hb hxS hab hxne.2.symm hxne.1.symm
  have hcoly := htri ha hb hyS hab hyne.2.symm hyne.1.symm
  have scaled_int (u v : ℝ²) (hu : u ∈ S) (hv : v ∈ S) :
      dist ((m : ℝ)⁻¹ • u) ((m : ℝ)⁻¹ • v) ∈ Set.range (Int.cast : ℤ → ℝ) := by
    obtain ⟨z,hz⟩ := hdiv u hu v hv
    refine ⟨z, ?_⟩
    rw [scaled_distance _ hmR]
    have hh : dist u v = (m : ℝ)*(z : ℝ) := by
      rw [←intDist_cast h hu hv, hz]
      push_cast
      rfl
    rw [hh]
    field_simp
  have hscaledbase : dist ((m : ℝ)⁻¹ • a) ((m : ℝ)⁻¹ • b) = 1 := by
    rw [scaled_distance _ hmR, hbaseR]
    field_simp
  have hscaledxy : (m : ℝ)⁻¹ • x ≠ (m : ℝ)⁻¹ • y := by
    intro hh
    apply hxy
    have hh' := congrArg (fun v : ℝ² => (m : ℝ) • v) hh
    simpa [smul_smul, ne_of_gt hmR] using hh'
  exact no_four_with_unit_edge ((m : ℝ)⁻¹ • a) ((m : ℝ)⁻¹ • b)
    ((m : ℝ)⁻¹ • x) ((m : ℝ)⁻¹ • y) hscaledbase
    (noncollinear_scale _ (inv_ne_zero (ne_of_gt hmR)) a b x hcolx)
    (noncollinear_scale _ (inv_ne_zero (ne_of_gt hmR)) a b y hcoly) hscaledxy
    (scaled_int x a hxS ha) (scaled_int x b hxS hb)
    (scaled_int y a hyS ha) (scaled_int y b hyS hb) (scaled_int y x hyS hxS)

/-- A semi-general-position integral-distance set whose nonzero distances
are all powers of a single positive integer has at most three points. -/
theorem single_base_distances_at_most_three {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (h : DistanceIntegral S) (p : ℤ) (hp : 0 < p)
    (hpow : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ k : ℕ, intDist a b = p^k) : S.ncard ≤ 3 := by
  classical
  by_contra hn
  have hlarge : 1 < S.ncard := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := (Set.one_lt_ncard_iff hf).mp hlarge
  let P : ℕ → Prop := fun k => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ intDist a b = p^k
  obtain ⟨j,hj⟩ := hpow x hx y hy hxy
  have hex : ∃ k, P k := ⟨j,x,hx,y,hy,hxy,hj⟩
  obtain ⟨a,ha,b,hb,hab,hbase⟩ := Nat.find_spec hex
  have hdiv : ∀ u ∈ S, ∀ v ∈ S, p^(Nat.find hex) ∣ intDist u v := by
    intro u hu v hv
    by_cases huv : u = v
    · subst v
      simp [intDist]
    · obtain ⟨k,hk⟩ := hpow u hu v hv huv
      have hmin : Nat.find hex ≤ k := Nat.find_min' hex ⟨u,hu,v,hv,huv,hk⟩
      rw [hk]
      exact pow_dvd_pow p hmin
  have hh := edge_divides_all_implies_at_most_three hf htri h ha hb
    (p^(Nat.find hex)) (pow_pos hp _) hbase hdiv
  exact hn hh

/-- At least four points force two distances that are incomparable under
divisibility.  Equivalently, divisibility-chain distances give at most three. -/
theorem divisibility_chain_at_most_three {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (h : DistanceIntegral S)
    (hchain : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ c ∈ S, ∀ d ∈ S, c ≠ d →
      intDist a b ∣ intDist c d ∨ intDist c d ∣ intDist a b) : S.ncard ≤ 3 := by
  classical
  by_contra hn
  have hlarge : 1 < S.ncard := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := (Set.one_lt_ncard_iff hf).mp hlarge
  have hpos (u v : ℝ²) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
      0 < intDist u v := by
    have hr : (0 : ℝ) < (intDist u v : ℝ) := by
      rw [intDist_cast h hu hv]
      exact dist_pos.mpr huv
    exact_mod_cast hr
  let P : ℕ → Prop := fun n => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ intDist a b = (n : ℤ)
  have hN (u v : ℝ²) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
      P (intDist u v).toNat := by
    refine ⟨u,hu,v,hv,huv,?_⟩
    exact (Int.toNat_of_nonneg (le_of_lt (hpos u v hu hv huv))).symm
  have hex : ∃ n, P n := ⟨(intDist x y).toNat, hN x y hx hy hxy⟩
  obtain ⟨a,ha,b,hb,hab,hbase⟩ := Nat.find_spec hex
  have hm : 0 < (Nat.find hex : ℤ) := by rw [←hbase]; exact hpos a b ha hb hab
  have hdiv : ∀ u ∈ S, ∀ v ∈ S, (Nat.find hex : ℤ) ∣ intDist u v := by
    intro u hu v hv
    by_cases huv : u = v
    · subst v
      simp [intDist]
    · have hmin : Nat.find hex ≤ (intDist u v).toNat := Nat.find_min' hex (hN u v hu hv huv)
      have hminZ : (Nat.find hex : ℤ) ≤ intDist u v := by
        have hh : (Nat.find hex : ℤ) ≤ ((intDist u v).toNat : ℤ) := by exact_mod_cast hmin
        rwa [Int.toNat_of_nonneg (le_of_lt (hpos u v hu hv huv))] at hh
      rcases hchain a ha b hb hab u hu v hv huv with hh | hh
      · rwa [hbase] at hh
      · rw [hbase] at hh
        have hle : intDist u v ≤ (Nat.find hex : ℤ) := Int.le_of_dvd hm hh
        have heq : intDist u v = (Nat.find hex : ℤ) := le_antisymm hle hminZ
        rw [heq]
  have hh := edge_divides_all_implies_at_most_three hf htri h ha hb
    (Nat.find hex) hm hbase hdiv
  exact hn hh

#print axioms noncollinear_scale
#print axioms scaled_distance
#print axioms edge_divides_all_implies_at_most_three
#print axioms single_base_distances_at_most_three
#print axioms divisibility_chain_at_most_three
end Erdos213PrimeChain
