import Submission.HNCat.C4ApplyRim
import Submission.HNCat.Clearance
import Submission.HNCat.Antipodal

/-! # Geometric rules for the classified C4 wheel

All rules below follow from the local list data. In particular, the binary
coloring of the sum set is a restriction of the *same* plane coloring, and
the uniform real-angle gap uses compactness modulo the period.
-/

set_option autoImplicit false

namespace HNCat.C4Trace
open Set Filter Topology Wheel Wheel.Letter Wheel.C4
noncomputable section

variable {M : OpenModel} {o : ℂ} {e : Fin 5 ≃ Digit} {R : Rim Letter}

private abbrev rad (x : ℝ) : ℝ := x * (Real.pi/3)
private abbrev listAt (M : OpenModel) (o : ℂ) (x : ℝ) := allowed M (circleMap o 1 (rad x))

private theorem one_step (x : ℝ) : rad (x+1) = rad x + Real.pi/3 := by unfold rad; ring
private theorem half_step (x : ℝ) : rad (x+3) = rad x + Real.pi := by unfold rad; ring
private theorem unit_ray (x : ℝ) : circleMap 0 1 (rad x) = ray x := by simp [circleMap, ray, rad]

private def token (e : Fin 5 ≃ Digit) : Letter → Digit
  | A => e 0 | B => e 1 | X => e 4

private theorem token_mem (T : C4Trace M o e R) {x : ℝ} (hx : x ∈ R.G) :
    token e (R.tag x) ∈ listAt M o x := by
  cases ht : R.tag x with
  | A => change e 0 ∈ allowed M _; rw [(T.diagA hx).mp ht]; simp
  | B => change e 1 ∈ allowed M _; rw [(T.diagB hx).mp ht]; simp
  | X => exact (T.spare hx).mp ht

/-- Equal adjacent tags would give a digit common to both actual lists. -/
theorem adjacent (T : C4Trace M o e R) (x : ℝ) (hx : x ∈ R.G) : R.tag x ≠ R.tag (x+1) := by
  have hd : Disjoint (listAt M o x) (listAt M o (x+1)) := by
    change Disjoint (allowed M _) (allowed M (circleMap o 1 (rad (x+1))))
    rw [one_step]; exact regular_sixty_disjoint (T.regular hx)
  intro h
  exact Set.disjoint_left.mp hd (T.token_mem hx) (h ▸ T.token_mem ((R.step_mem _).2 hx))

private theorem comp_AS (e : Fin 5 ≃ Digit) : (({e 0,e 2} : Set Digit) ∪ {e 4})ᶜ ⊆ {e 1,e 3} := by
  intro d; obtain ⟨k,rfl⟩ := e.surjective d; fin_cases k <;> simp

private theorem comp_BS (e : Fin 5 ≃ Digit) : (({e 1,e 3} : Set Digit) ∪ {e 4})ᶜ ⊆ {e 0,e 2} := by
  intro d; obtain ⟨k,rfl⟩ := e.surjective d; fin_cases k <;> simp

private theorem comp_AB (e : Fin 5 ≃ Digit) : (({e 0,e 2} : Set Digit) ∪ {e 1,e 3})ᶜ ⊆ {e 4} := by
  intro d; obtain ⟨k,rfl⟩ := e.surjective d; fin_cases k <;> simp

private theorem binary_sums (T : C4Trace M o e R) {a : Letter} {D : Set Digit} {i j : Digit}
    (hD : ∀ {x}, x ∈ R.region a → listAt M o x = D) (hc : (D ∪ {e 4})ᶜ ⊆ {i,j}) :
    TwoColorable (sums R a) := by
  have hcol (z : ℂ) (hz : z ∈ sums R a) : M.col (o+z) ∈ ({i,j} : Set Digit) := by
    obtain ⟨p,hp,q,hq,hne,hneg,rfl⟩ := hz
    have hdis := (two_parent_exclusion (T.regular hp.1) (T.regular hq.1)
      (by simpa only [unit_ray] using hne) (by simpa only [unit_ray] using hneg)).self_of_nhds
    change Disjoint (allowed M (o + circleMap 0 1 (rad p) + circleMap 0 1 (rad q)))
      (listAt M o p ∪ listAt M o q) at hdis
    rw [unit_ray, unit_ray, add_assoc, hD hp] at hdis
    apply hc
    intro h
    apply Set.disjoint_left.mp hdis (col_mem_allowed M _)
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ((Set.mem_singleton_iff.mp h).symm ▸ (T.spare hq.1).mp hq.2)
  refine ⟨fun z => decide (M.col (o+z) = i), fun u hu v hv hd he => ?_⟩
  have hn := M.proper ((dist_add_left o u v).trans hd)
  have h1 := hcol u hu
  have h2 := hcol v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  simp only [decide_eq_decide] at he
  grind

/-- Each diagonal/spare sum set uses only the two other cycle digits. -/
theorem two (T : C4Trace M o e R) (a : Letter) (ha : a ≠ X) : TwoColorable (sums R a) := by
  cases a with
  | A => exact binary_sums T (fun hx => (T.diagA hx.1).mp hx.2) (comp_AS e)
  | B => exact binary_sums T (fun hx => (T.diagB hx.1).mp hx.2) (comp_BS e)
  | X => exact (ha rfl).elim

private theorem region_period (R : Rim Letter) (a : Letter) :
    Function.Periodic (fun x => x ∈ R.region a) 6 := by
  have hp : Function.Periodic (fun x => x ∈ R.G) 1 := fun x => propext (R.step_mem x)
  intro x
  have he : (x+6 ∈ R.G) = (x ∈ R.G) := by simpa using hp.nsmul 6 x
  change (x+6 ∈ R.G ∧ R.tag (x+6) = a) = _
  rw [he, R.periodic]; rfl

/-- Clip the first coordinate to a compact period; translate both points by
the same multiple of six so that their real distance is unchanged. -/
private theorem clearance_of_periodic (s : Set ℝ) (hp : Function.Periodic (fun x => x ∈ s) 6)
    (h : ∀ x ∈ closure s, x+1 ∉ closure s) : Clearance s := by
  let K := (fun x : ℝ => x+1) '' (Icc 0 6 ∩ closure s)
  have hK : IsCompact K := (isCompact_Icc.inter_right isClosed_closure).image
    (continuous_id.add_const (1 : ℝ))
  have hdis : Disjoint K (closure s) := Set.disjoint_left.mpr (by
    rintro _ ⟨x,hx,rfl⟩ hy; exact h x hx.2 hy)
  obtain ⟨r,hr,hd⟩ := Metric.exists_pos_forall_lt_edist hK isClosed_closure hdis
  refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0:ℝ) < 6) x 0
  have hs (t : ℝ) (ht : t ∈ s) : t + k • (6:ℝ) ∈ s := (hp.zsmul k t).symm ▸ ht
  have hxK : x + k • 6 + 1 ∈ K := ⟨_, ⟨⟨hk.1, by simpa using hk.2.le⟩, subset_closure (hs x hx)⟩, rfl⟩
  have hh := hd _ hxK _ (subset_closure (hs y hy))
  rw [add_right_comm x, edist_dist, dist_add_right] at hh
  simpa using (ENNReal.toReal_le_toReal (by simp) (by simp)).mpr hh.le

private theorem mapsTo_pairTrace (T : C4Trace M o e R) {a : Letter} {D : Set Digit}
    (hD : ∀ {x}, x ∈ R.region a → listAt M o x = D) : MapsTo rad (R.region a) (PairTrace M o D) :=
  fun _ hx => (T.regular hx.1).mono (fun _ hr => hr.trans (hD hx))

private theorem diagonal_clearance {a : Letter} {D E : Set Digit} {d : Digit}
    (hm : MapsTo rad (R.region a) (PairTrace M o D)) (hc : (D ∪ E)ᶜ ⊆ {d})
    (hE : (PairTrace M o E).Nonempty) : Clearance (R.region a) := by
  apply clearance_of_periodic _ (region_period R a)
  intro x hx hx1
  have hm' := hm.closure (continuous_id.mul continuous_const)
  exact closure_pairTrace_sixty hc hE _ (hm' hx) (by simpa only [one_step] using hm' hx1)

/-- Clearance is used only once the *other* diagonal has a nonempty arc. -/
theorem rectangle (T : C4Trace M o e R) (hA : (R.region A).Nonempty) (hB : (R.region B).Nonempty) :
    Clearance (R.region A) ∧ Clearance (R.region B) := by
  have a := T.mapsTo_pairTrace (a := A) (fun hx => (T.diagA hx.1).mp hx.2)
  have b := T.mapsTo_pairTrace (a := B) (fun hx => (T.diagB hx.1).mp hx.2)
  exact ⟨diagonal_clearance a (comp_AB e) (b.nonempty hB),
    diagonal_clearance b (by rw [union_comm]; exact comp_AB e) (a.nonempty hA)⟩

/-- Different antipodal diagonals leave only the spare, whence that digit is
absent from every rim list and no regular tag can be `X`. -/
theorem elimX (T : C4Trace M o e R) (x : ℝ) (hx : x ∈ R.G) (h0 : R.tag x ≠ X)
    (h3 : R.tag (x+3) ≠ X) (hne : R.tag x ≠ R.tag (x+3)) (y : ℝ) (hy : y ∈ R.G) : R.tag y ≠ X := by
  have hx3 : x+3 ∈ R.G := R.add_nat_mem hx 3
  have hc : (listAt M o x ∪ listAt M o (x+3))ᶜ ⊆ {e 4} := by
    unfold listAt
    have casesAB : ∀ a b : Letter, a ≠ X → b ≠ X → a ≠ b →
        (a = A ∧ b = B) ∨ (a = B ∧ b = A) := by decide
    rcases casesAB _ _ h0 h3 hne with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [(T.diagA hx).mp hp, (T.diagB hx3).mp hq]; exact comp_AB e
    · rw [(T.diagB hx).mp hp, (T.diagA hx3).mp hq, union_comm]; exact comp_AB e
  have hq : ∀ᶠ t in 𝓝 (rad x+Real.pi), allowed M (circleMap o 1 t) = listAt M o (x+3) := by
    rw [← half_step]; exact T.regular hx3
  exact fun ht => antipodal_pair_exclude hc (T.regular hx) hq (rad y) ((T.spare hy).mp ht)

end
end HNCat.C4Trace
