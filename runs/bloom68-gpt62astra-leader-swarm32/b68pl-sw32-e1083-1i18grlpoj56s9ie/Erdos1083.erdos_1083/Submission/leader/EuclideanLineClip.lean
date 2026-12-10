import Submission.ParallelMass

/-! # Euclidean heavy-line clipping after the two-line dichotomy -/
namespace Erdos1083.EuclideanLineClip
open Finset Classical Erdos1083.PlanarST Erdos1083.ParallelMass
open scoped InnerProductSpace EuclideanGeometry
variable {E: Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine line by point and oriented direction, with no order constraint
on the scalar. -/
noncomputable def bag (P:Finset E) (a u:E) := P.filter (fun x => ∃t:ℝ, x=a+t•u)

theorem bag_eq_ray (P:Finset E) (a u:E) (hu:‖u‖=1) : bag P a u = ray P u hu (foot u hu a) := by
  ext x; simp only [bag,ray,mem_filter,foot_eq_iff]

/-- All pairs of sufficiently rich line directions are identical up to sign
or orthogonal. This is the input from the two-line expansion theorem. -/
def Dichotomy (P : Finset E) (m : ℕ) :=
  ∀ (a u b v:E), ‖u‖=1 → ‖v‖=1 → m ≤ (bag P a u).card → m ≤ (bag P b v).card →
    u=v ∨ u = -v ∨ ⟪u,v⟫_ℝ=0

private noncomputable def dir (x y:E) := ‖x-y‖⁻¹ • (x-y)
private theorem dir_unit {x y:E} (hne:x≠y) : ‖dir x y‖=1 := by
  rw [dir,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]

private noncomputable def axis (a u:E) : AffineSubspace ℝ E := AffineSubspace.mk' a (ℝ ∙ u)
private theorem mem_axis {a u x:E} : x∈axis a u ↔ ∃t:ℝ,x=a+t•u := by
  simp only [axis,AffineSubspace.mem_mk', vsub_eq_sub,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,h⟩; exact ⟨t,by rw [h]; abel⟩
  · rintro ⟨t,rfl⟩; exact ⟨t,by abel⟩

private theorem axis_dir {x y a u:E} (hx:x∈axis a u) (hy:y∈axis a u) (hne:x≠y) (hu:‖u‖=1) :
    axis x (dir x y) = axis a u := by
  have hxy : x-y ∈ ℝ ∙ u := by simpa only [axis,AffineSubspace.direction_mk',vsub_eq_sub] using (axis a u).vsub_mem_direction hx hy
  have uz : u≠0 := by intro e; simp [e] at hu
  have hz : x-y≠0 := sub_ne_zero.mpr hne
  have eqS : ℝ ∙ u = ℝ ∙ dir x y := by
    rw [dir,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hz)))]
    exact eq_span_singleton_of_mem_of_finrank_eq_one (finrank_span_singleton uz) hxy hz
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨x,AffineSubspace.self_mem_mk' ..,hx⟩
  simpa only [axis,AffineSubspace.direction_mk'] using eqS.symm

private theorem bag_eq_of_eq_axis {a u b v:E} (h : axis a u = axis b v) (P:Finset E) : bag P a u=bag P b v := by
  ext x; simp only [bag,mem_filter,← mem_axis,h]

/-- Conditional heavy-line pruning in all finite dimensions: the cost is at
most twice the ambient dimension times the single parallel-family cost. -/
theorem clip [FiniteDimensional ℝ E] (hp : Partition2D) {K : ℕ}
    (hpin : ∀ (u:E), ‖u‖=1 → PinBound (Base u) K) (P : Finset E) {m:ℕ} (hm : 2 ≤ m) (hclass : Dichotomy P m) :
    ∃ Q ⊆ P, m^2 * (P.card-Q.card) ≤ 6*Module.finrank ℝ E*((K+1)*1000002^3)*(distinctDistances P+1)^3 ∧
      ∀ (a u:E), ‖u‖=1 → (bag Q a u).card < m := by
  classical
  let C := (K+1)*1000002^3
  let U := (P.offDiag.image (fun xy => dir xy.1 xy.2)).filter (fun u => ∃a∈P,m ≤ (bag P a u).card)
  have hu {u} (hu:u ∈ U) : ‖u‖=1 := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact dir_unit (mem_offDiag.mp hab).2.2
  have hzero: (0:E) ∉ U := by intro h; simpa using hu h
  obtain ⟨L,hL,hL2,hanti⟩ := ProjectivePrune.exists_noAntipodes_subset U hzero
  have hli : LinearIndependent ℝ (fun l:L => (l:E)) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; exact ne_of_mem_of_not_mem (hL i.property) hzero
    · intro i j hij
      obtain ⟨a,_,ha⟩ := (mem_filter.mp (hL i.property)).2
      obtain ⟨b,_,hb⟩ := (mem_filter.mp (hL j.property)).2
      rcases hclass a _ b _ (hu (hL i.property)) (hu (hL j.property)) ha hb with e|e|e
      · exact (hij (Subtype.ext e)).elim
      · exact (hanti j j.property (e ▸ i.property)).elim
      · exact e
  have hdim : L.card ≤ Module.finrank ℝ E := by simpa using hli.fintype_card_le_finrank
  let H := U.attach.biUnion (fun u => heavyPts P u.1 (hu u.property) m)
  have hHP: H⊆P := by
    intro x hx; obtain ⟨_,_,hh⟩ := mem_biUnion.mp hx; exact (mem_filter.mp hh).1
  have hc := calc m^2*H.card ≤ m^2 * ∑ u∈U.attach,(heavyPts P u.val (hu u.property) m).card := Nat.mul_le_mul_left _ card_biUnion_le
                  _ = ∑ u∈U.attach,m^2*(heavyPts P u.val (hu u.property) m).card := mul_sum ..
                  _ ≤ ∑ _u∈U.attach,3*C*(distinctDistances P+1)^3 := sum_le_sum fun u _ => parallel_mass hp _ _ (hu u.property) (hpin _ (hu u.property)) hm
                  _ = U.card*(3*C*(distinctDistances P+1)^3) := by simp
  have hlarge {a u} (hunit:‖u‖=1) (hmass:m ≤ (bag P a u).card) : bag P a u ⊆ H := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (lt_of_lt_of_le (by omega : 1 < m) hmass)
    have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
    have hax := axis_dir (mem_axis.mpr hx'.2) (mem_axis.mpr hy'.2) hxy hunit
    have eb := bag_eq_of_eq_axis hax P
    have hd : dir x y ∈ U := mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx'.1,hy'.1,hxy⟩,rfl⟩,
      ⟨x,hx'.1,eb.symm ▸ hmass⟩⟩
    intro z hz
    have hz' := mem_filter.mp (eb.symm ▸ hz : z∈bag P x (dir x y))
    have ez := (foot_eq_iff _ (hu hd)).mpr hz'.2
    exact mem_biUnion.mpr ⟨⟨dir x y,hd⟩,mem_attach ..,mem_filter.mpr ⟨hz'.1,by
      rw [ez,← bag_eq_ray,eb]; exact hmass⟩⟩
  refine ⟨P\H,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hHP
    rw [show P.card-(P\H).card=H.card by omega]
    calc _ ≤ _ := hc
         _ ≤ (2*Module.finrank ℝ E)*(3*C*(distinctDistances P+1)^3) := by gcongr; omega
         _ = _ := by dsimp only [C]; ring
  · intro a u hu'
    by_contra! h
    have sub : bag (P\H) a u ⊆ bag P a u := filter_subset_filter _ sdiff_subset
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (bag (P\H) a u).card)
    exact (mem_sdiff.mp (mem_filter.mp hz).1).2 (hlarge hu' (h.trans (card_le_card sub)) (sub hz))

/-- Specialization with the pinned theorem requested only on real planes. -/
theorem clip_three (hp : Partition2D) {K : ℕ}
    (hpin : ∀ (u : ℝ^3), Module.finrank ℝ (Base u)=2 → PinBound (Base u) K)
    (P:Finset (ℝ^3)) {m:ℕ} (hm : 2 ≤ m) (hclass : Dichotomy P m) :
    ∃ Q ⊆ P, m^2 * (P.card-Q.card) ≤ 18*((K+1)*1000002^3)*(distinctDistances P+1)^3 ∧
      ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card < m := by
  have hd : Module.finrank ℝ (ℝ^3)=3 := by simp
  let _ : Fact (Module.finrank ℝ (ℝ^3)=2+1) := ⟨hd⟩
  simpa only [hd] using clip hp (fun u hu => hpin u (Submodule.finrank_orthogonal_span_singleton (n:=2)
    (by intro e; simp [e] at hu : u≠0))) P hm hclass

end Erdos1083.EuclideanLineClip
