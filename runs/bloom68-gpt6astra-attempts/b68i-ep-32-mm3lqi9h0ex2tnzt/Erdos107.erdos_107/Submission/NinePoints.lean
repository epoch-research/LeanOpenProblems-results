import Submission.NinePointsGeometry
import Submission.NinePointsFinite
/-! The orientation and geometric bridge for the nine-point boundary theorem. -/
open EuclideanGeometry
namespace Erdos107.NinePoints

/-- Interpret a triple variable as positive orientation of the corresponding points. -/
def orientationProp (p : Fin 9 → ℝ²) (n : Nat) : Prop :=
  0 < orient (p ⟨n / 81 % 9, Nat.mod_lt _ (by decide)⟩)
    (p ⟨n / 9 % 9, Nat.mod_lt _ (by decide)⟩) (p ⟨n % 9, Nat.mod_lt _ (by decide)⟩)

@[simp] lemma orientationProp_triple (p : Fin 9 → ℝ²) (a b c : Fin 9) :
    orientationProp p (triple a b c) ↔ 0 < orient (p a) (p b) (p c) := by
  have h₁ : (⟨triple a b c / 81 % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = a := by
    apply Fin.ext
    dsimp [triple]
    omega
  have h₂ : (⟨triple a b c / 9 % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = b := by
    apply Fin.ext
    dsimp [triple]
    omega
  have h₃ : (⟨triple a b c % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = c := by
    apply Fin.ext
    dsimp [triple]
    omega
  simp only [orientationProp, h₁, h₂, h₃]

/-- Each boundary pattern supplies five points in actual convex position. -/
lemma boundary_convex (p : Fin 9 → ℝ²) (hm : StrictMono (fun i => p i 0))
    (hp : Lower.Regular p) (a b c d e : Fin 9)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h : Boundary (orientationProp p) (a,b,c,d,e)) :
    ConvexIndep ({p a,p b,p c,p d,p e} : Set ℝ²) := by
  have hneg (i j k : Fin 9) (hij : i < j) (hjk : j < k)
      (hn : ¬ 0 < orient (p i) (p j) (p k)) : orient (p i) (p j) (p k) < 0 :=
    lt_of_le_of_ne (le_of_not_gt hn) (hp.gp i j k (hm hij) (hm hjk))
  dsimp [Boundary] at h
  simp only [orientationProp_triple] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact cup5_convex (hm hab) (hm hbc) (hm hcd) (hm hde) h.1 h.2.1 h.2.2
  · have hh := cup4_cap3_convex (hm (hab.trans hbc)) (hm hcd) (hm hde)
      (hm hab) (hm (hbc.trans (hcd.trans hde))) h.2.1 h.2.2
      (hneg a b e hab (hbc.trans (hcd.trans hde)) h.1)
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · have hh := cup4_cap3_convex (hm hab) (hm (hbc.trans hcd)) (hm hde)
      (hm (hab.trans hbc)) (hm (hcd.trans hde)) h.2.1 h.2.2
      (hneg a c e (hab.trans hbc) (hcd.trans hde) h.1)
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · have hh := cup4_cap3_convex (hm hab) (hm hbc) (hm (hcd.trans hde))
      (hm (hab.trans (hbc.trans hcd))) (hm hde) h.2.1 h.2.2
      (hneg a d e (hab.trans (hbc.trans hcd)) hde h.1)
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact cap5_convex (hm hab) (hm hbc) (hm hcd) (hm hde)
      (hneg a b c hab hbc h.1) (hneg b c d hbc hcd h.2.1) (hneg c d e hcd hde h.2.2)
  · have hh := cap4_cup3_convex (hm (hab.trans hbc)) (hm hcd) (hm hde)
      (hm hab) (hm (hbc.trans (hcd.trans hde)))
      (hneg a c d (hab.trans hbc) hcd h.2.1) (hneg c d e hcd hde h.2.2) h.1
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · have hh := cap4_cup3_convex (hm hab) (hm (hbc.trans hcd)) (hm hde)
      (hm (hab.trans hbc)) (hm (hcd.trans hde))
      (hneg a b d hab (hbc.trans hcd) h.2.1) (hneg b d e (hbc.trans hcd) hde h.2.2) h.1
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · have hh := cap4_cup3_convex (hm hab) (hm hbc) (hm (hcd.trans hde))
      (hm (hab.trans (hbc.trans hcd))) (hm hde)
      (hneg a b c hab hbc h.2.1) (hneg b c e hbc (hcd.trans hde) h.2.2) h.1
    convert hh using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The finite certificate, applied to a horizontally ordered regular family. -/
lemma sorted_five
    (p : Fin 9 → ℝ²) (hm : StrictMono (fun i => p i 0)) (hp : Lower.Regular p) :
    ∃ t : Finset (Fin 9), t.card = 5 ∧ ConvexIndep (p '' (t : Set (Fin 9))) := by
  classical
  obtain ⟨⟨a,b,c,d,e⟩,ho,hpatt⟩ := boundary_finite (orientationProp p)
  rcases ho with ⟨hab,hbc,hcd,hde⟩
  refine ⟨{a,b,c,d,e}, ?_, ?_⟩
  · simp [hab.ne, hbc.ne, hcd.ne, hde.ne, (hab.trans hbc).ne,
      (hab.trans (hbc.trans hcd)).ne, (hab.trans (hbc.trans (hcd.trans hde))).ne,
      (hbc.trans hcd).ne, (hbc.trans (hcd.trans hde)).ne, (hcd.trans hde).ne]
  · simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton] using boundary_convex p hm hp a b c d e hab hbc hcd hde hpatt

end Erdos107.NinePoints

namespace Erdos107

/-- Every nine planar points in general position contain five in convex position. -/
theorem nine_points_hasConvexNGon_five
    (s : Finset ℝ²) (hcard : s.card = 9) (hgen : NonTrilinear (s : Set ℝ²)) :
    HasConvexNGon 5 (s : Set ℝ²) := by
  classical
  let p : s → ℝ² := fun a => a.val
  have hp : Function.Injective p := Subtype.val_injective
  have hg : NonTrilinear (Set.range p) := by
    apply Set.Triplewise.mono (s := (s : Set ℝ²)) ?_ hgen
    rintro _ ⟨a,rfl⟩
    exact a.2
  obtain ⟨r,hr⟩ := Upper.exists_regular_shear hp hg
  let q : s → ℝ² := fun a => Upper.shear r (p a)
  letI : LinearOrder s := LinearOrder.lift' (fun a => q a 0) hr.inj
  let e : Fin 9 ≃o s := Fintype.orderIsoFinOfCardEq s (by simpa using hcard)
  let p₉ : Fin 9 → ℝ² := fun i => p (e i)
  let q₉ : Fin 9 → ℝ² := fun i => Upper.shear r (p₉ i)
  have hm : StrictMono (fun i => q₉ i 0) := e.strictMono
  have hr₉ : Lower.Regular q₉ := by
    constructor
    · exact hr.inj.comp e.injective
    · intro a b c hab hbc
      exact hr.gp (e a) (e b) (e c) hab hbc
  obtain ⟨t,ht,hi⟩ := NinePoints.sorted_five q₉ hm hr₉
  have hp₉ : Function.Injective p₉ := hp.comp e.injective
  refine ⟨t.image p₉, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp₉, ht]
  · rintro _ hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e a).2
  · rw [Finset.coe_image]
    apply Upper.convexIndep_of_image (Upper.shear r).toAffineMap (Upper.shear_injective r)
    simpa only [Set.image_image, LinearMap.coe_toAffineMap, Function.comp_def] using hi

end Erdos107
