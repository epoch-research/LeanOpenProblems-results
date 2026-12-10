import Submission.StudyClosure
/-! # Actual trigger counts for degree-bounded quaternion motion charts -/
noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.StudyPackets
open PacketForcing
variable {Z G : Type*}

/-- Matches of a fixed map between a source and a target cloud. -/
def matchSet (a b : Z → ℍ) (f : ℍ → ℍ) (B : Finset Z) : Finset Z :=
  B.filter (fun i => b i = f (a i))

/-- `z`-fan of all motions whose samples in `B` trigger whole-generator vanishing. -/
def triggered (a b : Z → ℍ) (f : G → ℍ → ℍ) (B : Finset Z) (M : Finset G) (T : ℕ) (z:Z) :=
  M.filter (fun g => T < (matchSet a b (f g) B).card ∧ b z = f g (a z))

lemma match_source_inj (a b : Z → ℍ) (f : ℍ → ℍ) {B : Finset Z}
    (hi : Set.InjOn (fun z => (a z,b z)) B) :
    Function.Injective (fun z : matchSet a b f B => a z.val) := by
  intro i j h
  obtain ⟨hiB,hmi⟩ := Finset.mem_filter.mp i.prop
  obtain ⟨hjB,hmj⟩ := Finset.mem_filter.mp j.prop
  apply Subtype.ext (hi hiB hjB (Prod.ext h ?_))
  exact hmi.trans ((congrArg f h).trans hmj.symm)

def antiEu (r t x : ℍ) := t - r*x*r⁻¹
def antiSph (l r x : ℍ) := l*star x*r⁻¹

lemma eu_match_mul {r t a b : ℍ} (hr : r ≠ 0) (hm : b=antiEu r t a) : b*r=t*r-r*a := by
  rw [hm,antiEu,sub_mul,inv_mul_cancel_right₀ hr]

lemma sph_match_mul {l r a b : ℍ} (hr : r ≠ 0) (hm : b=antiSph l r a) : b*r=l*star a := by
  rw [hm,antiSph,inv_mul_cancel_right₀ hr]

/-- Through any red label there are at most `T` triggered Euclidean motions, exactly the
exception count needed by finite closure counting. -/
theorem eu_trigger_bound {a b : Z → ℍ} {r t : G → ℍ} {M : Finset G} {B : Finset Z} {z : Z} {T : ℕ}
    (hB : Set.InjOn (fun z => (a z,b z)) B)
    (ha : ∀ i ∈ B, (a i).re=0) (haz : (a z).re=0) (hr : ∀ g ∈ M, r g ≠ 0)
    (hM : Set.InjOn (fun g => antiEu (r g) (t g)) M)
    (W : ℍ×ℍ → ℝ) (hW : LineDegreeLE T W)
    (hblue : ∀ i ∈ B, ∀ q, W (euPacket (a i) (b i) q) = 0)
    (hred : ∃ q, W (euPacket (a z) (b z) q) ≠ 0) :
    (triggered a b (fun g => antiEu (r g) (t g)) B M T z).card ≤ T := by
  classical
  let f := fun g => antiEu (r g) (t g)
  let S := triggered a b f B M T z
  have hg (g : S) : g.val ∈ M ∧ b z=f g (a z) ∧ T < (matchSet a b (f g) B).card :=
    let h := Finset.mem_filter.mp g.prop; ⟨h.1,h.2.2,h.2.1⟩
  have hinj : Function.Injective (fun g : S => f g) := fun i j h =>
    Subtype.ext (hM (hg i).1 (hg j).1 h)
  have hcon (g : S) : b z*r g=t g*r g-r g*a z := eu_match_mul (hr g (hg g).1) (hg g).2.1
  rw [← Fintype.card_coe S]
  apply eu_red_card_le hW (a z) (b z) haz hred (fun g : S => r g) (fun g : S => t g)
    (fun g => hr g (hg g).1) (eu_dirs_of_matches _ _ (fun g : S => hr g (hg g).1) _ _ hcon hinj) hcon
  intro g
  let A := matchSet a b (f g) B
  have hall (i:A) : i.val∈B ∧ b i=f g (a i) := Finset.mem_filter.mp i.prop
  apply force_euGenerator hW (fun i:A => a i) (fun i:A => b i)
    (fun i => ha i (hall i).1) (match_source_inj a b (f g) hB)
  · exact fun i => eu_match_mul (hr g (hg g).1) (hall i).2
  · exact fun i => hblue i (hall i).1
  · simpa using (hg g).2.2

/-- The analogous bound on a round three-sphere, with antipodal source duplicates excluded. -/
theorem sph_trigger_bound {a b : Z → ℍ} {l r : G → ℍ} {M : Finset G} {B : Finset Z} {z : Z} {T : ℕ}
    (hB : Set.InjOn (fun z => (a z,b z)) B)
    (ha : ∀ i ∈ B, Quaternion.normSq (a i)=1) (haz : Quaternion.normSq (a z)=1)
    (hn : ∀ i ∈ B, ∀ j ∈ B, a i ≠ -a j) (hr : ∀ g ∈ M, r g ≠ 0)
    (hM : Set.InjOn (fun g => antiSph (l g) (r g)) M)
    (W : ℍ×ℍ → ℝ) (hW : LineDegreeLE T W)
    (hblue : ∀ i ∈ B, ∀ q, W (sphPacket (a i) (b i) q) = 0)
    (hred : ∃ q, W (sphPacket (a z) (b z) q) ≠ 0) :
    (triggered a b (fun g => antiSph (l g) (r g)) B M T z).card ≤ T := by
  classical
  let f := fun g => antiSph (l g) (r g)
  let S := triggered a b f B M T z
  have hg (g : S) : g.val ∈ M ∧ b z=f g (a z) ∧ T < (matchSet a b (f g) B).card :=
    let h := Finset.mem_filter.mp g.prop; ⟨h.1,h.2.2,h.2.1⟩
  have hinj : Function.Injective (fun g : S => f g) := fun i j h =>
    Subtype.ext (hM (hg i).1 (hg j).1 h)
  have hcon (g : S) : b z*r g=l g*star (a z) := sph_match_mul (hr g (hg g).1) (hg g).2.1
  rw [← Fintype.card_coe S]
  apply sph_red_card_le hW (a z) (b z) haz hred (fun g : S => l g) (fun g : S => r g)
    (fun g => hr g (hg g).1) (sph_dirs_of_matches _ _ (fun g : S => hr g (hg g).1) _ _ haz hcon hinj) hcon
  intro g
  let A := matchSet a b (f g) B
  have hall (i:A) : i.val∈B ∧ b i=f g (a i) := Finset.mem_filter.mp i.prop
  apply force_sphGenerator hW (fun i:A => a i) (fun i:A => b i)
    (fun i => ha i (hall i).1)
  · exact sph_dirs_of_noAntipodes (fun i:A => a i) (fun i => ha i (hall i).1)
      (match_source_inj a b (f g) hB) (fun i j => hn i (hall i).1 j (hall j).1)
  · exact fun i => sph_match_mul (hr g (hg g).1) (hall i).2
  · exact fun i => hblue i (hall i).1
  · simpa using (hg g).2.2

/-- This predicate is equivalent to `Erdos1083.ClosureCount.HasClosure` for the match relation
`fun z g => b z = f g (a z)`; inlining it keeps this geometric module independent of the counting
proof and its asymptotic constants. -/
def HasStudyClosure (a b : Z → ℍ) (f : G → ℍ → ℍ)
    (U : Finset Z) (M : Finset G) (k T : ℕ) : Prop :=
  ∀ Y ⊆ U, ∀ S ⊆ Y, ∃ C ⊆ Y, C.card ≤ k*S.card ∧ ∀ z ∈ Y, z ∉ C →
    (triggered a b f S M T z).card ≤ T

lemma TranslatedSplit.subset {a b : Z → ℍ} {U Y : Finset Z} {k D : ℕ}
    (h : TranslatedSplit a b U k D) (hY : Y ⊆ U) : TranslatedSplit a b Y k D :=
  fun C hC => h C (hC.trans hY)

/-- Euclidean three-dimensional high-motion closure.  No geometric forcing or polarization
hypothesis remains other than interpolation of one projected physical fiber. -/
theorem eu_hasStudyClosure {a b : Z → ℍ} {r t : G → ℍ} (U : Finset Z) (M : Finset G) {k D : ℕ}
    (hI : Set.InjOn (fun z => (a z,b z)) U) (ha : ∀ z ∈ U, (a z).re=0)
    (hr : ∀ g ∈ M, r g ≠ 0) (hM : Set.InjOn (fun g => antiEu (r g) (t g)) M)
    (h : TranslatedSplit a b U k D) :
    HasStudyClosure a b (fun g => antiEu (r g) (t g)) U M (k*14641) (2*D) := by
  intro Y hYU S hSY
  obtain ⟨C,hCY,hC,hw⟩ := small_euWall (B := S) (h.subset hYU)
  refine ⟨C,hCY,hC,?_⟩
  intro z hzY hn
  obtain ⟨W,hW,hblue,hred⟩ := hw z (Finset.mem_sdiff.mpr ⟨hzY,hn⟩)
  exact eu_trigger_bound (hI.mono (hSY.trans hYU)) (fun i hi => ha i (hYU (hSY hi)))
    (ha z (hYU hzY)) hr hM W hW hblue hred

/-- Spherical three-dimensional high-motion closure in one valid Witt chart. -/
theorem sph_hasStudyClosure {a b : Z → ℍ} {l r : G → ℍ} (U : Finset Z) (M : Finset G) {k D : ℕ}
    (hI : Set.InjOn (fun z => (a z,b z)) U)
    (ha : ∀ z ∈ U, Quaternion.normSq (a z)=1) (hb : ∀ z ∈ U, Quaternion.normSq (b z)=1)
    (hn : ∀ i ∈ U, ∀ j ∈ U, a i ≠ -a j) (hd : ∀ z ∈ U, (a z).re+(b z).re ≠ 0)
    (hr : ∀ g ∈ M, r g ≠ 0) (hM : Set.InjOn (fun g => antiSph (l g) (r g)) M)
    (h : TranslatedSplit (fun z => chartSrc (a z) (b z)) (fun z => chartTgt (a z) (b z)) U k D) :
    HasStudyClosure a b (fun g => antiSph (l g) (r g)) U M (k*14641) (2*D) := by
  intro Y hYU S hSY
  obtain ⟨C,hCY,hC,hw⟩ := small_sphWall hSY (fun z hz => ha z (hYU hz))
    (fun z hz => hb z (hYU hz)) (fun z hz => hd z (hYU hz)) (h.subset hYU)
  refine ⟨C,hCY,hC,?_⟩
  intro z hzY hnot
  obtain ⟨W,hW,hblue,hred⟩ := hw z (Finset.mem_sdiff.mpr ⟨hzY,hnot⟩)
  exact sph_trigger_bound (hI.mono (hSY.trans hYU)) (fun i hi => ha i (hYU (hSY hi)))
    (ha z (hYU hzY)) (fun i hi j hj => hn i (hYU (hSY hi)) j (hYU (hSY hj)))
    hr hM W hW hblue hred

end Erdos1083.StudyPackets
