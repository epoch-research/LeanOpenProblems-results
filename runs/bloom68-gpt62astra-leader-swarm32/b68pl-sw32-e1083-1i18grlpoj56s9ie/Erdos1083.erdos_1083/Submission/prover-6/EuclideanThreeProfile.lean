import Submission.PhysicalRows
import Submission.Sphere3CountInput
import Submission.LowRankTest
import Submission.HopfClassInterface
import Submission.Spherical3LineEventual
import Submission.StudyPointBound
import Submission.ShiftedDimension

/-! # Euclidean Three Profile and its supporting estimates -/

section File_EuclideanThreeRowInputs
/-  # Finite good-pin input and retained physical rows in Euclidean three-space -/
noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Finset MvPolynomial
open scoped EuclideanGeometry
attribute [local instance low] Classical.propDecidable
abbrev Point := ℝ^3
abbrev cutoff : ℕ := 100000000
abbrev direction (p x : Point) : Point := PhysicalRows.unitVec (x-p)
abbrev chart (p x : Point) : Fin 2 → ℝ := fun j ↦ (x-p) j.succ / (x-p) 0
def excluded (Q : Finset Point) (p : Point) : Finset Point := Q.filter fun x ↦ (x-p) 0 = 0
def patch (Q : Finset Point) (p : Point) : Finset (Fin 2 → ℝ) :=
  (Q.filter fun x ↦ (x-p) 0 ≠ 0).image (chart p)
def CurveBudget (Y : Finset (Fin 2 → ℝ)) (B : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → (Y.filter fun y ↦ eval y f = 0).card ≤ B*f.totalDegree
structure GoodPins (Q G : Finset Point) (B : ℕ) : Prop where
  subset : G ⊆ Q
  dense : Q.card ≤ 2*G.card
  pivot : ∀ p ∈ G, (excluded Q p).card*8 ≤ Q.card
  cap : ∀ p ∈ G, CurveBudget (patch Q p) B
theorem GoodPins.of_counting {Q G : Finset Point} {B : ℕ} (hG : G ⊆ Q) (hd : Q.card ≤ 2*G.card)
    (hp : ∀ p ∈ Q, 100*(excluded Q p).card ≤ Q.card) (hc : ∀ p ∈ G, CurveBudget (patch Q p) B) :
    GoodPins Q G B := by
  refine ⟨hG,hd,fun p h ↦ ?_,hc⟩
  have := hp p (hG h)
  omega
def PatchSelectors : Prop :=
  ∀ (Y : Finset (Fin 2 → ℝ)) (B : ℕ), CurveBudget Y B → ∀ (p : Point) (R : Finset Point),
    (∀ x ∈ R, (x-p) 0 ≠ 0) → (∀ x ∈ R, chart p x ∈ Y) →
      AngularFieldRank.Marginal (fun x : R ↦ (direction p x).ofLp) (16*(B+1)+1)
def segments (Q G : Finset Point) : Finset (Point × Point) :=
  PhysicalRows.kept Q G (RichLinePrune.discarded Q cutoff) (excluded Q)
structure Rows (Q : Finset Point) (S : Finset (Point × Point)) (D : ℕ) : Prop where
  subset : S ⊆ Q.offDiag
  dense : Q.card^2 ≤ 4*S.card
  fibers : ∀ p u, PhysicalRows.fiber Q S p (direction p) u ≤ cutoff
  tests : ∀ p, AngularFieldRank.Marginal (fun x : PhysicalRows.row Q S p ↦ (direction p x).ofLp) D
private theorem mem_row {X : Type*} {Q : Finset X} {S : Finset (X × X)} {p x : X} :
    x ∈ PhysicalRows.row Q S p ↔ x ∈ Q ∧ (p,x) ∈ S := by simp [PhysicalRows.row]
variable {Q : Finset Point} {S : Finset (Point × Point)} {D : ℕ}
theorem Rows.original_mass (h : Rows Q S D) {n : ℕ} (hs : n ≤ 2*Q.card) : n^2 ≤ 16*S.card :=
  calc n^2 ≤ (2*Q.card)^2 := Nat.pow_le_pow_left hs _
       _ = 4*Q.card^2 := by ring
       _ ≤ 4*(4*S.card) := Nat.mul_le_mul_left _ h.dense
       _ = 16*S.card := by ring
theorem Rows.family {ι : Type*} (h : Rows Q S D) (p : Point) (x : ι → Point)
    (hx : ∀ i, (p,x i) ∈ S) : AngularFieldRank.Marginal (fun i ↦ (direction p (x i)).ofLp) D := by
  let j (i : ι) : PhysicalRows.row Q S p :=
    ⟨x i,mem_row.mpr ⟨(mem_offDiag.mp (h.subset (hx i))).2.1,hx i⟩⟩
  intro i
  obtain ⟨f,hf,h1,h0⟩ := h.tests p (j i)
  exact ⟨f,hf,h1,fun a ↦ h0 (j a)⟩
theorem Rows.pair_marginals {ι : Type*} (h : Rows Q S D) (p : Point × Point)
    (z : ι → Point × Point) (hz : ∀ i, (p.1,(z i).1) ∈ S ∧ (p.2,(z i).2) ∈ S) :
    AngularFieldRank.Marginal (fun i ↦ (direction p.1 (z i).1).ofLp) D ∧
    AngularFieldRank.Marginal (fun i ↦ (direction p.2 (z i).2).ofLp) D :=
  ⟨h.family _ _ (fun i ↦ (hz i).1),h.family _ _ (fun i ↦ (hz i).2)⟩
theorem Rows.fiber_on (h : Rows Q S D) (p : Point) (U : Finset Point)
    (hU : ∀ x ∈ U, (p,x) ∈ S) (u : Point) : (U.filter fun x ↦ direction p x = u).card ≤ cutoff := by
  refine (card_le_card ?_).trans (h.fibers p u)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  simp only [mem_filter, mem_row]
  exact ⟨⟨(mem_offDiag.mp (h.subset (hU x hx))).2.1,hU x hx⟩,he⟩
end Erdos1083.EuclideanThreeRows
end
end File_EuclideanThreeRowInputs

section File_ParallelMass
/-  # Point mass on rich parallel lines in a three-dimensional few-distance set -/
namespace Erdos1083.ParallelMass
open Finset Erdos1083.PlanarST
open scoped InnerProductSpace Pointwise
theorem signature_bound (hp : Partition2D) (A D : Finset ℝ) (W : Finset (ℝ×ℝ))
    (hA : 2 ≤ A.card) (hD : A.card ≤ D.card)
    (hW : ∀ w∈W, 0 ≤ w.2)
    (h : ∀ a∈A, ∀ w∈W, (a-w.1)^2 + w.2^2 ∈ D) :
    A.card * W.card ≤ 1000002 * D.card^2 := by
  classical
  let xy (e : ℝ×ℝ) : Point := ![e.1, e.2-e.1^2]
  let Q := (A ×ˢ D).image xy
  let l (w : ℝ×ℝ) : Line := (-2*w.1, w.1^2+w.2^2)
  let L := W.image l
  have hqc : Q.card ≤ A.card*D.card := by simpa only [card_product] using card_image_le (s:=A ×ˢ D) (f:=xy)
  have hinj : Set.InjOn l W := by
    intro w hw v hv he
    have h1 : -(2:ℝ)*w.1 = -2*v.1 := congrArg Prod.fst he
    have h2 : w.1^2+w.2^2 = v.1^2+v.2^2 := congrArg Prod.snd he
    have e : w.1=v.1 := by linarith
    apply Prod.ext e; rw [e] at h2
    exact (sq_eq_sq₀ (hW w hw) (hW v hv)).mp (add_left_cancel h2)
  have hr := richLines_of_partition hp Q L hA (by
    intro j hj; obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    let enc (a : ℝ) := xy (a,(a-w.1)^2+w.2^2)
    apply card_le_card_of_injOn enc
    · intro a ha; refine mem_incident.mpr ⟨mem_image.mpr ⟨(a,_),mem_product.mpr ⟨ha,h _ ha _ hw⟩,rfl⟩,?_⟩
      change (a-w.1)^2 + w.2^2 - a^2 = (-2*w.1)*a + (w.1^2+w.2^2); ring
    · intro a ha b hb e; exact congrFun e 0)
  change ((W.image l).card : ℝ) ≤ _ at hr; rw [card_image_of_injOn hinj] at hr
  have hQ : (Q.card:ℝ) ≤ (A.card:ℝ)*D.card := by exact_mod_cast hqc
  have hAn : 0 < (A.card:ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hD' : (A.card:ℝ) ≤ D.card := by exact_mod_cast hD
  have HH : (W.card:ℝ) ≤ 1000000*((A.card:ℝ)*D.card)^2/(A.card:ℝ)^3+
      2*((A.card:ℝ)*D.card)/A.card := hr.trans (by gcongr)
  have hh : (W.card:ℝ)*A.card ≤ 1000000*(D.card:ℝ)^2 + 2*(A.card:ℝ)*D.card := by
    calc _ ≤ (1000000*((A.card:ℝ)*D.card)^2/(A.card:ℝ)^3+2*((A.card:ℝ)*D.card)/A.card)*A.card := by gcongr
         _ = _ := by field_simp
  have hz := calc (A.card:ℝ) * W.card = (W.card:ℝ)*A.card := mul_comm ..
                  _ ≤ _ := hh
                  _ ≤ 1000002 * (D.card:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD') (Nat.cast_nonneg (α:=ℝ) D.card)]
  exact_mod_cast hz
noncomputable def sqPalette {X : Type*} [MetricSpace X] (P : Finset X) : Finset ℝ :=
  insert 0 ((distanceSet P).image fun r => r^2)
theorem mem_sqPalette {X : Type*} [MetricSpace X] {P : Finset X} {x y : X} (hx : x∈P) (hy : y∈P) :
    (dist x y)^2 ∈ sqPalette P := by
  by_cases he:x=y
  · simp [sqPalette,he]
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,rfl⟩ : dist x y∈distanceSet P))
theorem card_sqPalette {X : Type*} [MetricSpace X] (P : Finset X) : (sqPalette P).card ≤ distinctDistances P+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev Base (u : E) := (ℝ ∙ u)ᗮ
noncomputable def height (u x : E) := ⟪x,u⟫_ℝ
noncomputable def foot (u : E) (hu : ‖u‖=1) (x : E) : Base u :=
  ⟨x-height u x • u, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
    simp [height,inner_sub_left,real_inner_smul_left,hu])⟩
theorem foot_dist (u : E) (hu : ‖u‖=1) (x y:E) :
    dist x y ^ 2 = (height u x-height u y)^2 + (dist (foot u hu x) (foot u hu y))^2 := by
  let v := ((foot u hu x - foot u hu y : Base u) : E)
  have hv : ⟪v,u⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (foot u hu x - foot u hu y).property
  have e : x-y = v + (height u x -height u y) • u := by dsimp [v,foot]; module
  rw [dist_eq_norm x y,e,norm_add_sq_real,real_inner_smul_right,hv,norm_smul,hu,Real.norm_eq_abs,mul_one,sq_abs,dist_eq_norm]
  change _ = _ + ‖v‖^2; ring
theorem foot_eq_iff (u:E) (hu : ‖u‖=1) {x y:E} : foot u hu x = foot u hu y ↔ ∃ t:ℝ,x=y+t•u := by
  constructor
  · intro he; have hh := congrArg Subtype.val he
    change x-height u x • u = y-height u y • u at hh
    refine ⟨height u x - height u y,(sub_eq_iff_eq_add.mp hh).trans ?_⟩; module
  · rintro ⟨t,rfl⟩; apply Subtype.ext; simp only [foot,height,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]; module
open scoped Classical in
noncomputable def ray (P : Finset E) (u:E) (hu:‖u‖=1) (b:Base u) := P.filter (foot u hu · = b)
theorem injOn_height (P:Finset E) (u:E) (hu:‖u‖=1) (b:Base u) : Set.InjOn (height u) (ray P u hu b) := by
  classical
  intro x hx y hy he
  have e := congrArg Subtype.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change x-height u x • u=y-height u y • u at e
  rw [he] at e; exact sub_left_inj.mp e
theorem base_pin_bound (hp : Partition2D) (P:Finset E) (u:E) (hu:‖u‖=1)
    (Y:Finset (Base u)) {t:ℕ} (ht:2≤t) (hY:∀ b∈Y,t≤(ray P u hu b).card)
    {y: Base u} (hy:y∈Y) : t^2*(Y.image (dist y)).card ≤ 1000002*(distinctDistances P+1)^2 := by
  classical
  let D := sqPalette P
  let A := (ray P u hu y).image (height u)
  have hA : A.card=(ray P u hu y).card := card_image_of_injOn (injOn_height ..)
  have htA : t≤A.card := hA ▸ hY _ hy
  let sig (x:E) : ℝ×ℝ := (height u x,dist y (foot u hu x))
  let W := P.image sig
  have hea {a} (ha:a∈A) {w} (hw:w∈W) : (a-w.1)^2+w.2^2 ∈ D := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    change (height u b-height u x)^2 + (dist y (foot u hu x))^2 ∈ D
    rw [← (mem_filter.mp hb).2, ← foot_dist]; exact mem_sqPalette (mem_filter.mp hb).1 hx
  have hzero (a) (ha:a∈A) : (a,(0:ℝ))∈W := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,by simp [sig,(mem_filter.mp hx).2]⟩
  let a₀ := A.min' (card_pos.mp (by omega : 0 < A.card))
  have h0 := A.min'_mem (card_pos.mp (by omega : 0 < A.card))
  have hAD : A.card≤D.card := by
    apply card_le_card_of_injOn (fun a:ℝ => (a-a₀)^2)
    · intro a ha; simpa using hea ha (hzero _ h0)
    · intro a ha b hb he
      apply sub_left_inj.mp
      exact (sq_eq_sq₀ (sub_nonneg.mpr (A.min'_le _ ha)) (sub_nonneg.mpr (A.min'_le _ hb))).mp he
  have hsig := signature_bound hp A D W (ht.trans htA) hAD (by
    rintro w hw; obtain ⟨x,_,rfl⟩ := mem_image.mp hw; exact dist_nonneg) (fun _ ha _ hw => hea ha hw)
  let R := Y.image (dist y)
  have hmany : R.card*t ≤ W.card := by
    calc R.card*t = ∑ _r∈R,t := by simp
         _ ≤ ∑ r∈R,(W.filter (·.2=r)).card := by
           apply sum_le_sum; intro r hr; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
           refine (hY _ hb).trans (card_le_card_of_injOn sig ?_ ?_)
           · intro x hx; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,congrArg (dist y) (mem_filter.mp hx).2⟩
           · intro x hx z hz e; exact injOn_height _ _ _ b hx hz (congrArg Prod.fst e)
         _ = (W.filter fun w => w.2∈R).card := sum_card_fiberwise_eq_card_filter ..
         _ ≤ _ := card_le_card (filter_subset ..)
  calc _ = t*(R.card*t) := by ring
       _ ≤ A.card*W.card := Nat.mul_le_mul htA hmany
       _ ≤ _ := hsig
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_sqPalette P) _)
def PinBound (F : Type*) [MetricSpace F] (K : ℕ) :=
  ∀ Y : Finset F, Y.Nonempty → ∃ y∈Y, Y.card^2 ≤ K * (Y.image (dist y)).card^3
theorem parallel_count (hp : Partition2D) (P:Finset E) (u:E) (hu:‖u‖=1)
    {K:ℕ} (hpin : PinBound (Base u) K)
    (Y:Finset (Base u)) {t:ℕ} (ht:2≤t) (hY:∀ b∈Y,t≤(ray P u hu b).card) :
    Y.card * t^3 ≤ (K+1) * 1000002^3 * (distinctDistances P+1)^3 := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hy
  · simp
  obtain ⟨y,hy,hc⟩ := hpin Y hy
  have h := base_pin_bound hp P u hu Y ht hY hy
  let s := distinctDistances P+1
  let q := (Y.image (dist y)).card
  change t^2*q ≤ 1000002*s^2 at h; change Y.card^2 ≤ K*q^3 at hc
  have H := calc (Y.card*t^3)^2 = Y.card^2 * t^6 := by ring
                 _ ≤ (K*q^3)*t^6 := Nat.mul_le_mul_right _ hc
                 _ = K*(t^2*q)^3 := by ring
                 _ ≤ K*(1000002*s^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
                 _ ≤ ((K+1)*1000002^3*s^3)^2 := by ring_nf; omega
  exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp H
noncomputable def heavyPts (P : Finset E) (u:E) (hu:‖u‖=1) (m:ℕ) : Finset E :=
  P.filter (fun x => m ≤ (ray P u hu (foot u hu x)).card)
theorem parallel_mass (hp : Partition2D) (P:Finset E) (u:E) (hu:‖u‖=1)
    {K:ℕ} (hpin : PinBound (Base u) K) {m:ℕ} (hm : 2 ≤ m) :
    m^2 * (heavyPts P u hu m).card ≤ 3*((K+1)*1000002^3)*(distinctDistances P+1)^3 := by
  classical
  let B := P.image (foot u hu)
  let w (b : Base u) := (ray P u hu b).card
  let I := B.filter fun b => m ≤ w b
  let A := (K+1)*1000002^3*(distinctDistances P+1)^3
  have hA (k:ℕ) (hk : m ≤ k) : (I.filter (fun b => k≤w b)).card * k^3 ≤ A :=
    parallel_count hp P u hu hpin _ (hm.trans hk) (fun _ h => (mem_filter.mp h).2)
  have hi : (∑ b∈I,w b) = (heavyPts P u hu m).card := by
    have he: heavyPts P u hu m = P.filter (fun x => foot u hu x ∈ I) := by
      ext x; simp only [heavyPts,mem_filter,I]; constructor
      · intro h; exact ⟨h.1,mem_image_of_mem _ h.1,h.2⟩
      · intro h; exact ⟨h.1,h.2.2⟩
    rw [he,← sum_card_fiberwise_eq_card_filter]; rfl
  have mpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_cases hc : m ≤ P.card
  · have HB := RichLinePrune.tail_sq I w (t:=m) (M:=P.card) (A:=(A:ℝ)) (B:=0)
      (by omega) hc (Nat.cast_nonneg _) le_rfl
      (fun b hb => ⟨(mem_filter.mp hb).2,card_filter_le ..⟩) (by
        intro k hk; have hkpos : 0 < (k:ℝ) := mpos.trans_le (by exact_mod_cast hk)
        simp only [zero_div,add_zero]; apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^3)).mpr
        exact_mod_cast hA k hk)
    simp only [mul_zero,zero_mul,add_zero] at HB
    have H : (m:ℝ) * ∑ b∈I,(w b:ℝ) ≤ ∑ b∈I,(w b:ℝ)^2 := by
      rw [mul_sum]; apply sum_le_sum; intro b hb; rw [sq]
      gcongr; exact_mod_cast (mem_filter.mp hb).2
    have hh := (le_div_iff₀ mpos).mp (H.trans HB)
    have hh' : ((m^2 * (∑ b∈I, w b):ℕ):ℝ) ≤ (3*A:ℕ) := by
      push_cast; nlinarith only [hh]
    rw [hi] at hh'; simpa only [A,Nat.mul_assoc] using (Nat.cast_le.mp hh' : m^2*(heavyPts P u hu m).card ≤ 3*A)
  · have : I=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro b hb; exact hc ((mem_filter.mp hb).2.trans (card_filter_le ..)))
    simp only [this,sum_empty] at hi; simp [← hi]
end Erdos1083.ParallelMass
end File_ParallelMass

section File_EuclideanLineClip
/-  # Euclidean heavy-line clipping after the two-line dichotomy -/
namespace Erdos1083.EuclideanLineClip
open Finset Erdos1083.PlanarST Erdos1083.ParallelMass
open scoped InnerProductSpace EuclideanGeometry
variable {E: Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Classical in
noncomputable def bag (P:Finset E) (a u:E) := P.filter (fun x => ∃t:ℝ, x=a+t•u)
theorem bag_eq_ray (P:Finset E) (a u:E) (hu:‖u‖=1) : bag P a u = ray P u hu (foot u hu a) := by
  ext x; simp only [bag,ray,mem_filter,foot_eq_iff]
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
end File_EuclideanLineClip

section File_TwoLineKernel
/-  # The two-line squared distance function -/
namespace Erdos1083.TwoLines
open Polynomial Finset GridPalette
open scoped Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable
def K (k x t : ℝ) := x^2+t^2-2*k*x*t
private lemma quad_test {α : Type*} (S : Finset α) (w : α → ℝ) (hw : (S : Set α).InjOn w) (a b c : ℝ)
    (h : ¬(a=0 ∧ b=0 ∧ c=0)) (he : ∀ s∈S, a*(w s)^2+b*w s+c=0) : S.card≤2 := by
  let p : ℝ[X] := C a * X^2 + C b * X + C c
  have hne : p ≠ 0 := by
    intro eq
    have e (t : ℝ) : a*t^2+b*t+c=0 := by simpa [p] using congrArg (eval t) eq
    apply h
    have h0 := e 0; have h1 := e 1; have hn := e (-1)
    norm_num at h0 h1 hn
    exact ⟨by linarith, by linarith, h0⟩
  have hmem : (S.image w).val ⊆ p.roots := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show z∈S.image w from hz)
    apply (mem_roots hne).mpr
    simpa [IsRoot,p] using he x hx
  calc S.card = (S.image w).card := (card_image_of_injOn hw).symm
       _ ≤ p.natDegree := card_le_degree_of_subset_roots hmem
       _ ≤ 2 := natDegree_quadratic_le
private lemma cross_test (S : Finset (ℝ×ℝ)) {k t t' u u' : ℝ} (hk:k≠0) (h1:k^2≠1)
    (ht:t^2≠t'^2) (hd:t ≠ u ∨ t' ≠ u')
    (et : ∀ p∈S,K k p.1 t=K k p.2 t') (eu : ∀ p∈S,K k p.1 u=K k p.2 u') : S.card ≤ 2 := by
  let A := 2*k*(t-u)
  let B := -2*k*(t'-u')
  let L := t^2-u^2-t'^2+u'^2 - A*k*t-B*k*t'
  let C := (k^2-1)*(t^2-t'^2)
  have hC : C ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr ht)
  let x (p : ℝ×ℝ) := p.1-k*t
  let y (p : ℝ×ℝ) := p.2-k*t'
  let U p := x p + y p
  let V p := x p - y p
  have hpoly p (hp:p∈S) : U p*V p=C := by
    have e:=et p hp
    dsimp [U,V,x,y,C,K] at *
    linear_combination e
  have hline p (hp:p∈S) : (A+B)*U p + (A-B)*V p=2*L := by
    have e:=et p hp; have e':=eu p hp
    dsimp [U,V,x,y,L,A,B,K] at *
    linear_combination 2*e' - 2*e
  have I : (S:Set (ℝ×ℝ)).InjOn U := by
    intro p hp q hq hE
    have hn : U q≠0 := fun hn => hC <| by rw [←hpoly q hq,hn,zero_mul]
    have hv : V p=V q := mul_left_cancel₀ hn (calc U q*V p = U p*V p := by rw [hE]
                                                   _ = U q*V q := (hpoly p hp).trans (hpoly q hq).symm)
    dsimp [U,V,x,y] at hE hv
    exact Prod.ext (by linarith) (by linarith)
  apply quad_test S U I (A+B) (-2*L) ((A-B)*C)
  · rintro ⟨hab,_,hC'⟩
    have hdif := (mul_eq_zero.mp hC').resolve_right hC
    have hA : A=0 := by linarith
    have hB : B=0 := by linarith
    dsimp [A] at hA; dsimp [B] at hB
    rcases hd with h|h
    · exact (mul_ne_zero (mul_ne_zero (by norm_num) hk) (sub_ne_zero.mpr h)) hA
    · exact (mul_ne_zero (mul_ne_zero (by norm_num) hk) (sub_ne_zero.mpr h)) hB
  · intro p hp
    linear_combination U p*(hline p hp) - (A-B)*(hpoly p hp)
private lemma mono {n} (y : Fin n→ℝ) (hy : StrictMono y) (k x : ℝ) {i j : Fin n} (b : Bool)
    (hi:decide (k*x≤y i)=b) (hj:decide (k*x≤y j)=b)
    (he:GridZones.rank b i < GridZones.rank b j) : K k x (y i)<K k x (y j) := by
  cases b
  · simp only [GridZones.rank, Bool.false_eq_true, if_false] at he
    simp only [decide_eq_false_iff_not] at hi hj
    have e := hy (show j < i by omega)
    have z := mul_pos (sub_pos.mpr e) (show 0<2*k*x-y i-y j by linarith)
    dsimp [K]; nlinarith only [z]
  · simp [GridZones.rank] at he
    simp only [decide_eq_true_eq] at hi hj
    have e := hy he
    have z := mul_pos (sub_pos.mpr e) (show 0<y i+y j-2*k*x by linarith)
    dsimp [K]; nlinarith only [z]
theorem kernel_palette (S T : Finset ℝ) (m : ℕ) (hs:m≤S.card) (ht:m≤T.card)
    (k : ℝ) (hk:k≠0) (hns:k^2≠1) (P : Finset ℝ) (hp : ∀x∈S,∀y∈T,K k x y∈P) :
    m^4 ≤ 80^3*P.card^3 := by
  obtain ⟨A,hAS,hA⟩:=exists_subset_card_eq hs
  obtain ⟨B,hBT,hB⟩:=exists_subset_card_eq ht
  let e := B.orderIsoOfFin hB
  let y (i:Fin m) : ℝ := (e i).val
  have hy : StrictMono y := fun _ _ h => e.strictMono h
  let D : Family ℝ m := ⟨A,fun a i => K k a (y i),fun x i => decide (k*x≤y i),fun p => (y p.1)^2 ≠ (y p.2)^2⟩
  have H : Bounds D := by
    constructor
    · intro a _ i j b hi hj he
      exact mono y hy k a b hi hj he
    · intro q
      let R := (A ×ˢ A).filter (fun p => matchAt D p q)
      apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) 2
      intro a _
      let X := R.filter fun r => r.1=a
      have hI : (X:Set (ℝ×ℝ)).InjOn Prod.snd := fun _ hp _ hq he =>
        Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      apply quad_test X Prod.snd hI 1 (-2*k*y q.2) (y q.2^2 - K k a (y q.1)) (by simp)
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      rw [←h2]
      have hE : K k p.1 (y q.1) = K k p.2 (y q.2) := (mem_filter.mp h1).2
      dsimp only [K] at *; linear_combination -hE
    · intro p hp q _ hne
      apply cross_test _ hk hns (show y p.1^2≠y p.2^2 from mem_good.mp hp)
         (Or.imp hy.injective.ne hy.injective.ne (not_and_or.mp (fun h => hne (Prod.ext h.1 h.2))))
      · intro r hr; exact (mem_filter.mp hr).2.1
      · intro r hr; exact (mem_filter.mp hr).2.2
    · calc (bad D).card ≤ 2*(univ : Finset (Fin m)).card := by
             apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun _ _ => mem_univ _) 2
             intro j _
             let X := (bad D).filter fun q => q.1=j
             let w (p:Pair m) := y p.2
             have hI : (X:Set (Pair m)).InjOn w := fun _ hp _ hq h =>
               Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (hy.injective h)
             apply quad_test X w hI 1 0 (-(y j)^2) (by simp)
             intro p hp
             obtain ⟨h1,h2⟩ := mem_filter.mp hp
             have he0 : ¬(y p.1^2≠y p.2^2) := mem_bad.mp h1
             have he : y p.1^2=y p.2^2 := not_not.mp he0
             dsimp only [w]; rw [←h2]; linarith
           _ = _ := by simp
  exact ordered_palette D H hA P (fun x hx i => hp _ (hAS hx) _ (hBT (e i).property))
end
end Erdos1083.TwoLines
end File_TwoLineKernel

section File_AffineLineDichotomy
/-  # Two rich affine lines in a small distance palette -/
namespace Erdos1083.TwoLines
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def linePoints (P : Finset E) (a u : E) := P.filter fun z => ∃ t : ℝ, z = a + t • u
lemma mem_linePoints {P : Finset E} {a u x : E} :
    x∈linePoints P a u ↔ x∈P ∧ ∃t : ℝ, x=a+t•u := mem_filter
private lemma param_sample (P : Finset E) (a u : E) (hu : inner ℝ u u=1) (A : ℝ) :
    ∃ T : Finset ℝ, T.card=(linePoints P a u).card ∧ ∀t∈T,(a + A•u) + t•u ∈ P := by
  let f (x : E) := inner ℝ (x-a) u - A
  have recov (x : E) (hx:x∈linePoints P a u) : (a+A•u)+f x • u=x := by
    obtain ⟨_,s,rfl⟩ := mem_linePoints.mp hx
    simp only [f,add_sub_cancel_left,real_inner_smul_left,hu,mul_one,sub_smul]
    abel
  refine ⟨(linePoints P a u).image f,card_image_of_injOn ?_,?_⟩
  · intro x hx y hy h
    rw [← recov x hx,← recov y hy,h]
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [recov x hx]; exact (mem_linePoints.mp hx).1
private lemma special_cos {u v : E} (hu : inner ℝ u u=1) (hv : inner ℝ v v=1)
    (h : (inner ℝ u v)^2=1) : u=v ∨ u= -v := by
  have hc := real_inner_comm u v
  rcases sq_eq_one_iff.mp h with hp|hm
  · left; apply sub_eq_zero.mp; apply (@inner_self_eq_zero ℝ _ _ _ _).mp
    simp only [inner_sub_left,inner_sub_right,hu,hv,hc,hp]; norm_num
  · right; apply eq_neg_of_add_eq_zero_left; apply (@inner_self_eq_zero ℝ _ _ _ _).mp
    simp only [inner_add_left,inner_add_right,hu,hv,hc,hm]; norm_num
theorem affine_line_dichotomy (P : Finset E) (s : Finset ℝ)
    (hs : ∀x∈P,∀y∈P,dist x y ^2 ∈ s) (a b u v : E)
    (hu : inner ℝ u u=1) (hv : inner ℝ v v=1)
    (m : ℕ) (h1:m≤(linePoints P a u).card) (h2:m≤(linePoints P b v).card)
    (hrich : 80^3*s.card^3 < m^4) : u=v ∨ u= -v ∨ inner ℝ u v = 0 := by
  let k := inner ℝ u v
  by_cases hk : k=0
  · exact .inr (.inr hk)
  by_cases hns : k^2=1
  · exact (special_cos hu hv hns).imp_right Or.inl
  let D := a-b
  let A0 := inner ℝ D u
  let B0 := inner ℝ D v
  let B := (B0-k*A0)/(1-k^2)
  let A := k*B-A0
  have eqB : B*(1-k^2)=B0-k*A0 := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hns))
  let a' := a + A • u
  let b' := b + B • v
  let w := a'-b'
  have hw : w = D + A•u - B•v := by dsimp only [w,D,a',b']; abel
  have hwu : inner ℝ w u=0 := by
    rw [hw,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hu,real_inner_comm u v]
    change A0+A*1-B*k=0; dsimp only [A]; ring
  have hwv : inner ℝ w v=0 := by
    rw [hw,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hv]
    change B0+A*k-B*1=0; dsimp only [A]; linear_combination -eqB
  obtain ⟨S,hS,hsP⟩ := param_sample P a u hu A
  obtain ⟨T,hT,htP⟩ := param_sample P b v hv B
  let c := inner ℝ w w
  have dEq (x y : ℝ) : dist (a'+x•u) (b'+y•v)^2 = c + K k x y := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,
      show a'+x•u-(b'+y•v)=w+x•u-y•v by dsimp [w]; abel]
    have huw := (real_inner_comm w u).trans hwu
    have hvw := (real_inner_comm w v).trans hwv
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,hwu,hwv,huw,hvw,hu,hv,real_inner_comm u v,c,K,k]
    ring
  exfalso; apply hrich.not_ge
  let s' := s.image (·-c)
  calc m^4 ≤ 80^3*s'.card^3 := kernel_palette S T m (hS.symm ▸ h1) (hT.symm ▸ h2) k hk hns s' (by
          intro x hx y hy
          apply mem_image.mpr
          exact ⟨_,hs _ (hsP x hx) _ (htP y hy), by rw [dEq]; ring⟩)
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_image_le _)
theorem line_dichotomy_of_dist (P : Finset E) (s : Finset ℝ)
    (hs : ∀x∈P,∀y∈P,x≠y → dist x y ∈ s) (a b u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (m : ℕ) (h1:m≤(linePoints P a u).card) (h2:m≤(linePoints P b v).card)
    (hrich : 80^3*(s.card+1)^3 < m^4) : u=v ∨ u= -v ∨ inner ℝ u v = 0 := by
  let S := insert 0 (s.image (·^2))
  apply affine_line_dichotomy P S _ a b u v (by simp [hu])
    (by simp [hv]) m h1 h2
  · have h : S.card ≤ s.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) hrich
  · intro x hx y hy
    rcases eq_or_ne x y with rfl|h
    · simp [S]
    · exact mem_insert_of_mem <| mem_image.mpr ⟨_,hs x hx y hy h,rfl⟩
end
end Erdos1083.TwoLines
end File_AffineLineDichotomy

section File_PinnedDistPlane
/-  # A pinned ordinary-distance bound in any Euclidean plane -/
namespace Erdos1083.PinnedDistPlane
open Finset PinnedDot3
def sqDist (x y : Pt) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2
private noncomputable def slope (y z : Pt) := -(z.1-y.1)/(z.2-y.2)
private noncomputable def bisector (y z : Pt) : Pt :=
  let m := slope y z
  (m, y.2 - m*y.1 + (1+m^2)/2 * (z.2-y.2))
private lemma slope_spec (y z : Pt) (h : z.2≠y.2) : slope y z * (z.2-y.2) = -(z.1-y.1) := by
  unfold slope; field_simp
private lemma bisector_inj (y z z' : Pt) (h : z.2≠y.2) (h' : z'.2≠y.2)
    (hh : bisector y z = bisector y z') : z=z' := by
  have hs : slope y z = slope y z' := congrArg Prod.fst hh
  have hb := congrArg Prod.snd hh
  change y.2 - slope y z*y.1 + (1+(slope y z)^2)/2*(z.2-y.2) = _ at hb
  change _ = y.2 - slope y z'*y.1 + (1+(slope y z')^2)/2*(z'.2-y.2) at hb
  rw [hs] at hb
  have hy : z.2 = z'.2 := by
    have hm : (1 + (slope y z')^2)*(z.2 - z'.2) = 0 := by linear_combination 2*hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by positivity))
  have ha := slope_spec y z h
  rw [hs,hy,slope_spec y z' h'] at ha
  exact Prod.ext (by linarith) hy
private lemma bisector_inc (y x z : Pt) (h : z.2≠y.2) (he : sqDist x y = sqDist x z) :
    x.2 = (bisector y z).1 * x.1 + (bisector y z).2 := by
  change x.2 = slope y z*x.1 + (y.2-slope y z*y.1+(1+(slope y z)^2)/2*(z.2-y.2))
  unfold sqDist at he
  unfold slope; field_simp [sub_ne_zero.mpr h]
  linear_combination he
private lemma graph_injection (W : Finset Pt) (y : Pt) (S : Finset (Pt × Pt))
    (T : Pt → Pt) (hinj : Function.Injective T)
    (hs : ∀ p ∈ S, p.1 ∈ W ∧ p.2 ∈ W ∧ (T p.2).2 ≠ (T y).2 ∧
       sqDist (T p.1) (T y) = sqDist (T p.1) (T p.2))
    {B : ℕ} (hb : PlanarBound W.card B) : S.card ≤ B := by
  classical
  let F : Pt → Pt := fun z => bisector (T y) (T z)
  let P := W.image T; let L := W.image F
  refine le_trans (b := graphCount P L) ?_ (hb P L card_image_le card_image_le)
  apply card_le_card_of_injOn (fun e : Pt × Pt => (T e.1, F e.2))
  · rintro ⟨x,z⟩ he
    obtain ⟨hx,hz,hv,hh⟩ := hs _ he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hz⟩,
      bisector_inc (T y) (T x) (T z) hv hh⟩
  · rintro ⟨x,z⟩ he ⟨x',z'⟩ he' hh
    obtain ⟨_,_,hv,_⟩ := hs _ he; obtain ⟨_,_,hv',_⟩ := hs _ he'
    have h1 : T x = T x' := congrArg (Prod.fst : Pt × Pt → Pt) hh
    have h2 : F z = F z' := congrArg (Prod.snd : Pt × Pt → Pt) hh
    exact Prod.ext (hinj h1) (hinj (bisector_inj (T y) (T z) (T z') hv hv' h2))
open Classical in
noncomputable def siteColl (W : Finset Pt) (y : Pt) :=
  ((W ×ˢ W).filter fun p => sqDist p.1 y = sqDist p.1 p.2).card
theorem siteColl_le (W : Finset Pt) (y : Pt) {B : ℕ} (hb : PlanarBound W.card B) :
    siteColl W y ≤ W.card + 2*B := by
  classical
  let S := (W ×ˢ W).filter fun p => sqDist p.1 y = sqDist p.1 p.2
  let R := S.filter (fun p => p.2 ≠ y)
  have hsame : (S.filter (fun p => p.2=y)).card ≤ W.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp; exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp q hq hh; exact Prod.ext hh ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have h0 : (R.filter (fun p => p.2.2 ≠ y.2)).card ≤ B := by
    apply graph_injection W y _ id Function.injective_id _ hb
    intro p hp
    obtain ⟨hR,hv⟩ := mem_filter.mp hp
    obtain ⟨hS,_⟩ := mem_filter.mp hR
    obtain ⟨hm,he⟩ := mem_filter.mp hS
    exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hv,he⟩
  have h1 : (R.filter (fun p => ¬p.2.2 ≠ y.2)).card ≤ B := by
    apply graph_injection W y _ Prod.swap Prod.swap_injective _ hb
    intro p hp
    obtain ⟨hR,hv⟩ := mem_filter.mp hp
    obtain ⟨hS,hn⟩ := mem_filter.mp hR
    obtain ⟨hm,he⟩ := mem_filter.mp hS
    refine ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,fun hx => hn (Prod.ext hx (not_not.mp hv)),?_⟩
    dsimp [sqDist] at he ⊢; linarith
  change S.card ≤ _
  rw [← S.card_filter_add_card_filter_not (fun p => p.2=y)]
  change _ + R.card ≤ _
  rw [← R.card_filter_add_card_filter_not (fun p => p.2.2≠y.2)]
  omega
private lemma cauchy_colls {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card^2 ≤ (s.image f).card * colls s f := by
  classical
  let T := s.image f
  let mass c := (s.filter (fun a => f a = c)).card
  have ht (a) (ha : a ∈ s) : f a ∈ T := mem_image_of_mem _ ha
  have hsum : ∑ c ∈ T, mass c = s.card := by
    dsimp only [mass]
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr ht]
  have hs : ∑ c ∈ T, mass c ^ 2 = colls s f := calc
    _ = ∑ c∈T, ∑ a∈s with f a = c, mass (f a) := by
      apply sum_congr rfl
      intro c _
      rw [sum_congr rfl (g := fun _ => mass c) (by
        intro i hi; rw [(mem_filter.mp hi).2])]
      simp [pow_two, mass]
    _ = ∑ a∈s, mass (f a) := sum_fiberwise_of_maps_to ht _
    _ = _ := by
      simp only [colls,card_filter,sum_product,mass]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      simp [eq_comm]
  have q := sq_sum_le_card_mul_sum_sq (s := T) (f := mass)
  simpa [hsum,hs,T] using q
theorem pin_sqDist_cube (hp : PlanarST.Partition2D) {W : Finset Pt} (hn : W.Nonempty) :
    ∃ w∈W, W.card^2 ≤ 1061208 * (W.image (sqDist w)).card^3 := by
  classical
  obtain ⟨B,hB,hp,hc⟩ := planarBound_of_dyadic (PlanarST.partitionParameterBound hp)
    (card_ne_zero.mpr hn)
  have hswap : ∑ w∈W, colls W (sqDist w) = ∑ y∈W, siteColl W y := by
    simp only [colls,siteColl,card_filter,sum_product]; exact sum_comm
  obtain ⟨w,hw,h⟩ := Finset.exists_le_of_sum_le (f := fun w => colls W (sqDist w))
    (g := fun _ => W.card + 2*B) hn (by
      rw [hswap]; exact sum_le_sum (fun y _ => siteColl_le W y hp))
  let d := (W.image (sqDist w)).card
  have he : W.card^2 ≤ d*(3*B) := (cauchy_colls W _).trans (Nat.mul_le_mul_left _ (by omega))
  have hf : W.card^4 * W.card^2 ≤ W.card^4*(1061208*d^3) := calc
    _ = (W.card^2)^3 := by ring
    _ ≤ (d*(3*B))^3 := Nat.pow_le_pow_left he _
    _ = (27*d^3)*B^3 := by ring
    _ ≤ (27*d^3)*(34^3*W.card^4) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring
  exact ⟨w,hw,Nat.le_of_mul_le_mul_left hf (pow_pos (card_pos.mpr hn) _)⟩
private def coords (v : EuclideanSpace ℝ (Fin 2)) : Pt := (v 0, v 1)
private lemma coords_inj : Function.Injective coords := by
  intro x y h
  apply PiLp.ext
  intro i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
private lemma sqDist_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    sqDist (coords x) (coords y) = dist x y ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sqDist, coords, sq_abs]
theorem pinned_distance (hp : PlanarST.Partition2D) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {W : Finset E} (hn : W.Nonempty) :
    ∃ w∈W, W.card^2 ≤ 1061208 * (W.image (dist w)).card^3 := by
  classical
  let e := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let f : E → Pt := fun x => coords (e x)
  have hq (x y : E) : sqDist (f x) (f y) = dist x y ^ 2 :=
    (sqDist_coords _ _).trans (by rw [e.dist_map])
  have hf : Function.Injective f := coords_inj.comp e.injective
  obtain ⟨w,hw,h⟩ := pin_sqDist_cube hp (W:=W.image f) (hn.image _)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  have he : ((W.image f).image (sqDist (f z))) = (W.image (dist z)).image (fun d => d^2) := by
    rw [image_image, image_image]
    exact image_congr (fun y _ => hq z y)
  rw [card_image_of_injOn hf.injOn,he] at h
  exact ⟨z,hz,h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_image_le _))⟩
end Erdos1083.PinnedDistPlane
end File_PinnedDistPlane

section File_EuclideanClipFinal
/-  # Removing all long affine lines from a three-dimensional putative counterexample -/
namespace Erdos1083.EuclideanLineClip
open Finset Filter
open scoped EuclideanGeometry InnerProductSpace
def clipConstant : ℕ := 18*((1061208+1)*1000002^3)
theorem prune (P : Finset (ℝ^3)) {m:ℕ} (hm : 2 ≤ m)
    (hgap : 80^3 * (distinctDistances P+1)^3 < m^4) :
    ∃ Q ⊆ P, m^2*(P.card-Q.card) ≤ clipConstant*(distinctDistances P+1)^3 ∧
      ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card < m := by
  classical
  apply clip_three PlanarST.partition2D (K:=1061208) (fun _ hdim _ hn =>
    PinnedDistPlane.pinned_distance PlanarST.partition2D hdim hn) P hm
  intro a u b v hu hv ha hb
  refine TwoLines.line_dichotomy_of_dist P (distanceSet P) ?_ a b u v hu hv m ha hb hgap
  intro x hx y hy hxy; exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
theorem prune_half (P:Finset (ℝ^3)) (h : 2*clipConstant*(distinctDistances P+1)^3 ≤ P.card^2) :
    ∃ Q ⊆ P, P.card ≤ 2*Q.card ∧
      ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card ≤ P.card.sqrt := by
  let m := P.card.sqrt+1
  have h1 : 0 < P.card := by
    by_contra! e; rw [Nat.le_zero.mp e] at h
    simp [clipConstant] at h
  have hm : 2 ≤ m := by dsimp only [m]; exact Nat.succ_le_succ ((Nat.sqrt_le_sqrt (m:=1) h1))
  have hlarge : P.card < m^2 := Nat.lt_succ_sqrt' _
  have hgap := calc 80^3 * (distinctDistances P+1)^3 ≤ 2*clipConstant*(distinctDistances P+1)^3 := by gcongr; decide
                    _ ≤ _ := h
                    _ < (m^2)^2 := Nat.pow_lt_pow_left hlarge (by decide)
                    _ = m^4 := by ring
  obtain ⟨Q,hQ,hMass,hc⟩ := prune P hm hgap
  refine ⟨Q,hQ,?_,fun a u hu => Nat.le_of_lt_succ (hc a u hu)⟩
  have bound := calc m^2 * (2*(P.card-Q.card)) = 2*(m^2*(P.card-Q.card)) := by ring
                     _ ≤ 2*(clipConstant*(distinctDistances P+1)^3) := Nat.mul_le_mul_left _ hMass
                     _ = _ := (mul_assoc ..).symm
                     _ ≤ _ := h
                     _ ≤ m^2*P.card := by rw [sq P.card]; gcongr
  have := Nat.le_of_mul_le_mul_left bound (by omega : 0 < m^2)
  omega
theorem eventual_gap (C : ℕ) {δ:ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) → C*(s+1)^3 ≤ n^2 := by
  have hh := ((tendsto_rpow_atTop (show 0<3*δ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*(C:ℝ))
  filter_upwards [hh,eventually_ge_atTop (max 1 C)] with n hn hN s hs
  have hn1 : 1 ≤ n := (le_max_left ..).trans hN
  have hCn : C ≤ n := (le_max_right ..).trans hN
  change 8*(C:ℝ) ≤ (n:ℝ)^(3*δ) at hn
  by_cases h0:s=0
  · simp [h0]; exact hCn.trans (by nlinarith)
  · have hN0 : (0:ℝ)<n := by exact_mod_cast hn1
    have hsg : (s:ℝ)+1 ≤ 2*(n:ℝ)^((2:ℝ)/3-δ) := by
      have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
      linarith
    have F := calc (C:ℝ)*((s:ℝ)+1)^3 ≤ (C:ℝ)*(2*(n:ℝ)^((2:ℝ)/3-δ))^3 := by gcongr
                   _ = (8*(C:ℝ))*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by
                     rw [Real.rpow_mul hN0.le,Real.rpow_ofNat]; ring
                   _ ≤ (n:ℝ)^(3*δ)*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by gcongr
                   _ = (n:ℝ)^2 := by rw [←Real.rpow_add hN0,show 3*δ+((2:ℝ)/3-δ)*3=2 by ring,Real.rpow_two]
    exact_mod_cast F
theorem eventual_prune_half {δ:ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P:Finset (ℝ^3), P.card=n → (distinctDistances P:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ Q ⊆ P, n ≤ 2*Q.card ∧ ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card ≤ n.sqrt := by
  filter_upwards [eventual_gap (2*clipConstant) hδ] with n hn P hP hs
  subst n; exact prune_half P (hn _ hs)
end Erdos1083.EuclideanLineClip
end File_EuclideanClipFinal

section File_RetainedMargin
/-  # Margins at any retained positive fraction of the original population -/
namespace Erdos1083.RetainedMargin
open Filter
theorem power (L : ℕ) (hL : 1 ≤ L) {a δ e : ℝ} (he : 0 < e) (heδ : 2*e ≤ δ)
    (ha : 0 ≤ a-e) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, n ≤ L*q → (s : ℝ) < (n : ℝ)^(a-δ) →
      (s : ℝ) < (q : ℝ)^(a-e) := by
  have hpow := ((tendsto_rpow_atTop he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((L : ℝ)^(a-e))
  filter_upwards [hpow, eventually_ge_atTop (1 : ℕ)] with n hn h1 q s hnq hs
  change (L : ℝ)^(a-e) ≤ (n : ℝ)^e at hn
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos := Real.rpow_pos_of_pos hLr (a-e)
  have aux := calc (L : ℝ)^(a-e)*(n : ℝ)^(a-δ) ≤ (n : ℝ)^e*(n : ℝ)^(a-δ) := by gcongr
                   _ = (n : ℝ)^(e+(a-δ)) := (Real.rpow_add hn0 ..).symm
                   _ ≤ (n : ℝ)^(a-e) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
                   _ ≤ ((L : ℝ)*q)^(a-e) := Real.rpow_le_rpow hn0.le (by exact_mod_cast hnq) ha
                   _ = (L : ℝ)^(a-e)*(q : ℝ)^(a-e) := Real.mul_rpow hLr.le (by positivity)
  exact hs.trans_le (le_of_mul_le_mul_left aux hpos)
theorem three (L M : ℕ) (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, n ≤ L*q → (s : ℝ) < (n : ℝ)^((2 : ℝ)/3-δ) →
      (s : ℝ) < (q : ℝ)^((2 : ℝ)/3-min (δ/2) (1/3)) ∧
      (s+1)^3 ≤ q^2 ∧ M*(s+1) ≤ q := by
  let e : ℝ := min (δ/2) (1/3)
  have he : 0 < e := lt_min (half_pos hδ) (by norm_num)
  have he' : 2*e ≤ δ := by have := min_le_left (δ/2) (1/3:ℝ); dsimp only [e]; linarith
  have ha : 0 ≤ (2:ℝ)/3-e := by have := min_le_right (δ/2) (1/3:ℝ); dsimp only [e]; linarith
  filter_upwards [power L hL he he' ha, EuclideanLineClip.eventual_gap (L^2*(M^3+1)) hδ]
    with n hp hg q s hnq hs
  have H : L^2*((M^3+1)*(s+1)^3) ≤ L^2*q^2 := calc
      _ = L^2*(M^3+1)*(s+1)^3 := by ac_rfl
      _ ≤ n^2 := hg s hs
      _ ≤ (L*q)^2 := Nat.pow_le_pow_left hnq _
      _ = _ := mul_pow ..
  have hU := Nat.le_of_mul_le_mul_left H (pow_pos (by omega : 0 < L) _)
  refine ⟨hp q s hnq hs, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (by omega : 0 < M^3+1)).trans hU
  · apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).1
    calc (M*(s+1))^3 = M^3*(s+1)^3 := mul_pow ..
         _ ≤ (M^3+1)*(s+1)^3 := by gcongr; omega
         _ ≤ q^2 := hU
         _ ≤ q^3 := by cases q <;> simp [pow_succ]
end Erdos1083.RetainedMargin
end File_RetainedMargin

section File_EuclideanThreeRows
/-  # A common clipped cloud and dense physical direction rows in Euclidean three-space -/
noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Finset Filter
def degreeLimit (n : ℕ) (η : ℝ) : ℕ := ⌊(n:ℝ)^((2:ℝ)/3+η)⌋₊
structure Prepared (n : ℕ) (δ : ℝ) (P Q : Finset Point) : Prop where
  subset : Q ⊆ P
  upper : Q.card ≤ n
  half : n ≤ 2*Q.card
  line_cap : ∀ a u : Point, ‖u‖=1 → (EuclideanLineClip.bag Q a u).card ≤ n.sqrt
  original_palette : (distinctDistances Q : ℝ) ≤ (n : ℝ)^((2:ℝ)/3)
  retained_palette : (distinctDistances Q : ℝ) < (Q.card : ℝ)^((2:ℝ)/3-min (δ/2) (1/3))
  cube : (distinctDistances Q+1)^3 ≤ Q.card^2
  linear : 256*(distinctDistances Q+1) ≤ Q.card
theorem eventually_prepared {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Point, P.card = n →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) → ∃ Q, Prepared n δ P Q := by
  filter_upwards [EuclideanLineClip.eventual_prune_half hδ,
    RetainedMargin.three 2 256 (by decide) hδ, eventually_ge_atTop (1:ℕ)] with n hpr hmar h1 P hp hs
  obtain ⟨Q,hQ,hsize,hcap⟩ := hpr P hp hs
  have hsub := DistanceSlice.subset_palette hQ
  have hgap := lt_of_le_of_lt (Nat.cast_le.mpr hsub) hs
  obtain ⟨hr,hc,hl⟩ := hmar Q.card (distinctDistances Q) hsize hgap
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h1
  exact ⟨Q,hQ,hp ▸ card_le_card hQ,hsize,hcap,
    hgap.le.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith)),hr,hc,hl⟩
def GoodPinSupply (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ Q : Finset Point, Q.card ≤ n → n ≤ 2*Q.card →
    (distinctDistances Q : ℝ) ≤ (n:ℝ)^((2:ℝ)/3) →
    ∃ (G : Finset Point) (B : ℕ), GoodPins Q G B ∧ 16*(B+1)+1 ≤ degreeLimit n η
end Erdos1083.EuclideanThreeRows
end
end File_EuclideanThreeRows

section File_EuclideanThreeScopedRows
/-  # Dense Euclidean rows from the native three-dimensional radial theorem -/
noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Filter Finset
theorem goodPins_of_typical {Q G : Finset Point} {B : ℕ}
    (h : RadialScope.Typical Q (fun p ↦ p.ofLp) G B) : GoodPins Q G B := by
  apply GoodPins.of_counting h.subset h.dense
  · exact h.pivot
  · intro p hp f hf
    exact h.patch_bound hp (Subset.rfl : Q ⊆ Q) f hf
end Erdos1083.EuclideanThreeRows
end
end File_EuclideanThreeScopedRows

section File_EuclideanThreeUnitSignature
/-  # Physical unit interpolation on a real Euclidean three-space pin row -/
namespace Erdos1083.EuclideanThreeRows
open MvPolynomial Finset
open scoped EuclideanGeometry
attribute [local instance low] Classical.propDecidable
def UnitRowInterpolation : Prop :=
  ∀ {ι : Type} {Q : Finset (ℝ^3)} (p : ℝ^3) {B : ℕ},
    (∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 →
      (Q.filter fun x ↦ (x-p) 0 ≠ 0 ∧ eval (RadialForms.affineDir (x-p).ofLp) f = 0).card ≤
        B*f.totalDegree) →
    ∀ q : ι → ℝ^3, (∀ i, q i ∈ Q) → (∀ i, (q i-p) 0 ≠ 0) →
      AngularFieldRank.Marginal (fun i ↦ (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1)
end Erdos1083.EuclideanThreeRows
end File_EuclideanThreeUnitSignature

section File_EuclideanThreeNativeRows
/-  # From the native radial and interpolation theorems to one clipped Euclidean graph -/
noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Finset Filter
attribute [local instance low] Classical.propDecidable
private theorem mem_native_row {X : Type*} {Q : Finset X} {S : Finset (X × X)} {p x : X} :
    x ∈ PhysicalRows.row Q S p ↔ x ∈ Q ∧ (p,x) ∈ S := by simp [PhysicalRows.row]
theorem rows_of_typical {Q G : Finset Point} {B D : ℕ}
    (h : RadialScope.Typical Q (fun p ↦ p.ofLp) G B) (hn : 256*(distinctDistances Q+1) ≤ Q.card)
    (hD : 16*(B+1)+1 ≤ D) (ci : UnitRowInterpolation) : Rows Q (segments Q G) D := by
  have g := goodPins_of_typical h
  refine ⟨PhysicalRows.kept_subset ..,
    PhysicalRows.affine_dense Q G (excluded Q) g.subset g.dense le_rfl hn g.pivot,
    PhysicalRows.affine_fibers Q G (excluded Q) cutoff, ?_⟩
  intro p
  let R := PhysicalRows.row Q (segments Q G) p
  have hm (i : R) := PhysicalRows.mem_kept.mp (mem_native_row.mp i.2).2
  intro i
  have hc := ci p (B := B) (Q := Q) (h.zeros p (hm i).2.1) (fun j : R ↦ (j : Point))
    (fun j ↦ (hm j).1.2.1) (fun j he ↦ (hm j).2.2.2 (mem_filter.mpr ⟨(hm j).1.2.1,he⟩))
  obtain ⟨f,hf,h1,h0⟩ := hc i
  exact ⟨f,hf.trans hD,h1,h0⟩
theorem eventually_native {δ η : ℝ} (hδ : 0 < δ) (hs : Scope η) (ci : UnitRowInterpolation) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Point, P.card = n →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ (Q G : Finset Point) (S : Finset (Point × Point)), Prepared n δ P Q ∧
        RadialScope.Typical Q (fun p ↦ p.ofLp) G (RadialScope.budget η n) ∧ S = segments Q G ∧
        Rows Q S (degreeLimit n η) ∧ n^2 ≤ 16*S.card := by
  filter_upwards [eventually_prepared hδ, hs] with n hprep hscope P hP hsmall
  obtain ⟨Q,hQ⟩ := hprep P hP hsmall
  obtain ⟨⟨G,hG⟩,hD⟩ := hscope Q hQ.upper hQ.half hQ.original_palette
  have hrows := rows_of_typical (D := degreeLimit n η) hG hQ.linear (by unfold degreeLimit; omega) ci
  exact ⟨Q,G,segments Q G,hQ,hG,rfl,hrows,hrows.original_mass hQ.half⟩
end Erdos1083.EuclideanThreeRows
end
end File_EuclideanThreeNativeRows

section File_EuclideanThreeProfile
/-  # The Euclidean three-dimensional induction step -/
namespace Erdos1083.EuclideanThreeProfile
open EuclideanThreeRows HouseholderScale HouseholderRows Filter Finset
variable {K : Type} [Field K] {fee : ℕ}
theorem profile (scope : ∀ η : ℝ, 0 < η → Scope η) (ci : UnitRowInterpolation)
    (law : EuclideanThreeMeasurements.ControlLaw K fee)
    (hmotion : ∀ θ : ℝ, 0 < θ → HighMotionSupply.euclidean θ) :
    RankProfile (Point ≃ᵃⁱ[ℝ] Point) K 2 (fun _ : Finset Point ↦ True) := by
  intro δ hδ ξ hξ
  refine ⟨_, allowance_nonneg 2 fee 100000000, ?_⟩
  filter_upwards [eventually_native hδ (scope ξ hξ) ci, hmotion ξ hξ,
      eventually_ge_atTop 1] with n hr hm hn P hP _ hs
  have hα : alpha 2 = (2:ℝ)/3 := by norm_num [alpha]
  rw [hα] at hs
  obtain ⟨Q,G,S,h,_,_,r,_⟩ := hr P hP hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hD := (degree_bounds (m:=2) hn hξ.le).2.1
  have hpal : distinctDistances Q ≤ degree 2 n ξ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply h.original_palette.trans ((Real.rpow_le_rpow_of_exponent_le hn' ?_).trans hD)
    rw [hα]; linarith
  have hJ : degreeLimit n ξ ≤ degree 2 n ξ := by
    rw [degree, hα]; exact Nat.floor_le_ceil _
  have data : EuclideanThreeMeasurements.Data S (degreeLimit n ξ) :=
    ⟨r.fiber_on, fun p Z h₁ h₂ => r.pair_marginals p (fun z : Z ↦ z.val)
        (fun z ↦ ⟨h₁ _ z.property,h₂ _ z.property⟩)⟩
  have mt := hm Q h.upper (h.half.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))
      ((Nat.pow_le_pow_left (Nat.le_succ _) 3).trans h.cube) h.line_cap
  exact ⟨Q,h.subset,law hn hξ.le h.upper h.half hpal hJ r.subset r.dense data mt⟩
theorem cap [Infinite K] (scope : ∀ η : ℝ, 0 < η → Scope η) (ci : UnitRowInterpolation)
    (law : EuclideanThreeMeasurements.ControlLaw K fee)
    (hmotion : ∀ θ : ℝ, 0 < θ → HighMotionSupply.euclidean θ) : DimensionCap.Euclidean 3 :=
  euclidean_of_profile (profile scope ci law hmotion)
end Erdos1083.EuclideanThreeProfile
end File_EuclideanThreeProfile

