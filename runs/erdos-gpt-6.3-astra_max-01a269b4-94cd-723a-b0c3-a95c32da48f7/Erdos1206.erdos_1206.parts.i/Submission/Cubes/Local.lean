import Submission.Cubes.Counting

/-! Recording primitive collisions by the reciprocal of their largest root. -/
namespace CubeCount
open Finset CubeTransfer Filter
noncomputable section
open scoped Classical

structure Shape where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  deriving DecidableEq

def Shape.verts (a : Shape) : Finset ℕ := face a.x a.y a.z a.w

def Shape.mul (a : Shape) (d : ℕ) : Finset ℕ := a.verts.image (d * ·)

def Shape.ok (a : Shape) : Prop := Edge a.w a.x a.y a.z a.w ∧ Prim a.verts

def Shape.near (a : Shape) (L : ℕ) := L * a.w ≤ (L+1) * a.x

def shapes (n : ℕ) (P : Shape → Prop) :=
  let I := Icc 1 n
  (((I ×ˢ I ×ˢ I ×ˢ I).image fun p ↦ Shape.mk p.1 p.2.1 p.2.2.1 p.2.2.2)).filter
    (fun a ↦ a.ok ∧ P a)

def mass (n : ℕ) (P : Shape → Prop) := ∑ a ∈ shapes n P, 1/(a.w:ℝ)

def copies (m : ℕ) (A : Finset Shape) := A.biUnion fun a ↦
    (Icc 1 (m / a.w)).image a.mul

variable {n m k L d x y z w : ℕ} {P : Shape → Prop} {a : Shape}

lemma mem_shapes : a ∈ shapes n P ↔ a.ok ∧ a.w ≤ n ∧ P a := by
  constructor
  · intro h
    obtain ⟨hs,hc,hp⟩ := mem_filter.mp h
    obtain ⟨⟨x,y,z,w⟩,ht,rfl⟩ := mem_image.mp hs
    exact ⟨hc,(mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).2).2,hp⟩
  · rintro ⟨h,h₁,h₂⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(a.x,a.y,a.z,a.w),?_,rfl⟩,h,h₂⟩
    obtain ⟨hx,hy,hz,hw,_⟩ := h.1
    simp only [mem_product,mem_Icc]; omega

lemma mass_nn (n : ℕ) (P : Shape → Prop) : 0 ≤ mass n P := by
  unfold mass; exact sum_nonneg fun _ _ ↦ by positivity

lemma copies_card (m n : ℕ) (P : Shape → Prop) :
    (#(copies m (shapes n P)):ℝ) ≤ m * mass n P := by
  have h : #(copies m (shapes n P)) ≤ ∑ a ∈ shapes n P, m/a.w := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_image_le.trans ?_)
    simp
  refine (Nat.cast_le.mpr h).trans ?_
  unfold mass
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← mul_div_assoc,mul_one]
  exact Nat.cast_div_le

lemma copies_card_min {F : Finset ℕ} (hf : F ∈ copies m (shapes n P)) : 2 ≤ F.card := by
  obtain ⟨a,h,hs⟩ := mem_biUnion.mp hf
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  have hp : 0 < d := (mem_Icc.mp hd).1
  rw [Shape.mul,card_image_of_injective _ (mul_right_injective₀ hp.ne')]
  obtain ⟨_,hx,hy,hz,_⟩ := (mem_shapes.mp h).1.1
  unfold Shape.verts
  rcases hy.eq_or_lt with e|e
  · rw [e, face_card_three (hx.trans_eq e) hz]; decide
  · rw [face_card_four hx e hz]; decide

lemma Edge.normalize (h : Edge n x y z w) :
    ∃ a : Shape, a.ok ∧ ∃ d : ℕ, 0 < d ∧ x=d*a.x ∧ w=d*a.w ∧ face x y z w = a.mul d := by
  obtain ⟨hx,hxy,hyz,hzw,hw,e⟩ := h
  let d := Nat.gcd x (Nat.gcd y (Nat.gcd z w))
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have he : Nat.gcd x (Nat.gcd y (Nat.gcd z w)) = d := rfl
  have dd : d ∣ Nat.gcd x (Nat.gcd y (Nat.gcd z w)) := dvd_refl _
  obtain ⟨ha,hb,hc,hf⟩ := (Nat.dvd_gcd_iff.mp dd).imp_right fun h ↦
    (Nat.dvd_gcd_iff.mp h).imp_right Nat.dvd_gcd_iff.mp
  obtain ⟨a,ea⟩ := ha; obtain ⟨b,eb⟩ := hb; obtain ⟨c,ec⟩ := hc; obtain ⟨f,ef⟩ := hf
  refine ⟨⟨a,b,c,f⟩,?_,d,hd,ea,ef,by simp [face,Shape.mul,Shape.verts,ea,eb,ec,ef]⟩
  simp only [ea,eb,ec,ef] at he hx hxy hyz hzw e
  rw [mul_lt_mul_iff_right₀ hd] at hxy hzw
  rw [mul_le_mul_iff_right₀ hd] at hyz
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at he
  have hp := Nat.eq_of_mul_eq_mul_left hd (he.trans (mul_one _).symm)
  simp only [mul_pow, ← mul_add, mul_right_inj' (pow_ne_zero 3 hd.ne')] at e
  refine ⟨⟨Nat.pos_of_mul_pos_left hx,hxy,hyz,hzw,le_refl f,e⟩,?_⟩
  intro k hk
  simp [Shape.verts,face] at hk
  rw [← hp]
  exact Nat.dvd_gcd hk.1 (Nat.dvd_gcd hk.2.1 (Nat.dvd_gcd hk.2.2.1 hk.2.2.2))

def SeenIn (Y : Finset ℕ) (a : Shape) : Prop := ∃ d : ℕ, 0 < d ∧ a.mul d ⊆ Y

lemma hits_copies {Y : Finset ℕ} (hm : m ≤ n) (hY : Y ⊆ Icc 1 m)
    (hP : ∀ a, a.ok → SeenIn Y a → P a) {Z : Finset ℕ} (hZ : Z ⊆ Y)
    (hs : ¬Safe Z) : ∃ F ∈ copies m (shapes n P), F ⊆ Z := by
  obtain ⟨x,y,z,w,he,hf⟩ := not_safe (hZ.trans hY) hs
  obtain ⟨a,ho,d,hd,_,ew,hv⟩ := he.normalize
  have hw : d*a.w ≤ m := ew ▸ he.2.2.2.2.1
  have hwa : 0 < a.w := by obtain ⟨_,h,k,l,_⟩ := ho.1; omega
  have hw' := (Nat.le_mul_of_pos_left a.w hd).trans (hw.trans hm)
  rw [hv] at hf
  have hp := hP a ho ⟨d,hd,hf.trans hZ⟩
  exact ⟨_, mem_biUnion.mpr ⟨a,mem_shapes.mpr ⟨ho,hw',hp⟩,mem_image.mpr
    ⟨d,mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le hwa).mpr hw⟩,rfl⟩⟩,hf⟩

lemma orbit_alteration {Y : Finset ℕ} (hm : m ≤ n) (hY : Y ⊆ Icc 1 m)
    (hP : ∀ a, a.ok → SeenIn Y a → P a)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (Y.card:ℝ)*t - m * mass n P * t^2 ≤ best Y := by
  have hn : ∀ F ∈ copies m (shapes n P), F.Nonempty := fun _ h ↦
    card_pos.mp ((show 0 < 2 by decide).trans_le (copies_card_min h))
  refine le_trans ?_ (alteration (p:=fun _ ↦ t) (fun _ ↦ ⟨ht,ht'⟩) hn ?_)
  · unfold merit
    rw [sum_const,nsmul_eq_mul]
    apply sub_le_sub_left
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (copies_card m n P) (sq_nonneg t))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun F h ↦ by
      rw [prod_const]
      exact pow_le_pow_of_le_one ht ht' (copies_card_min h)
  · intro Z hz he
    by_contra hs
    obtain ⟨F,hf,h⟩ := hits_copies hm hY hP hz hs
    exact he F hf h

end
end CubeCount

/-
# Near-monochromatic shapes under a negative answer

A finite coloring may be completely arbitrary. In this generality a shape is charged for
if just one integral dilation is monochromatic. For a completely multiplicative coloring,
the test simplifies to monochromaticity of the primitive shape itself.
-/
namespace CubeCount
open Finset Filter CubeTransfer
open scoped Classical
noncomputable section
variable {L k n m : ℕ} {P : Shape → Prop}

/-- Roots in the top `1/(L+1)` fraction of the interval. -/
def window (L m : ℕ) := Ioc (L*m/(L+1)) m

lemma window_card (L m : ℕ) : m ≤ (L+1) * #(window L m) := by
  rw [window,Nat.card_Ioc]
  have h := Nat.div_mul_le_self (L*m) (L+1)
  have h' : L*m/(L+1) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by exact Nat.succ_pos L)
    exact h.trans (by nlinarith)
  zify [h'] at h ⊢
  linarith

lemma window_subset (L m : ℕ) : window L m ⊆ Icc 1 m := by
  intro i hi; obtain ⟨ha,hb⟩ := mem_Ioc.mp hi; exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt ha,hb⟩

lemma near_of_window {a : Shape} {d : ℕ} (hd : 0 < d)
    (ha : a.mul d ⊆ window L m) : a.near L := by
  have hx := (mem_Ioc.mp (ha (mem_image_of_mem (d * ·)
    (show a.x ∈ a.verts by simp [Shape.verts,face])))).1
  have hw := (mem_Ioc.mp (ha (mem_image_of_mem (d * ·)
    (show a.w ∈ a.verts by simp [Shape.verts,face])))).2
  have h := (Nat.mul_le_mul_left L hw).trans_lt
    ((Nat.div_lt_iff_lt_mul (Nat.succ_pos L)).mp hx)
  unfold Shape.near
  apply Nat.le_of_mul_le_mul_left _ hd
  simpa only [Nat.succ_eq_add_one,mul_comm,mul_left_comm,mul_assoc] using h.le

/-- A shape test that contains every short monochromatic configuration, through height `n`. -/
def Covers (L k n : ℕ) (P : Shape → Prop) : Prop :=
  ∃ f : ℕ → Fin k, ∀ a : Shape, a.ok → a.near L → ∀ d : ℕ, 0 < d → d*a.w ≤ n →
    (∀ x ∈ a.verts, f (d*x) = f (d*a.x)) → P a

lemma big_cell (h : Covers L k n P) (hm : m ≤ n) :
    ∃ Y ⊆ Icc 1 m, m ≤ (L+1)*k*Y.card ∧ (∀ a, a.ok → SeenIn Y a → P a) := by
  obtain ⟨f,h⟩ := h
  let W := window L m
  let C : Fin k → Finset ℕ := fun j ↦ W.filter fun i ↦ f i = j
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin k)) (fun j ↦ #(C j))
    ⟨f 1,mem_univ _⟩
  have hC : C j ⊆ W := filter_subset ..
  have hW : #W ≤ k*#(C j) := by
    calc
      #W = ∑ i, #(C i) := card_eq_sum_card_fiberwise (t:=univ) (f:=f) (fun _ _ ↦ mem_univ _)
      _ ≤ ∑ _ : Fin k, #(C j) := sum_le_sum hj
      _ = _ := by simp
  refine ⟨C j,hC.trans (window_subset L m),?_,?_⟩
  · rw [mul_assoc]
    exact (window_card L m).trans (Nat.mul_le_mul_left _ hW)
  rintro a ha ⟨d,hd,hY⟩
  have hf : ∀ x ∈ a.verts, d*x ∈ C j := fun _ hx ↦ hY (mem_image_of_mem _ hx)
  refine h a ha (near_of_window hd (hY.trans hC)) d hd ?_ ?_
  · exact (mem_Ioc.mp (hC (hf _ (by simp [Shape.verts,face])))).2.trans hm
  intro x hx
  exact (mem_filter.mp (hf x hx)).2.trans
    (mem_filter.mp (hf _ (by simp [Shape.verts,face]))).2.symm

/-- A finite bound, simultaneously at all smaller scales. -/
theorem cover_bound (h : Covers L k n P) (hk : 0 < k) (hm : m ≤ n) {M : ℝ} (hM : 1 ≤ M)
    (hP : mass n P ≤ M) :
    (m:ℝ) ≤ 4 * (((L:ℝ)+1)*k)^2 * M * opt m := by
  obtain ⟨Y,hY,hc,hf⟩ := big_cell h hm
  let K := ((L:ℝ)+1)*k
  have hk' : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hk)
  have hp : 0 < K := by linarith
  have hm' : 0 < M := by linarith
  let t := 1 / (2*K*M)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    nlinarith [one_le_mul_of_one_le_of_one_le hk' hM]
  have hy : (m:ℝ) ≤ K*Y.card := by unfold K; exact_mod_cast hc
  have h₁ : (m:ℝ)/K*t - m*M*t^2 ≤ opt m := by
    refine le_trans ?_ ((orbit_alteration hm hY hf ht.le ht').trans (best_mono hY))
    exact sub_le_sub (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr
      (by rw [mul_comm]; exact hy)) ht.le) (by gcongr)
  change (m:ℝ) ≤ 4 * K^2 * M * opt m
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * K^2 * M by positivity)
  refine le_trans (le_of_eq ?_) h₂
  unfold t
  field_simp
  ring

/-- The statement at issue, expressed in terms of optimal subsets of roots. -/
def Positive := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ opt n

theorem positive_iff : Positive ↔ (∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)) := by
  simp_rw [← opt_iff]; rfl

/-- Negative implies divergent reciprocal height, uniformly in the coloring. -/
theorem force_mass (h : ¬Positive) (L k : ℕ) (hk : 0 < k) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Shape → Prop, Covers L k n P → B < mass n P := by
  let M := max 1 B
  have hM : 1 ≤ M := le_max_left ..
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let K := 4 * (((L:ℝ)+1)*k)^2 * M
  have hk' : 0 < K := by unfold K; positivity
  have hm : ∃ m : ℕ, K * opt m < m := by
    by_contra! hn
    exact h ⟨K⁻¹,by positivity,Eventually.of_forall fun m ↦
      (inv_mul_le_iff₀ hk').mpr (hn m)⟩
  obtain ⟨m,hm⟩ := hm
  filter_upwards [eventually_ge_atTop m] with n hn
  intro P hP
  by_contra! hq
  exact hm.not_ge (cover_bound hP hk hn hM (hq.trans (le_max_right ..)))

/-- A condition on ratios after mapping into a left-cancellative space. -/
def Cluster {G : Type*} (L : ℕ) (f : ℕ → G) (R : G → G → Prop) (a : Shape) :=
  a.near L ∧ ∀ x ∈ a.verts, R (f x) (f a.x)

lemma covers_cluster {G : Type*} [Mul G] {f : ℕ → G} {R : G → G → Prop}
    (hf : ∀ d x, 0 < d → 0 < x → f (d*x) = f d * f x)
    (hr : ∀ g x y, R (g*x) (g*y) → R x y) (c : G → Fin k)
    (hc : ∀ x y, c x = c y → R x y) (L n : ℕ) : Covers L k n (Cluster L f R) := by
  refine ⟨c ∘ f,?_⟩
  intro a ha hL d hd _ h
  refine ⟨hL,fun x hx ↦ hr (f d) _ _ ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ha.1
  have hpos : 0 < x := by
    simp [Shape.verts,face] at hx
    omega
  rw [← hf d x hd hpos,← hf d a.x hd h₁]
  exact hc _ _ (h x hx)

/-- In particular an affirmative solution follows from one completely multiplicative
coloring with bounded mass of monochromatic primitive shapes, in any finite group. -/
theorem of_finite_group {G : Type*} [Group G] [Fintype G] {f : ℕ → G}
    (hf : ∀ d x, 0 < d → 0 < x → f (d*x) = f d * f x)
    (L : ℕ) {B : ℝ} (h : ∀ n, mass n (Cluster L f Eq) ≤ B) : Positive := by
  by_contra hp
  obtain ⟨n,hn⟩ := (force_mass hp L _ (Fintype.card_pos (α:=G)) B).exists
  exact (h n).not_gt (hn _ (covers_cluster (R:=Eq) hf (fun _ _ _ h ↦ mul_left_cancel h)
    (Fintype.equivFin G) (fun _ _ h ↦ (Fintype.equivFin G).injective h) L n))

end
end CubeCount

/- A family of short-interval configurations, including the projective injectivity estimate. -/
namespace CubeCount.Param
open Finset
noncomputable section

variable {s t x y u v L : ℕ}

structure Input (s t x y : ℕ) : Prop where
  ht : 0 < t
  hst : t < s
  hy : 0 < y
  hxy : 36*s*y ≤ x

def core (s t x : ℕ) := (s^3+t^3)*x^2
def bend (s t y : ℕ) := 3*(s^3-t^3)*y^2
def swing (s x y : ℕ) := 6*s^3*x*y

def point (s t x y : ℕ) : Shape :=
  let m := core s t x
  let n := bend s t y
  let p := swing s x y
  let r := swing t x y
  ⟨t*(m-n-p), t*(m-n+p), s*(m+n-r), s*(m+n+r)⟩

lemma Input.hs (h : Input s t x y) : 0 < s := h.ht.trans h.hst
lemma Input.hx (h : Input s t x y) : 0 < x := by
  have hs := h.hs; have hy := h.hy
  exact lt_of_lt_of_le (by positivity) h.hxy

lemma Input.close (h : Input s t x y) :
    4*s*(bend s t y + swing s x y) ≤ core s t x := by
  have hs := h.hs
  have hyx := (Nat.le_mul_of_pos_left y (show 0 < 36*s by positivity)).trans h.hxy
  have b : bend s t y ≤ 3*s^3*(x*y) := by
    unfold bend; rw [sq]; gcongr; exact Nat.sub_le ..
  calc
    _ ≤ 4*s*(3*s^3*(x*y) + swing s x y) := by gcongr
    _ = 36*s*y*(s^3*x) := by unfold swing; ring
    _ ≤ x*(s^3*x) := Nat.mul_le_mul_right _ h.hxy
    _ = s^3*x^2 := by ring
    _ ≤ core s t x := by unfold core; gcongr; exact Nat.le_add_right ..

lemma Input.sides (h : Input s t x y) :
    bend s t y ≤ core s t x ∧ swing s x y ≤ core s t x - bend s t y ∧
    swing t x y ≤ core s t x + bend s t y := by
  have hs := h.hs
  have a := (Nat.le_mul_of_pos_left _ (show 0 < 4*s by positivity)).trans h.close
  have b : swing t x y ≤ swing s x y := by unfold swing; have := h.hst.le; gcongr
  omega

lemma Input.cube (h : Input s t x y) :
    (point s t x y).x^3 + (point s t x y).w^3 =
    (point s t x y).y^3 + (point s t x y).z^3 := by
  obtain ⟨a,b,c⟩ := h.sides
  simp only [point]
  zify [a,b,c]
  simp only [core,bend,swing,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_sub (Nat.pow_le_pow_left h.hst.le 3)]
  ring

lemma inequalities {m n p r : ℕ} (ht : 0 < t) (hs : t < s) (hm : 0 < m)
    (hp : 0 < p) (hr : 0 < r) (hrp : r ≤ p) (hb : 4*s*(n+p) ≤ m) :
    0 < t*(m-n-p) ∧ t*(m-n-p) < t*(m-n+p) ∧ t*(m-n+p) < s*(m+n-r) ∧
    s*(m+n-r) < s*(m+n+r) ∧ s*(m+n+r) ≤ (s+1)*m ∧
    ∀ L : ℕ, 4*L*s+2*L+1 ≤ 4*(L+1)*t → L*(s*(m+n+r)) ≤ (L+1)*(t*(m-n-p)) := by
  have h₁ := Nat.mul_le_mul_right (n+p) (show 4 ≤ 4*s by omega)
  have h₂ := Nat.mul_le_mul_right (n+p) hs.le
  have h₃ := Nat.mul_le_mul_left s (Nat.add_le_add_left hrp n)
  have h₄ := Nat.mul_le_mul_right m (show t+1 ≤ s from hs)
  have e : t*(m-n-p) + t*(n+p) = t*m := by rw [← mul_add]; congr 1; omega
  have e' : t*(m-n+p) + t*n = t*(m+p) := by rw [← mul_add]; congr 1; omega
  have e'' : s*(m+n-r) + s*r = s*(m+n) := by rw [← mul_add]; congr 1; omega
  refine ⟨Nat.mul_pos ht (by omega),Nat.mul_lt_mul_of_pos_left (by omega) ht,?_,
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega),?_,?_⟩
  · linarith [Nat.zero_le (t*n), Nat.zero_le (s*n)]
  · linarith
  intro L h
  have H := Nat.mul_le_mul_right m h
  have a : 4*t*(n+p) ≤ m := by linarith
  have b : 4*s*(n+r) ≤ m := by linarith
  linarith only [Nat.mul_le_mul_left (L+1) a, Nat.mul_le_mul_left L b,
    congrArg (fun x ↦ (L+1)*x) e,H]

lemma Input.good (h : Input s t x y) :
    let a := point s t x y
    Edge a.w a.x a.y a.z a.w ∧ a.y < a.z ∧ a.w ≤ (s+1)*core s t x ∧
    ∀ L, 4*L*s+2*L+1 ≤ 4*(L+1)*t → a.near L := by
  have hs := h.hs; have ht := h.ht; have hx := h.hx; have hy := h.hy
  have h' : swing t x y ≤ swing s x y := by unfold swing; have := h.hst.le; gcongr
  obtain ⟨a,b,c,d,e,f⟩ := inequalities ht h.hst (by unfold core; positivity)
    (by unfold swing; positivity) (by unfold swing; positivity) h' h.close
  exact ⟨⟨a,b,c.le,d,le_rfl,h.cube⟩,c,e,f⟩

lemma cross (h : Input s t x y) (h' : Input s t u v)
    (e : (point s t x y).x * (point s t u v).y =
      (point s t u v).x * (point s t x y).y) : x*v = u*y := by
  obtain ⟨a,b,_⟩ := h.sides
  obtain ⟨a',b',_⟩ := h'.sides
  simp only [point] at e
  zify [a,b,a',b'] at e
  simp only [core,bend,swing,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at e
  have hs := h.hs; have ht := h.ht; have hx := h.hx; have hu := h'.hx
  let k : ℤ := 12*(t:ℤ)^2*s^3 * ((s^3+(t:ℤ)^3)*x*u+3*↑(s^3-t^3:ℕ)*y*v)
  have hp : 0 < k := by unfold k; positivity
  have he : k*((x:ℤ)*v-u*y) = 0 := by unfold k; linear_combination e
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')

lemma cross_gcd (hx : 0 < x) (hu : 0 < u)
    (he : x*v = u*y) (hg : x.gcd y = u.gcd v) : x = u ∧ y = v := by
  have h : x * u.gcd v = u * x.gcd y := by
    rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,he,mul_comm x u]
  rw [hg] at h
  have hx' := Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ hu) h
  subst u
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left hx he).symm⟩

end
end CubeCount.Param

/- Primitive lifts, congruences, and the square content of an input pair. -/

namespace CubeCount.Param
open Finset
noncomputable section

/-- Normalized and unnormalized coordinates on one ray. -/
structure Lift (b a : Shape) (d : ℕ) : Prop where
  pos : 0 < d
  x : b.x = d*a.x
  y : b.y = d*a.y
  z : b.z = d*a.z
  w : b.w = d*a.w
  max : ∀ i, (∀ r ∈ b.verts, i ∣ r) → i ∣ d

lemma normalize (b : Shape) (h : Edge b.w b.x b.y b.z b.w) :
    ∃ a : Shape, a.ok ∧ ∃ d, Lift b a d := by
  rcases b with ⟨x,y,z,w⟩
  change Edge w x y z w at h
  obtain ⟨hx,hxy,hyz,hzw,hw,e⟩ := h
  let d := Nat.gcd x (Nat.gcd y (Nat.gcd z w))
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have he : Nat.gcd x (Nat.gcd y (Nat.gcd z w)) = d := rfl
  have dd : d ∣ Nat.gcd x (Nat.gcd y (Nat.gcd z w)) := dvd_refl _
  obtain ⟨ha,hb,hc,hf⟩ := (Nat.dvd_gcd_iff.mp dd).imp_right fun h ↦
    (Nat.dvd_gcd_iff.mp h).imp_right Nat.dvd_gcd_iff.mp
  obtain ⟨a,ea⟩ := ha; obtain ⟨b,eb⟩ := hb; obtain ⟨c,ec⟩ := hc; obtain ⟨f,ef⟩ := hf
  refine ⟨⟨a,b,c,f⟩,?_,d,hd,ea,eb,ec,ef,?_⟩
  case refine_2 =>
    intro r h
    simp [Shape.verts,face] at h
    exact Nat.dvd_gcd h.1 (Nat.dvd_gcd h.2.1 (Nat.dvd_gcd h.2.2.1 h.2.2.2))
  simp only [ea,eb,ec,ef] at he hx hxy hyz hzw e
  rw [mul_lt_mul_iff_right₀ hd] at hxy hzw
  rw [mul_le_mul_iff_right₀ hd] at hyz
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at he
  have hp := Nat.eq_of_mul_eq_mul_left hd (he.trans (mul_one _).symm)
  simp only [mul_pow, ← mul_add, mul_right_inj' (pow_ne_zero 3 hd.ne')] at e
  refine ⟨⟨Nat.pos_of_mul_pos_left hx,hxy,hyz,hzw,le_refl f,e⟩,?_⟩
  intro k hk
  simp [Shape.verts,face] at hk
  rw [← hp]
  exact Nat.dvd_gcd hk.1 (Nat.dvd_gcd hk.2.1 (Nat.dvd_gcd hk.2.2.1 hk.2.2.2))

variable {s t d x y M L : ℕ} {a b : Shape}

lemma Lift.each (h : Lift b a d) {i : ℕ} (hi : i ∈ a.verts) : d*i ∈ b.verts := by
  simp [Shape.verts,face] at hi
  simp [Shape.verts,face,h.x,h.y,h.z,h.w]
  rcases hi with rfl|rfl|rfl|rfl <;> simp

lemma Lift.square (h : Lift (point s t x y) a d) : (x.gcd y)^2 ∣ d := by
  let g := x.gcd y
  have h₁ : g ∣ x := Nat.gcd_dvd_left ..
  have h₂ : g ∣ y := Nat.gcd_dvd_right ..
  have c : g^2 ∣ core s t x := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₁ 2) _
  have e : g^2 ∣ bend s t y := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₂ 2) _
  have f : ∀ j, g^2 ∣ swing j x y := by
    intro j; rw [swing,mul_assoc,sq]; exact dvd_mul_of_dvd_right (mul_dvd_mul h₁ h₂) _
  apply h.max
  simp [point,Shape.verts,face]
  exact ⟨dvd_mul_of_dvd_right (Nat.dvd_sub (Nat.dvd_sub c e) (f s)) _,
    dvd_mul_of_dvd_right (dvd_add (Nat.dvd_sub c e) (f s)) _,
    dvd_mul_of_dvd_right (Nat.dvd_sub (dvd_add c e) (f t)) _,
    dvd_mul_of_dvd_right (dvd_add (dvd_add c e) (f t)) _⟩

lemma erase {x y z : ℕ} (h : x ≡ z [MOD M]) (h' : y ≡ 0 [MOD M]) (hle : y ≤ x) :
    x-y ≡ z [MOD M] := by
  apply h'.add_right_cancel
  rwa [Nat.sub_add_cancel hle,Nat.add_zero]

lemma point_mod (h : Input s t x y)
    (hs : s ≡ 1 [MOD M]) (ht : t ≡ 1 [MOD M])
    (hx : x ≡ 1 [MOD M]) (hy : y ≡ 0 [MOD M]) :
    ∀ i ∈ (point s t x y).verts, i ≡ 2 [MOD M] := by
  have c : core s t x ≡ 2 [MOD M] := by
    simpa [core] using ((hs.pow 3).add (ht.pow 3)).mul (hx.pow 2)
  have e : bend s t y ≡ 0 [MOD M] := by
    simpa [bend] using (hy.pow 2).mul_left (3*(s^3-t^3))
  have f : ∀ j, swing j x y ≡ 0 [MOD M] := by
    intro j; simpa [swing] using hy.mul_left (6*j^3*x)
  obtain ⟨a,b,c'⟩ := h.sides
  simp [Shape.verts,point,face]
  exact ⟨ht.mul (erase (erase c e a) (f s) b),ht.mul ((erase c e a).add (f s)),
    hs.mul (erase (c.add e) (f t) c'),hs.mul ((c.add e).add (f t))⟩

def Candidate (L M : ℕ) (a : Shape) : Prop := a.near L ∧ a.y < a.z ∧
    ∃ e, 0 < e ∧ ∀ x ∈ a.verts, e*x ≡ 1 [MOD M]

lemma Lift.candidate (h : Lift b a d) (hc : b.near L) (hy : b.y < b.z)
    (hm : ∀ i ∈ b.verts, i ≡ 2 [MOD 2*M]) : Candidate L M a := by
  have h2 : 2 ∣ d := h.max 2 fun r hr ↦ ((hm r hr).dvd_iff (dvd_mul_right 2 M)).mpr (dvd_refl _)
  have hd := h.pos
  refine ⟨?_,?_,?_⟩
  · unfold Shape.near at hc ⊢
    rw [h.x,h.w,mul_left_comm L,mul_left_comm (L+1)] at hc
    exact Nat.le_of_mul_le_mul_left hc hd
  · rw [h.y,h.z] at hy
    exact Nat.lt_of_mul_lt_mul_left hy
  obtain ⟨e,rfl⟩ := h2
  refine ⟨e,Nat.pos_of_mul_pos_left hd,fun i hi ↦ ?_⟩
  have he := hm _ (h.each hi)
  rw [mul_assoc] at he
  exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (by simpa using he)

end
end CubeCount.Param

/- Weighted counting: unbounded reciprocal height even with archimedean and congruence restrictions. -/
namespace CubeCount.Param
open Finset Filter
open scoped Classical
noncomputable section

abbrev Pair := Σ _ : ℕ, ℕ

def triangle (n : ℕ) : Finset Pair := (Icc 1 n).sigma (Icc 1)

lemma log_lower (n : ℕ) : Real.log ((n:ℝ)+1) ≤ ∑ p ∈ triangle n, 1/(p.1:ℝ)^2 := by
  have h := log_add_one_le_harmonic n
  push_cast at h
  refine h.trans ?_
  rw [harmonic_eq_sum_Icc, triangle,sum_sigma]
  push_cast
  refine sum_le_sum fun i hi ↦ ?_
  have hp : 0 < i := (mem_Icc.mp hi).1
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp
  exact le_rfl

def zeta2 : ℝ := ∑' i : ℕ, 1/(i:ℝ)^2

lemma zeta_bound (D : Finset ℕ) : ∑ i ∈ D, 1/(i:ℝ)^2 ≤ zeta2 :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum D (fun _ _ ↦ by positivity)

lemma compare {P : Shape → Prop} {n m B : ℕ}
    (f : Pair → Shape × ℕ) (hf : Set.InjOn f ↑(triangle n))
    (h : ∀ p ∈ triangle n, (f p).1 ∈ shapes m P ∧ 0 < (f p).2 ∧
      (f p).2^2 * (f p).1.w ≤ B*p.1^2) :
    Real.log ((n:ℝ)+1) ≤ B*zeta2 * mass m P := by
  let D := (triangle n).image fun p ↦ (f p).2
  let W : Shape × ℕ → ℝ := fun a ↦ B * (1/(a.1.w:ℝ)) * (1/(a.2:ℝ)^2)
  have hsub : (triangle n).image f ⊆ (shapes m P) ×ˢ D := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨(h p hp).1,mem_image_of_mem _ hp⟩
  calc
    Real.log ((n:ℝ)+1) ≤ ∑ p ∈ triangle n, 1/(p.1:ℝ)^2 := log_lower n
    _ ≤ ∑ p ∈ (triangle n).image f, W p := by
      rw [sum_image hf]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨ha,hd,he⟩ := h p hp
      have hi : 0 < p.1 := (mem_Icc.mp (mem_sigma.mp hp).1).1
      have hw : 0 < (f p).1.w := by
        obtain ⟨hi,hj,hk,hl,_⟩ := (mem_shapes.mp ha).1.1
        exact ((hi.trans hj).trans_le hk).trans hl
      unfold W
      field_simp
      norm_cast
      nlinarith
    _ ≤ ∑ p ∈ (shapes m P) ×ˢ D, W p :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold W; positivity)
    _ ≤ _ := by
      rw [sum_product,mass,mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      simp only [W, ← mul_sum]
      rw [mul_right_comm (B:ℝ) zeta2]
      exact mul_le_mul_of_nonneg_left (zeta_bound D) (by positivity)

lemma growth {P : Shape → Prop} {B : ℕ} (f : Pair → Shape × ℕ)
    (hf : ∀ n, Set.InjOn f ↑(triangle n))
    (h : ∀ p : Pair, 1 ≤ p.2 → p.2 ≤ p.1 → (f p).1.ok ∧ P (f p).1 ∧
      0 < (f p).2 ∧ (f p).2^2 * (f p).1.w ≤ B*p.1^2) :
    Tendsto (fun n ↦ mass n P) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨n, hn, hn'⟩ := ((hh.eventually (eventually_gt_atTop (B*zeta2*C))).and
    (eventually_gt_atTop 0)).exists
  have hl := Real.log_le_log (by positivity : 0 < (n:ℝ)) (le_add_of_nonneg_right zero_le_one)
  filter_upwards [eventually_ge_atTop (B*n^2)] with m hm
  have h₀ : 0 ≤ zeta2 := by unfold zeta2; exact tsum_nonneg fun _ ↦ by positivity
  by_contra! he
  refine (not_le_of_gt (lt_of_lt_of_le hn hl)) (le_trans (compare f (hf n) ?_)
    (mul_le_mul_of_nonneg_left he.le (by positivity)))
  intro p hp
  obtain ⟨ha,hb⟩ := mem_sigma.mp hp
  obtain ⟨hok,hP,hd,hw⟩ := h p (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
  have hi := (mem_Icc.mp ha).2
  refine ⟨mem_shapes.mpr ⟨hok,?_,hP⟩,hd,hw⟩
  exact (Nat.le_mul_of_pos_left _ (sq_pos_of_pos hd)).trans (hw.trans
    ((Nat.mul_le_mul_left B (Nat.pow_le_pow_left hi 2)).trans hm))

def reduce (b : Shape) : Shape :=
  if h : Edge b.w b.x b.y b.z b.w then (normalize b h).choose else b

lemma reduce_spec (b : Shape) (h : Edge b.w b.x b.y b.z b.w) :
    (reduce b).ok ∧ ∃ d, Lift b (reduce b) d := by
  rw [reduce,dif_pos h]; exact (normalize b h).choose_spec

def label (s t x y : ℕ) := (reduce (point s t x y),x.gcd y)

lemma label_inj {s t x y u v : ℕ} (h : Input s t x y) (h' : Input s t u v)
    (he : label s t x y = label s t u v) : x=u ∧ y=v := by
  obtain ⟨d,hd⟩ := (reduce_spec _ h.good.1).2
  obtain ⟨e,he'⟩ := (reduce_spec _ h'.good.1).2
  simp only [label,Prod.mk.injEq] at he
  refine cross_gcd h.hx h'.hx (cross h h' ?_) he.2
  rw [hd.x,hd.y,he'.x,he'.y,he.1]
  ring

/-- The mass of primitive four-element configurations of relative width at most `1/L`,
all admitting a dilation into `1 mod M`, grows without bound. -/
theorem local_divergence (L : ℕ) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun n ↦ mass n (Candidate L M)) atTop atTop := by
  let t := 1+2*M*(2*(L+1))
  let s := t+2*M
  let X := fun i : ℕ ↦ 1+2*M*(36*s*i)
  let Y := fun i : ℕ ↦ 2*M*i
  have ht : 0 < t := by unfold t; positivity
  have hs : t < s := by unfold s; omega
  have hi : ∀ p : Pair, 1 ≤ p.2 → p.2 ≤ p.1 → Input s t (X p.1) (Y p.2) := by
    intro p hp hp'
    refine ⟨ht,hs,by unfold Y; positivity,?_⟩
    unfold Y X
    calc
      _ = 2*M*(36*s*p.2) := by ring
      _ ≤ 2*M*(36*s*p.1) := by gcongr
      _ ≤ _ := Nat.le_add_left ..
  let B := (s+1)*(s^3+t^3)*(1+2*M*(36*s))^2
  refine growth (B:=B) (fun p ↦ label s t (X p.1) (Y p.2)) ?_ ?_
  · intro n p hp q hq he
    have a := mem_Icc.mp (mem_sigma.mp hp).2
    have b := mem_Icc.mp (mem_sigma.mp hq).2
    obtain ⟨h₁,h₂⟩ := label_inj (hi _ a.1 a.2) (hi _ b.1 b.2) he
    have hp' : 0 < 2*M*(36*s) := by positivity
    have e₁ : p.1=q.1 := by
      apply Nat.eq_of_mul_eq_mul_left hp'
      simpa only [X, Nat.add_right_inj, mul_assoc] using h₁
    have e₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*M) h₂
    exact Sigma.ext e₁ (heq_of_eq e₂)
  intro p hp hp'
  have h := hi p hp hp'
  obtain ⟨hok,d,hd⟩ := reduce_spec _ h.good.1
  refine ⟨hok,hd.candidate (h.good.2.2.2 L ?_) h.good.2.1 ?_,Nat.gcd_pos_of_pos_left _ h.hx,?_⟩
  · unfold s t; nlinarith
  · apply point_mod h
    · rw [show s = 1 + 2*M*(2*(L+1)+1) by unfold s t; ring,Nat.add_modulus_mul_modEq_iff]
    · rw [Nat.add_modulus_mul_modEq_iff]
    · rw [Nat.add_modulus_mul_modEq_iff]
    · exact (dvd_mul_right _ _).modEq_zero_nat
  have hb : X p.1 ≤ (1+2*M*(36*s))*p.1 := by
    unfold X; nlinarith
  have hd' := Nat.le_of_dvd hd.pos hd.square
  calc
    _ ≤ d * (reduce (point s t (X p.1) (Y p.2))).w := Nat.mul_le_mul_right _ hd'
    _ = _ := hd.w.symm
    _ ≤ _ := h.good.2.2.1
    _ ≤ (s+1)*((s^3+t^3)*((1+2*M*(36*s))*p.1)^2) := by unfold core; gcongr
    _ = B*p.1^2 := by unfold B; ring

end
end CubeCount.Param
