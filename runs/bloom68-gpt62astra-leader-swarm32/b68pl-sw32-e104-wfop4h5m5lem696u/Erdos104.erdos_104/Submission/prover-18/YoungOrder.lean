import FormalConjecturesUtil

/-! # Finite order-stability for partial three-way matchings

The one-dimensional order argument uses a fractional quantile at the tie.
It neither assumes uniform label weights nor completes a partial graph.
-/

noncomputable section
open Finset
namespace Erdos104.YoungOrder

variable {X Y Z R : Type*}

structure Law (X : Type*) where
  S : Finset X
  w : X → ℝ
  nonneg : ∀ x∈S, 0 ≤ w x
  total : ∑ x∈S, w x = 1

namespace Law
variable (a : Law X)

def avg (u : X → ℝ) := ∑ x∈a.S, a.w x * u x

lemma nonempty : a.S.Nonempty := by
  by_contra h; have he := a.total; simp [not_nonempty_iff_eq_empty.mp h] at he

lemma le_one (x : X) (hx : x∈a.S) : a.w x ≤ 1 := a.total ▸ single_le_sum a.nonneg hx

lemma avg_sub (u v : X → ℝ) : a.avg (fun x => u x-v x)=a.avg u-a.avg v := by
  simp [avg,mul_sub,sum_sub_distrib]
lemma avg_add (u v : X → ℝ) : a.avg (fun x => u x+v x)=a.avg u+a.avg v := by
  simp [avg,mul_add,sum_add_distrib]
@[simp] lemma avg_one : a.avg (fun _ => 1)=1 := by simp [avg,a.total]

def prod (b : Law Y) : Law (X×Y) where
  S := a.S ×ˢ b.S
  w := fun p => a.w p.1 * b.w p.2
  nonneg := fun _ hp => mul_nonneg (a.nonneg _ (mem_product.mp hp).1) (b.nonneg _ (mem_product.mp hp).2)
  total := by rw [sum_product]; simp_rw [← mul_sum,b.total,mul_one]; exact a.total

lemma avg_prod (b : Law Y) (f : X→ℝ) (h : Y→ℝ) :
    (a.prod b).avg (fun p => f p.1 * h p.2) = a.avg f * b.avg h := by
  unfold avg; simp only [prod,sum_product,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl
  intro i _; apply sum_congr rfl; intros; ring

/-- A bounded test lost only on missing pairs costs at most the missing mass. -/
lemma compare (M : Finset R) (x : R→X) (hinj : Set.InjOn x ↑M) (hm : ∀e∈M,x e∈a.S)
    (v : X→ℝ) (hv : ∀ i∈a.S, |v i|≤1) :
    |a.avg v - ∑ e∈M, a.w (x e)*v (x e)| ≤ 1-∑ e∈M,a.w (x e) := by
  classical
  have hs : M.image x ⊆ a.S := image_subset_iff.mpr hm
  unfold avg; rw [← sum_image (f:=a.w) hinj,← sum_image (f:=fun i => a.w i*v i) hinj,
    ← a.total,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs]
  apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum
  intro i hi; have hi' := (mem_sdiff.mp hi).1
  rw [abs_mul,abs_of_nonneg (a.nonneg i hi')]
  exact mul_le_of_le_one_right (a.nonneg i hi') (hv i hi')

/-- A missing single atom costs its whole mass. -/
lemma missing (M : Finset R) (x : R→X) (hi : Set.InjOn x ↑M) (hm : ∀e∈M,x e∈a.S)
    (v : X) (hv : v∈a.S) (hn : ∀e∈M, x e≠v) : a.w v ≤ 1-∑ e∈M,a.w (x e) := by
  classical
  have hs : M.image x ⊆ a.S := image_subset_iff.mpr hm
  have h : v∈a.S \ M.image x := mem_sdiff.mpr ⟨hv,fun he => by obtain ⟨e,her,hev⟩ := mem_image.mp he; exact hn e her hev⟩
  rw [← a.total,← sum_image (f:=a.w) hi,← sum_sdiff_eq_sub hs]
  exact single_le_sum (fun i hi' => a.nonneg i (mem_sdiff.mp hi').1) h

lemma restrict_sum_le (M : Finset R) (x : R→X) (hi : Set.InjOn x ↑M) (hm : ∀e∈M,x e∈a.S) :
    ∑ e∈M, a.w (x e) ≤ 1 := by
  classical
  rw [← a.total,← sum_image (f:=a.w) hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun i hi _ => a.nonneg i hi)

section Cut
variable [LinearOrder X]

def below (t : X) := ∑ i∈a.S.filter (· < t), a.w i

def upto (t : X) := ∑ i∈a.S.filter (· ≤ t), a.w i

lemma upto_eq (t : X) (ht : t∈a.S) : a.upto t = a.below t + a.w t := by
  classical
  have h : a.S.filter (· ≤ t) = insert t (a.S.filter (· < t)) := by
    ext i; simp only [mem_filter,mem_insert]; constructor
    · rintro ⟨hi,hv⟩; rcases hv.eq_or_lt with rfl|h; exact Or.inl rfl; exact Or.inr ⟨hi,h⟩
    · rintro (rfl|⟨hi,hh⟩); exact ⟨ht,le_rfl⟩; exact ⟨hi,hh.le⟩
  simp [upto,below,h,add_comm]

/-- Strict/inclusive quantile bracketing, valid at ties and support endpoints. -/
theorem quantile {v : ℝ} (hv : 0<v) (h1 : v≤1) :
    ∃ t∈a.S, a.below t < v ∧ v ≤ a.upto t := by
  classical
  let G := a.S.filter (fun x => v ≤ a.upto x)
  have hne : G.Nonempty := by
    let m := a.S.max' a.nonempty
    refine ⟨m,mem_filter.mpr ⟨max'_mem ..,?_⟩⟩
    have h : a.S.filter (· ≤ m) = a.S := filter_true_of_mem fun i hi => le_max' a.S i hi
    simpa [upto,h,a.total] using h1
  let m := G.min' hne
  have hm : m∈G := min'_mem G hne
  refine ⟨m,(mem_filter.mp hm).1,?_,(mem_filter.mp hm).2⟩
  let L := a.S.filter (· < m)
  by_cases h : L.Nonempty
  · let k := L.max' h
    have hk : k∈L := max'_mem L h
    have hu : a.S.filter (· ≤ k)=L := by
      ext i; constructor
      · intro hi; obtain ⟨hh,hi⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hh,hi.trans_lt (mem_filter.mp hk).2⟩
      · intro hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,le_max' L i hi⟩
    by_contra! hv'
    have hkg : k∈G := mem_filter.mpr ⟨(mem_filter.mp hk).1,by change v ≤ ∑ x∈a.S.filter (· ≤ k), a.w x; rw [hu]; exact hv'⟩
    exact ((mem_filter.mp hk).2.not_ge) (min'_le G k hkg)
  · have he := not_nonempty_iff_eq_empty.mp h; change ∑ i ∈ L, a.w i < _; simp [he,hv]

def test (t : X) (θ : ℝ) (i : X) := if i<t then 1 else if i=t then θ else 0
lemma test_range {t : X} {θ : ℝ} (hθ : 0≤θ) (h1 : θ≤1) (i : X) :
    0≤test t θ i ∧ test t θ i≤1 := by unfold test; split_ifs <;> simp [hθ,h1]

/-- A (weakly) initial segment of any prescribed mass, with at most one fractional value. -/
theorem threshold {v : ℝ} (hv : 0<v) (h1 : v≤1) :
    ∃ t∈a.S, ∃ θ : ℝ, 0≤θ ∧ θ≤1 ∧ a.avg (test t θ)=v := by
  obtain ⟨t,ht,hb,hu⟩ := a.quantile hv h1
  rw [a.upto_eq _ ht] at hu
  have hp : 0<a.w t := by linarith
  refine ⟨t,ht,(v-a.below t)/a.w t,by positivity,(div_le_one hp).mpr (by linarith),?_⟩
  calc
    _ = ∑ i∈a.S, ((if i<t then a.w i else 0) + if i=t then (v-a.below t)/a.w t*a.w i else 0) := by
      apply sum_congr rfl; intro i _; unfold test; split_ifs <;> simp_all [mul_comm]
    _ = a.below t + ((v-a.below t)/a.w t)*a.w t := by rw [sum_add_distrib]; simp [below,sum_filter,ht]
    _ = _ := by rw [div_mul_cancel₀ _ hp.ne']; ring
end Cut
end Law


/-- One position list, with injective pair projections. In applications the pair
roster is the set of distinct occupied positions, not the center multiset. -/
structure Frame (X Y Z R : Type*) where
  a : Law X
  b : Law Y
  c : Law Z
  S : Finset R
  x : R → X
  y : R → Y
  z : R → Z
  xmem : ∀ r∈S, x r∈a.S
  ymem : ∀ r∈S, y r∈b.S
  zmem : ∀ r∈S, z r∈c.S
  ij : Set.InjOn (fun r => (x r, y r)) ↑S
  ik : Set.InjOn (fun r => (x r, z r)) ↑S
  jk : Set.InjOn (fun r => (y r, z r)) ↑S

namespace Frame
variable (F : Frame X Y Z R)

def μ (e : R) := F.a.w (F.x e)*F.b.w (F.y e)
def ν (e : R) := F.a.w (F.x e)*F.c.w (F.z e)
def ξ (e : R) := F.b.w (F.y e)*F.c.w (F.z e)

def swap : Frame Y X Z R where
  a := F.b; b := F.a; c := F.c; S := F.S; x := F.y; y := F.x; z := F.z
  xmem := F.ymem; ymem := F.xmem; zmem := F.zmem; ik := F.jk; jk := F.ik
  ij := fun _ h1 _ h2 e => F.ij h1 h2 (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)

def Ordered [LT X] [LT Y] := ∀ e∈F.S,∀ r∈F.S, F.z e=F.z r → (F.x e<F.x r ↔ F.y e<F.y r)

lemma ordered_swap [LT X] [LT Y] (h : F.Ordered) : F.swap.Ordered :=
  fun e he r hr hh => (h e he r hr hh).symm

/-- Symmetrized sum of the projection deficiencies and the total variations. -/
def err := (1-∑ e∈F.S,F.μ e)+(1-∑ e∈F.S,F.ν e)+(1-∑ e∈F.S,F.ξ e)+
    (∑ e∈F.S, |F.μ e-F.ν e|)+(∑ e∈F.S, |F.ν e-F.ξ e|)+(∑ e∈F.S, |F.ξ e-F.μ e|)

lemma err_swap : F.swap.err = F.err := by
  simp only [err,swap,μ,ν,ξ]; simp_rw [mul_comm (F.b.w _) (F.a.w _),
    abs_sub_comm (F.a.w _*F.b.w _) (F.b.w _*F.c.w _), abs_sub_comm (F.b.w _*F.c.w _) (F.a.w _*F.c.w _),
    abs_sub_comm (F.a.w _*F.c.w _) (F.a.w _*F.b.w _)]; ring

private lemma tvTest (S : Finset R) (a b v : R→ℝ) (hv : ∀r∈S, |v r|≤1) :
    |(∑ r∈S,a r*v r)-(∑ r∈S,b r*v r)| ≤ ∑ r∈S,|a r-b r| := by
  simp_rw [← sum_sub_distrib,← sub_mul]; apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro r hr; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv _ hr)

section Mono
variable [LinearOrder X] [LinearOrder Y]

def cut (t i : X) : ℝ := if i≤t then 1 else 0

private lemma cut_range (t i : X) : 0≤cut t i ∧ cut t i≤1 := by unfold cut; split_ifs <;> norm_num

private lemma sign_on_fibers (h : F.Ordered) (t : X) (u : Y) {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1) :
    ∃ σ : Z→ℝ, (∀ z, |σ z|≤1) ∧ ∀ e∈F.S,
    |cut t (F.x e)-Law.test u θ (F.y e)| = σ (F.z e)*(cut t (F.x e)-Law.test u θ (F.y e)) := by
  classical
  let d (r : R) := cut t (F.x r)-Law.test u θ (F.y r)
  let P (z : Z) := ∀r∈F.S, F.z r=z → d r≤0
  refine ⟨fun z => if P z then -1 else 1,fun z => by dsimp only; split_ifs <;> norm_num,?_⟩
  intro e he; change |d e|=(if P (F.z e) then -1 else 1)*d e
  by_cases hp : P (F.z e)
  · rw [if_pos hp,abs_of_nonpos (hp e he rfl)]; ring
  · rw [if_neg hp,one_mul,abs_of_nonneg]; by_contra! hne
    change ¬∀r∈F.S,F.z r=F.z e → d r≤0 at hp; push Not at hp
    obtain ⟨r,hr,hre,hr0⟩ := hp
    have hx : F.x r≤t ∧ t<F.x e := by
      dsimp [d,cut] at hr0 hne
      have h1 := Law.test_range hθ hθ1 (t:=u) (F.y r); have h2 := Law.test_range hθ hθ1 (t:=u) (F.y e)
      constructor
      · by_contra hbad; simp only [if_neg hbad] at hr0; linarith [h1.1]
      · by_contra! hbad; simp only [if_pos hbad] at hne; linarith [h2.2]
    have hy := (h r hr e he hre).mp (hx.1.trans_lt hx.2)
    simp only [d,cut,if_pos hx.1,if_neg (not_le_of_gt hx.2),Law.test] at hr0 hne
    split_ifs at hr0 hne <;> first | order | linarith

private theorem cut_bound (h : F.Ordered) (t : X) (u : Y) {θ p : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (hp : F.a.avg (cut t) = p) (hq : F.b.avg (Law.test u θ) = p) : 2*p*(1-p) ≤ F.err := by
  classical
  let U := cut t; let V := Law.test u θ
  have hU (x : X) := cut_range t x
  have hV (y : Y) := Law.test_range (t:=u) hθ hθ1 y
  let D (s : X×Y) := |U s.1 - V s.2|
  have hD (s : X×Y) : |D s|≤1 := by
    dsimp only [D,U,V]; rw [abs_abs,abs_sub_le_iff]; constructor <;> linarith [(hU s.1).1,(hU s.1).2,(hV s.2).1,(hV s.2).2]
  obtain ⟨σ,hσ,hS⟩ := F.sign_on_fibers h t u hθ hθ1
  let G (s : X×Z) := U s.1 * σ s.2
  let H (s : Y×Z) := V s.1 * σ s.2
  have hG (s : X×Z) : |G s|≤1 := by
    dsimp only [G]; rw [abs_mul,abs_of_nonneg (hU _).1]; exact mul_le_one₀ (hU _).2 (abs_nonneg _) (hσ _)
  have hH (s : Y×Z) : |H s|≤1 := by
    dsimp only [H]; rw [abs_mul,abs_of_nonneg (hV _).1]; exact mul_le_one₀ (hV _).2 (abs_nonneg _) (hσ _)
  have hmatch : (F.a.prod F.c).avg G = (F.b.prod F.c).avg H := by
    rw [show (F.a.prod F.c).avg G = F.a.avg U*F.c.avg σ from F.a.avg_prod _ _ _,
        show (F.b.prod F.c).avg H = F.b.avg V*F.c.avg σ from F.b.avg_prod _ _ _,hp,hq]
  have dμ := (F.a.prod F.b).compare F.S (fun e => (F.x e,F.y e)) F.ij
    (fun e he => mem_product.mpr ⟨F.xmem e he,F.ymem e he⟩) D (fun s _ => hD s)
  have dν := (F.a.prod F.c).compare F.S (fun e => (F.x e,F.z e)) F.ik
    (fun e he => mem_product.mpr ⟨F.xmem e he,F.zmem e he⟩) G (fun s _ => hG s)
  have dξ := (F.b.prod F.c).compare F.S (fun e => (F.y e,F.z e)) F.jk
    (fun e he => mem_product.mpr ⟨F.ymem e he,F.zmem e he⟩) H (fun s _ => hH s)
  let dd (e:R) := D (F.x e,F.y e); let gg (e:R) := G (F.x e,F.z e); let hh (e:R) := H (F.y e,F.z e)
  change |_-∑ e∈F.S,F.μ e * dd e| ≤ 1-∑ e∈F.S,F.μ e at dμ
  change |_-∑ e∈F.S,F.ν e * gg e| ≤ 1-∑ e∈F.S,F.ν e at dν
  change |_-∑ e∈F.S,F.ξ e * hh e| ≤ 1-∑ e∈F.S,F.ξ e at dξ
  have tv₁ := tvTest F.S F.μ F.ν dd (fun e _ => hD _)
  have tv₂ := tvTest F.S F.ν F.ξ hh (fun e _ => hH _)
  have ddmap : (∑ e∈F.S,F.ν e*dd e)=(∑ e∈F.S,F.ν e*gg e)-(∑ e∈F.S,F.ν e*hh e) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro e he
    dsimp only [dd,D,gg,G,hh,H,U,V]; rw [hS e he]; ring
  have bern : (F.a.prod F.b).avg D = 2*p*(1-p) := by
    have eqD : D = fun s => U s.1 * (1-V s.2)+(1-U s.1)*V s.2 := by
      funext s; dsimp only [D,U,cut]; split_ifs
      · rw [abs_of_nonneg (by exact sub_nonneg.mpr (hV _).2)]; ring
      · rw [zero_sub,abs_neg,abs_of_nonneg (hV _).1]; ring
    rw [eqD,Law.avg_add,F.a.avg_prod F.b U (fun y => 1-V y),F.a.avg_prod F.b (fun x => 1-U x) V,
      F.a.avg_sub (fun _ => 1) U,F.b.avg_sub (fun _ => 1) V,Law.avg_one,Law.avg_one,hp,hq]; ring
  rw [bern] at dμ
  have rest : 0≤∑ e∈F.S, |F.ξ e-F.μ e| := sum_nonneg fun _ _ => abs_nonneg _
  unfold err
  linarith [ (abs_sub_le_iff.mp dμ).1,(abs_sub_le_iff.mp dν).2,(abs_sub_le_iff.mp dξ).1,
    (abs_sub_le_iff.mp tv₁).1,(abs_sub_le_iff.mp tv₂).2 ]
theorem heavy_left (hf : F.Ordered) {η : ℝ} (hη : 0<η) (hη1 : η≤1) (herr : F.err < η^2/2) :
    ∃ x∈F.a.S, 1-η < F.a.w x := by
  classical
  by_contra! hsmall
  obtain ⟨t,ht,hlt,hlo⟩ := F.a.quantile (v:=η/2) (by linarith) (by linarith)
  let p := F.a.upto t
  have hp1 : p≤1-η/2 := by dsimp [p]; rw [F.a.upto_eq t ht]; linarith [hsmall _ ht]
  change η/2≤p at hlo
  have hp0 : 0<p := by linarith
  obtain ⟨u,_,θ,hθ,hθ',hg⟩ := F.b.threshold hp0 (le_trans hp1 (by linarith))
  have hcut : F.a.avg (cut t)=p := by simp [Law.avg,cut,p,Law.upto,sum_filter,mul_ite]
  have hbd := F.cut_bound hf t u hθ hθ' hcut hg
  nlinarith [mul_le_mul hlo (show η/2≤1-p by linarith) (show 0≤η/2 by linarith) hp0.le]

/-- The two modal atoms occur at the same occupied position, with near-full
*product* weight. The third class/actual child transfer can then reuse `YoungOverlap`. -/
theorem heavy_pair (hf : F.Ordered) {η : ℝ} (hη : 0<η) (hη1 : η≤1/4) (herr : F.err < η^2/2) :
    ∃ e∈F.S, 1-2*η < F.μ e := by
  obtain ⟨i,hi,hi'⟩ := F.heavy_left hf hη (by linarith) herr
  obtain ⟨j,hj,hj'⟩ := F.swap.heavy_left (F.ordered_swap hf) hη (by linarith) (F.err_swap ▸ herr)
  change j∈F.b.S at hj; change 1-η < F.b.w j at hj'
  have hu : 1-2*η < F.a.w i * F.b.w j := by
    nlinarith [mul_le_mul (show 1-η≤F.a.w i by linarith) (le_of_lt hj') (show 0≤1-η by linarith) (F.a.nonneg _ hi),sq_pos_of_pos hη]
  suffices h : ∃ e∈F.S, (F.x e,F.y e)=(i,j) by
    obtain ⟨e,he,h⟩ := h; exact ⟨e,he,by simpa [μ,(Prod.mk.inj h).1,(Prod.mk.inj h).2] using hu⟩
  by_contra! ham
  have hmiss := (F.a.prod F.b).missing F.S _ F.ij (fun e he => mem_product.mpr ⟨F.xmem e he,F.ymem e he⟩)
    (i,j) (mem_product.mpr ⟨hi,hj⟩) ham
  change F.a.w i * F.b.w j ≤ 1-∑ e∈F.S,F.μ e at hmiss
  have h1 : ∑ e∈F.S,F.ν e ≤ 1 := (F.a.prod F.c).restrict_sum_le F.S _ F.ik
    (fun e he => mem_product.mpr ⟨F.xmem e he,F.zmem e he⟩)
  have h2 : ∑ e∈F.S,F.ξ e ≤ 1 := (F.b.prod F.c).restrict_sum_le F.S _ F.jk
    (fun e he => mem_product.mpr ⟨F.ymem e he,F.zmem e he⟩)
  have h3 : 0≤∑ e∈F.S,|F.μ e-F.ν e| := sum_nonneg fun _ _ => abs_nonneg _
  have h4 : 0≤∑ e∈F.S,|F.ν e-F.ξ e| := sum_nonneg fun _ _ => abs_nonneg _
  have h5 : 0≤∑ e∈F.S,|F.ξ e-F.μ e| := sum_nonneg fun _ _ => abs_nonneg _
  unfold err at herr; nlinarith [mul_le_mul_of_nonneg_right hη1 hη.le]

end Mono
end Frame
end Erdos104.YoungOrder
