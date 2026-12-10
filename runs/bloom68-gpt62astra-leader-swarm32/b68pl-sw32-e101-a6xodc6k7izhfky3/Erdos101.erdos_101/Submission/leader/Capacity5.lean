import Submission.PacketGap5

/-! A finite complementary-pair capacity criterion for complex incidence packets. -/
namespace Erdos101.Capacity
noncomputable section
open Finset
open scoped Classical BigOperators
open Erdos101.PacketGap

variable {A : Type*}

def mean (U : Finset A) (f : A → ℝ) := (∑ x ∈ U, f x) / (U.card : ℝ)
lemma mean_mono (U : Finset A) {f g : A → ℝ} (h : ∀ x ∈ U, f x ≤ g x) : mean U f ≤ mean U g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)
@[simp] lemma mean_const {U : Finset A} (h : U.Nonempty) (a : ℝ) : mean U (fun _ => a) = a := by simp [mean,h.card_ne_zero]
lemma mean_abs {U : Finset A} (f : A → ℝ) : |mean U f| ≤ mean U (fun x => |f x|) := by
  simp only [mean, abs_div, Nat.abs_cast]; exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
lemma mean_bound {U : Finset A} (hu : U.Nonempty) {f : A → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) : |mean U f| ≤ M :=
  (mean_abs f).trans ((mean_mono U fun x _ => hf x).trans_eq (mean_const hu M))
lemma mean_sub (U : Finset A) (f g : A → ℝ) : mean U (fun x => f x-g x)=mean U f-mean U g := by simp [mean,sum_sub_distrib,sub_div]

lemma mean_product {B : Type*} (U : Finset A) (V : Finset B) (f : A → ℝ) (g : B → ℝ) :
    mean (U ×ˢ V) (fun xy => f xy.1*g xy.2) = mean U f * mean V g := by
  simp only [mean, sum_product,card_product,Nat.cast_mul,←mul_sum,←sum_mul,div_mul_div_comm]
lemma mean_cs {U : Finset A} (f g : A → ℝ) :
    (mean U (fun x => f x * g x))^2 ≤ mean U (fun x => (f x)^2) * mean U (fun x => (g x)^2) := by
  simp only [mean,div_mul_div_comm,pow_two]
  exact div_le_div_of_nonneg_right (by simpa [pow_two] using sum_mul_sq_le_sq_mul_sq U f g) (by positivity)

structure Packing (S C : Type*) [Fintype C] where
  host : Fin 4 → Finset S
  bin : Fin 4 → C → Finset S
  host_ne : ∀ i, (host i).Nonempty
  bin_ne : ∀ i c, (bin i c).Nonempty
  sub : ∀ i c, bin i c ⊆ host i
  uniq : ∀ {i j}, i≠j → ∀ {c d : C} {x y : S}, x∈bin i c → y∈bin j c → x∈bin i d → y∈bin j d → c=d

namespace Packing
variable {S C : Type*} [Fintype C] (D : Packing S C)
def a (i : Fin 4) (c : C) : ℝ := (D.bin i c).card / ((D.host i).card : ℝ)
def w (c : C) := Real.sqrt (∏ i, D.a i c)
def Z := ∑ c, D.w c
lemma a_pos (i : Fin 4) (c : C) : 0 < D.a i c := by unfold a; exact div_pos (by exact_mod_cast (D.bin_ne _ _).card_pos) (by exact_mod_cast (D.host_ne _).card_pos)
lemma w_pos (c : C) : 0 < D.w c := Real.sqrt_pos.mpr (prod_pos fun i _ => D.a_pos i c)

def box (i j : Fin 4) := D.host i ×ˢ D.host j
def piece (i j : Fin 4) (c : C) := D.bin i c ×ˢ D.bin j c
lemma box_ne (i j : Fin 4) : (D.box i j).Nonempty := (D.host_ne i).product (D.host_ne j)
lemma piece_sub (i j : Fin 4) (c : C) : D.piece i j c ⊆ D.box i j := product_subset_product (D.sub i c) (D.sub j c)
lemma norm_piece (i j : Fin 4) (c : C) : ((D.piece i j c).card:ℝ)/(D.box i j).card = D.a i c*D.a j c := by simp [piece,box,a,div_mul_div_comm]

def stack (i j : Fin 4) (r : C→ℝ) (x : S × S) : ℝ := ∑ c, if x∈D.piece i j c then r c else 0
lemma stack_square {i j : Fin 4} (hij : i≠j) (r : C→ℝ) (x : S × S) :
    (D.stack i j r x)^2 = D.stack i j (fun c => (r c)^2) x := by
  by_cases hx : ∃ c, x∈D.piece i j c
  · obtain ⟨c,hc⟩ := hx
    have ho (d : C) (hd : d≠c) : x∉D.piece i j d := by
      change x∈D.bin i c ×ˢ D.bin j c at hc
      intro hh
      exact hd (D.uniq hij (mem_product.mp hh).1 (mem_product.mp hh).2 (mem_product.mp hc).1 (mem_product.mp hc).2)
    have hsum (s : C→ℝ) : D.stack i j s x = s c := by
      unfold stack; rw [sum_eq_single c (by intro d _ hd; simp [ho d hd]) (by simp)]; simp [hc]
    rw [hsum,hsum]
  · simp only [not_exists] at hx; simp [stack,hx]
lemma stack_one_le {i j : Fin 4} (hij : i≠j) (x : S × S) : D.stack i j (fun _ => 1) x ≤ 1 := by
  have h := D.stack_square hij (fun _ => 1) x; simp only [one_pow] at h; nlinarith
lemma stack_mean (i j : Fin 4) (r : C→ℝ) (f : S × S → ℝ) :
    mean (D.box i j) (fun x => D.stack i j r x*f x) = ∑ c, r c*(D.a i c*D.a j c)*mean (D.piece i j c) f := by
  simp only [mean,stack,sum_mul]; rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro c _
  rw [show (∑ x ∈ D.box i j, (if x∈D.piece i j c then r c else 0)*f x) = r c*∑ x ∈ D.piece i j c, f x by
    simp only [ite_mul,zero_mul]; rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (D.piece_sub i j c),mul_sum]]
  rw [←D.norm_piece]
  have h0 : (D.piece i j c).card ≠ 0 := ((D.bin_ne i c).product (D.bin_ne j c)).card_ne_zero
  field_simp
lemma stack_mean' (i j : Fin 4) (r : C→ℝ) :
    mean (D.box i j) (D.stack i j r) = ∑ c, r c*(D.a i c*D.a j c) := by
  have hh (c : C) : (D.piece i j c).Nonempty := (D.bin_ne i c).product (D.bin_ne j c)
  simpa [mean_const (hh _)] using D.stack_mean i j r (fun _ => 1)
lemma comp_mass {i j : Fin 4} (hij : i≠j) : ∑ c, D.a i c*D.a j c ≤ 1 := by
  have h := mean_mono (D.box i j) (fun x _ => D.stack_one_le hij x)
  rw [mean_const (D.box_ne ..),D.stack_mean'] at h; simpa using h
lemma complementary {i j : Fin 4} (hij : i≠j) : ∃ k l : Fin 4, k≠l ∧
    ∀ c, (D.w c)^2=(D.a i c*D.a j c)*(D.a k c*D.a l c) := by
  suffices ∃ k l : Fin 4, k≠l ∧ ∀ f : Fin 4 → ℝ, ∏u, f u = (f i*f j)*(f k*f l) by
    obtain ⟨k,l,hn,h⟩ := this
    exact ⟨k,l,hn, fun c => (Real.sq_sqrt (prod_nonneg fun u _ => (D.a_pos u c).le)).trans (h (D.a · c))⟩
  have choose (u v : Fin 4) (hu : u≠v) (hh : ({u,v}:Finset _)={i,j}ᶜ) : ∃ k l : Fin 4, k≠l ∧ ∀ f : Fin 4 → ℝ, ∏w, f w=(f i*f j)*(f k*f l) := by
    refine ⟨u,v,hu,fun f => ?_⟩
    have hu2 : ({u,v}:Finset _)ᶜ={i,j} := by rw [hh,compl_compl]
    have hz := prod_mul_prod_compl ({i,j}:Finset _) f
    simpa [←hh,hij,hu] using hz.symm
  fin_cases i <;> fin_cases j <;> first | contradiction | exact choose 0 1 (by decide) (by decide) | exact choose 0 2 (by decide) (by decide) | exact choose 0 3 (by decide) (by decide) | exact choose 1 2 (by decide) (by decide) | exact choose 1 3 (by decide) (by decide) | exact choose 2 3 (by decide) (by decide)

def density (i j : Fin 4) := D.stack i j (fun c => D.w c/(D.a i c*D.a j c))
lemma density_avg (i j : Fin 4) : mean (D.box i j) (D.density i j) = D.Z := by
  rw [density,D.stack_mean']; simp [Z, (D.a_pos _ _).ne']
lemma density_square {i j : Fin 4} (hij : i≠j) : mean (D.box i j) (fun xy => (D.density i j xy)^2) ≤ 1 := by
  obtain ⟨k,l,hn,h⟩ := D.complementary hij
  suffices hh : mean (D.box i j) (fun xy => (D.density i j xy)^2) = ∑ c, D.a k c*D.a l c by
    rw [hh]; exact D.comp_mass hn
  simp only [density,D.stack_square hij,D.stack_mean']
  apply sum_congr rfl; intro c _; rw [div_pow,h c]; field_simp [(D.a_pos _ _).ne']

lemma capacity_le : D.Z ≤ 1 := by
  have h := mean_cs (U := D.box 0 1) (D.density 0 1) (fun _ => 1)
  simp only [mul_one,one_pow,mean_const (D.box_ne ..), D.density_avg] at h
  nlinarith [D.density_square (i:=0) (j:=1) (by decide)]

abbrev Fiber (c : C) := ∀ i, D.bin i c
abbrev Evt := Σ c : C, D.Fiber c

def site (i : Fin 4) (e : D.Evt) : S := e.2 i
lemma site_mem (i : Fin 4) (e : D.Evt) : D.site i e∈D.bin i e.1 := (e.2 i).2
lemma fiber_ne (c : C) : Nonempty (D.Fiber c) := ⟨fun i => ⟨(D.bin_ne i c).choose,(D.bin_ne i c).choose_spec⟩⟩
lemma evt_ne (hZ : 0<D.Z) : Nonempty D.Evt := by
  cases isEmpty_or_nonempty C with
  | inl h => simp [Z] at hZ
  | inr h => obtain ⟨c⟩:=h; exact ⟨⟨c,(D.fiber_ne c).some⟩⟩

def law (hZ : 0<D.Z) : Law D.Evt where
  weight := fun e => (D.w e.1 / D.Z) / Fintype.card (D.Fiber e.1)
  nonneg := fun e => div_nonneg (div_pos (D.w_pos _) hZ).le (by positivity)
  total := by
    rw [Fintype.sum_sigma]
    change ∑ c, ∑ _ : D.Fiber c, (D.w c/D.Z)/(Fintype.card (D.Fiber c):ℝ)=1
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have h0 (c : C) : ((Fintype.card (D.Fiber c):ℕ):ℝ)≠0 := by exact_mod_cast (Fintype.card_pos_iff.mpr (D.fiber_ne c)).ne'
    have h (c : C) : (Fintype.card (D.Fiber c):ℝ) * (D.w c/D.Z / Fintype.card (D.Fiber c))=D.w c/D.Z := by rw [mul_div_cancel₀ _ (h0 c)]
    simp only [h, ← sum_div]; exact div_self hZ.ne'

lemma joint_avg (hZ : 0<D.Z) (f : Fin 4 → S → ℝ) :
    (D.law hZ).avg (fun e => ∏ i, f i (D.site i e)) = ∑ c, (D.w c / D.Z) * ∏ i, mean (D.bin i c) (f i) := by
  unfold Law.avg
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  change ∑ x : D.Fiber c, (D.w c/D.Z/Fintype.card (D.Fiber c))*(∏ i, f i ↑(x i)) = _
  rw [←mul_sum,←Fintype.prod_sum (fun i (x : D.bin i c) => f i x)]
  simp only [mean,prod_div_distrib,Finset.sum_coe_sort,Fiber,Fintype.card_pi,Fintype.card_coe,Nat.cast_prod]; ring

lemma pair_avg (hZ : 0<D.Z) {i j : Fin 4} (hij : i≠j) (f g : S→ℝ) :
    (D.law hZ).avg (fun e => f (D.site i e)*g (D.site j e)) =
    ∑ c, (D.w c / D.Z) * (mean (D.bin i c) f * mean (D.bin j c) g) := by
  let F (u : Fin 4) (x : S) := (if u=i then f x else 1)*(if u=j then g x else 1)
  have hF (e : D.Evt) : ∏ u, F u (D.site u e) = f (D.site i e)*g (D.site j e) := by
    simp only [F,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  have hm (u : Fin 4) (c : C) : mean (D.bin u c) (F u) =
      (if u=i then mean (D.bin u c) f else 1)*(if u=j then mean (D.bin u c) g else 1) := by
    by_cases hu : u=i <;> by_cases hv : u=j <;> simp_all [F,mean_const (D.bin_ne ..)]
  have h := D.joint_avg hZ F
  simpa only [hF,hm,prod_mul_distrib,prod_ite_eq',Finset.mem_univ,if_true] using h

lemma pair_transport (hZ : 0<D.Z) {i j : Fin 4} (hij : i≠j) (f g : S→ℝ) :
    D.Z * (D.law hZ).avg (fun e => f (D.site i e)*g (D.site j e)) =
    mean (D.box i j) (fun x => D.density i j x*(f x.1*g x.2)) := by
  rw [D.pair_avg hZ hij, mul_sum, density,D.stack_mean]
  apply sum_congr rfl
  intro c _
  rw [piece,mean_product]; field_simp [(D.a_pos _ _).ne',hZ.ne']

private lemma density_var {i j : Fin 4} (hij : i≠j) :
    mean (D.box i j) (fun x => (D.density i j x-1)^2) ≤ 2*(1-D.Z) := by
  have he := D.density_square hij
  have h1 := D.density_avg i j
  have hc := mean_const (D.box_ne i j) 1
  unfold mean at *; simp only [sub_sq,mul_one,one_pow,sum_add_distrib,sum_sub_distrib,←mul_sum,add_div,sub_div,mul_div_assoc]
  linarith

lemma raw_comparison {t : ℝ} (ht : 0≤t) (hz : 2*(1-D.Z)≤ t^2) {i j : Fin 4} (hij : i≠j)
    (f : S × S→ℝ) {M : ℝ} (hf : ∀ x, |f x|≤M) :
    |mean (D.box i j) (fun x => D.density i j x*f x)-mean (D.box i j) f| ≤ t*M := by
  rw [←mean_sub,show (fun x => D.density i j x*f x-f x)=(fun x => (D.density i j x-1)*f x) by ext;ring]
  have h := mean_cs (U := D.box i j) (fun x => D.density i j x-1) f
  have hf' : mean (D.box i j) (fun x => (f x)^2) ≤ M^2 := by
    apply (mean_mono (D.box i j) ?_).trans_eq (mean_const (D.box_ne ..) _)
    intro x _; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  have hz' := (D.density_var hij).trans hz
  have hpos := (abs_nonneg _).trans (hf (D.box_ne i j).choose)
  have hmul := mul_le_mul hz' hf' (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (sq_nonneg t)
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ht hpos)).mp (by simpa [sq_abs,mul_pow] using h.trans hmul)

private lemma law_abs {E : Type*} [Fintype E] (P : Law E) {f : E→ℝ} {A : ℝ} (h : ∀ e, |f e|≤A) : |P.avg f| ≤ A := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [←P.avg_const (-A)]; exact P.avg_mono fun e => (abs_le.mp (h e)).1
  · rw [← P.avg_const A]; exact P.avg_mono fun e => (abs_le.mp (h e)).2

lemma pair_host {t : ℝ} (ht : 0≤t) (ht' : t≤1) (hZ : 0<D.Z) (hz : 2*(1-D.Z) ≤ t^2)
    {i j : Fin 4} (hij : i≠j) (f g : S→ℝ) {A B : ℝ} (hf : ∀ s, |f s|≤A) (hg : ∀ s, |g s|≤B) :
    |(D.law hZ).avg (fun e => f (D.site i e)*g (D.site j e))-mean (D.host i) f * mean (D.host j) g| ≤ 2*t*A*B := by
  let X (e : D.Evt) := f (D.site i e)*g (D.site j e)
  have hA := (abs_nonneg _).trans (hf (D.host_ne i).choose)
  have hB := (abs_nonneg _).trans (hg (D.host_ne j).choose)
  have hfg (x y : S) : |f x*g y|≤A*B := by rw [abs_mul]; exact mul_le_mul (hf x) (hg y) (abs_nonneg _) hA
  have hraw := D.raw_comparison ht hz hij (fun x => f x.1*g x.2) (fun x => hfg x.1 x.2)
  rw [←D.pair_transport hZ hij,box,mean_product] at hraw
  let P := D.law hZ
  change |D.Z*P.avg X - _| ≤ _ at hraw
  have hs : 1-D.Z ≤ t := by nlinarith only [hz,mul_nonneg ht (sub_nonneg.mpr ht'),ht]
  have hcor : |P.avg X-D.Z*P.avg X| ≤ t*(A*B) := by
    rw [←one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr D.capacity_le)]
    exact mul_le_mul hs (law_abs P (f:=X) (fun e => hfg _ _)) (abs_nonneg _) ht
  exact (abs_sub_le (P.avg X) (D.Z*P.avg X) _).trans (by linarith only [hcor,hraw])

lemma single_host {t : ℝ} (ht : 0≤t) (ht' : t≤1) (hZ : 0<D.Z) (hz : 2*(1-D.Z) ≤ t^2)
    (i : Fin 4) (f : S→ℝ) {A : ℝ} (hf : ∀ s, |f s|≤A) :
    |(D.law hZ).avg (f ∘ D.site i)-mean (D.host i) f| ≤ 2*t*A := by
  obtain ⟨j,hij⟩ := exists_ne i
  simpa [mean_const (D.host_ne _),Function.comp_def] using D.pair_host ht ht' hZ hz hij.symm f (fun _ => 1) hf (fun _ => abs_one.le)

lemma pair_near {t : ℝ} (ht : 0≤t) (ht' : t≤1) (hZ : 0<D.Z) (hz : 2*(1-D.Z)≤ t^2)
    {i j : Fin 4} (hij : i≠j) (f g : S → ℝ) {A B : ℝ} (hf : ∀ s, |f s|≤A) (hg : ∀ s, |g s|≤B) :
    |(D.law hZ).avg (fun e => f (D.site i e)*g (D.site j e)) -
      (D.law hZ).avg (f ∘ D.site i)*(D.law hZ).avg (g ∘ D.site j)| ≤ (6*t)*A*B := by
  let P := D.law hZ
  let u := P.avg (f ∘ D.site i); let v := P.avg (g ∘ D.site j)
  let a := mean (D.host i) f; let b := mean (D.host j) g
  have hA := (abs_nonneg _).trans (hf (D.host_ne i).choose)
  have hB := (abs_nonneg _).trans (hg (D.host_ne j).choose)
  have ha : |a-u| ≤ 2*t*A := (abs_sub_comm a u).le.trans (D.single_host ht ht' hZ hz i f hf)
  have hb : |b-v| ≤ 2*t*B := (abs_sub_comm b v).le.trans (D.single_host ht ht' hZ hz j g hg)
  have h₁ : |(a-u)*b| ≤ (2*t*A)*B := by rw [abs_mul]; exact mul_le_mul ha (mean_bound (D.host_ne _) hg) (abs_nonneg _) (by positivity)
  have h₂ : |u*(b-v)| ≤ A*(2*t*B) := by rw [abs_mul]; exact mul_le_mul (law_abs P (fun e => hf (D.site i e))) hb (abs_nonneg _) hA
  have h₃ : |a*b-u*v| ≤ (2*t*A)*B+A*(2*t*B) := by
    rw [show a*b-u*v=(a-u)*b+u*(b-v) by ring]; exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  have hh := D.pair_host ht ht' hZ hz hij f g hf hg
  change |P.avg _-a*b| ≤ _ at hh
  exact (abs_sub_le _ (a*b) (u*v)).trans (by linarith only [hh,h₃])

lemma near_three {t : ℝ} (ht : 0≤t) (ht' : t≤1) (hZ : 0<D.Z) (hz : 2*(1-D.Z)≤ t^2) :
    (D.law hZ).NearProd (fun i : Fin 3 => D.site i.castSucc) (6*t) := by
  intro i j hij f g A B hf hg
  exact D.pair_near ht ht' hZ hz (Fin.castSucc_injective _ |>.ne hij) f g hf hg

private lemma law_not {E : Type*} [Fintype E] (P : Law E) (A : E→Prop) :
    P.Mass (fun e => ¬A e)=1-P.Mass A := by
  unfold Law.Mass; rw [←P.avg_const 1,←P.avg_sub]
  congr 1; ext e; by_cases h : A e <;> simp [h]

/-- Once the capacity-biased center has mass at least `1/2` at `c`, all four host
fractions at `c` are large. A miss in any slot permits at most one hit in the other
three. Near independence would give more than `3/2` expected hits per miss. -/
lemma host_large {t : ℝ} (ht : 0≤t) (ht' : t≤1) (hZ : 0<D.Z) (hz : 2*(1-D.Z)≤ t^2)
    (c : C) (hbig : 1/2 ≤ (D.law hZ).Mass (fun e => e.1=c)) (i : Fin 4) : 1-38*t ≤ D.a i c := by
  let P := D.law hZ
  let H (j : Fin 4) (e : D.Evt) := D.site j e∈D.bin j c
  let M (e : D.Evt) := ¬H i e
  have hhit (j : Fin 4) : 1/2 ≤ P.Mass (H j) := hbig.trans (P.mass_mono fun e he => by dsimp [H]; rw [←he]; exact D.site_mem j e)
  let B (q : S → Prop) (x : S) : ℝ := if q x then 1 else 0
  have hB (q : S → Prop) (s : S) : |B q s| ≤ 1 := by dsimp [B]; split <;> norm_num
  have hcross (j : Fin 4) (hij : i≠j) : P.Mass M /2 ≤ P.Mass (fun e => M e ∧ H j e)+6*t := by
    have h := D.pair_near ht ht' hZ hz hij _ _ (hB (fun x => x∉D.bin i c)) (hB (fun x => x∈D.bin j c))
    simp only [mul_one] at h
    rw [P.mass_and]
    change |P.avg _ - P.Mass M * P.Mass (H j)| ≤ 6*t at h
    linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_left (hhit j) (P.mass_nonneg M)]
  let s : Fin 3→Fin 4 := i.succAbove
  have hdiff {u v : Fin 3} (huv : u≠v) : s u ≠ s v := Fin.succAbove_right_injective.ne huv
  have excl (e : D.Evt) (he : M e) {u v : Fin 3} (huv : u≠v) (hu : H (s u) e) (hv : H (s v) e) : False := by
    have hc := D.uniq (hdiff huv) (D.site_mem (s u) e) (D.site_mem (s v) e) hu hv
    apply he; dsimp [H]; rw [←hc]; exact D.site_mem i e
  have hsum : P.Mass (fun e => M e∧H (s 0) e)+P.Mass (fun e => M e∧H (s 1) e)+P.Mass (fun e => M e∧H (s 2) e) ≤ P.Mass M := by
    unfold Law.Mass; rw [←P.avg_add,←P.avg_add]; apply P.avg_mono
    intro e; by_cases he : M e
    · have h01 := excl e he (show (0:Fin 3)≠1 by decide)
      have h02 := excl e he (show (0:Fin 3)≠2 by decide)
      have h12 := excl e he (show (1:Fin 3)≠2 by decide)
      by_cases h0 : H (s 0) e <;> by_cases h1 : H (s 1) e <;> by_cases h2 : H (s 2) e <;> simp_all
    · simp [he]
  have hm : P.Mass M ≤ 36*t := by linarith only [hsum, hcross (s 0) (i.ne_succAbove 0), hcross (s 1) (i.ne_succAbove 1), hcross (s 2) (i.ne_succAbove 2)]
  have h := D.single_host ht ht' hZ hz i (B (fun x => x∈D.bin i c)) (hB (fun x => x∈D.bin i c))
  have meanH : mean (D.host i) (B (fun x => x∈D.bin i c)) = D.a i c := by
    have hs := sum_boole (R := ℝ) (fun x => x∈D.bin i c) (D.host i)
    rw [filter_mem_eq_inter,inter_eq_right.mpr (D.sub i c)] at hs
    apply congrArg (fun u : ℝ => u/(D.host i).card)
    apply Eq.trans _ hs
    exact sum_congr rfl (fun x _ => by by_cases hx : x∈D.bin i c <;> simp [B,hx])
  rw [meanH,mul_one] at h
  change |P.Mass (H i) - D.a i c| ≤ 2*t at h
  change P.Mass (fun e => ¬H i e) ≤ 36*t at hm; rw [law_not] at hm
  linarith only [hm,(abs_le.mp h).2]

/-- In a four-part rectangle packing, if three site slopes lie in sufficiently narrow
transverse complex disks, then capacity near `1` forces one common large child. All
constants are uniform over the finite packing. The fourth packet need only satisfy the
combinatorial rectangle-disjointness (`Packing.uniq`), not any geometric assumption. -/
theorem large_child (K : ℝ) (hK : 1≤K) : ∃ ε : ℝ, 0<ε ∧ ∀ η : ℝ, 0<η → ∃ θ : ℝ, 0<θ ∧
    ∀ {S C : Type*} [Fintype C] (D : Packing S C) (m b : C→ℂ) (t y : Fin 3 → S → ℂ) (τ : Fin 3→ℂ),
    Function.Injective (fun c => (m c,b c)) →
    (∀ c i x, x∈D.bin i.castSucc c → y i x = m c*t i x + b c) →
    (∀ c i x, x∈D.bin i.castSucc c → ‖t i x‖≤K) →
    (∀ c i j, i≠j → ∀ x∈D.bin i.castSucc c,∀ z∈D.bin j.castSucc c, 1≤K*‖t i x - t j z‖) →
    (∀ i, ‖τ i‖≤K) → (∀ i j, i≠j → 1≤K*‖τ i-τ j‖) →
    (∀ c i x, x∈D.bin i.castSucc c → ‖t i x - τ i‖≤ε) → 1-θ≤D.Z →
    ∃ c, ∀ i, 1-η ≤ D.a i c := by
  obtain ⟨ε,δ,he,hδ,hgap⟩ := three_packet K hK
  refine ⟨ε,he,fun η hη => ?_⟩
  let α := min (1/2:ℝ) (min (δ/6) (η/38))
  have hα : 0<α := by dsimp [α]; positivity
  obtain ⟨hα1,hαδ,hαη⟩ : α≤1/2 ∧ α≤δ/6 ∧ α≤η/38 := ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨α^2/2,by positivity,?_⟩
  intro S C _ D m b t y τ hinj hline ht hsep ht' hs' herr hZ
  have hz : 2*(1-D.Z)≤α^2 := by linarith
  have hZ' : 0<D.Z := by nlinarith only [hZ,pow_le_pow_left₀ hα.le hα1 2]
  let P := D.law hZ'
  have := D.evt_ne hZ'
  let T (i : Fin 3) (e : D.Evt) := t i (D.site i.castSucc e)
  let M (e : D.Evt) := m e.1
  let B (e : D.Evt) := b e.1
  have near := (P.map_near (D.near_three hα.le (by linarith) hZ' hz) (fun (i : Fin 3) x => (t i x, y i x)))
  have hedge : (fun i e => (t i (D.site (Fin.castSucc i) e), y i (D.site i.castSucc e))) = Obs T M B := by
    ext1 i; funext e; simp [Obs,T,M,B,hline e.1 i (D.site i.castSucc e) (D.site_mem i.castSucc e)]
  change P.NearProd (fun i e => (t i (D.site (Fin.castSucc i) e),y i (D.site i.castSucc e))) (6*α) at near
  rw [hedge] at near
  have tr : P.NearProd (Obs T M B) δ := by
    intro i j hij f g A bnd hf hg
    apply (near i j hij f g A bnd hf hg).trans
    have hA := (abs_nonneg _).trans (hf (0,0)); have hB := (abs_nonneg _).trans (hg (0,0))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) hB
  obtain ⟨u,v,huv⟩ := hgap D.Evt P T M B τ (fun i e => ht e.1 i _ (D.site_mem i.castSucc e))
    (fun i j hij e => hsep e.1 i j hij _ (D.site_mem i.castSucc e) _ (D.site_mem j.castSucc e)) ht' hs'
    (fun i e => herr e.1 i _ (D.site_mem i.castSucc e)) tr
  have hv : 1/2 ≤ P.Mass (fun e => M e=u ∧ B e=v) := by
    have hnot := law_not P (fun e => M e=u ∧ B e=v)
    have eq : (fun e => ¬(M e=u ∧ B e=v)) = (fun e => M e≠u ∨ B e≠v) := by ext e; tauto
    rw [eq] at hnot; linarith
  obtain ⟨e,he⟩ : ∃ e, M e=u ∧ B e=v := by
    by_contra! h
    have none : ∀ e, ¬(M e=u ∧ B e=v) := by tauto
    simp [Law.Mass,none] at hv; norm_num at hv
  have hs : 1/2 ≤ P.Mass (fun z => z.1=e.1) := hv.trans (P.mass_mono fun z hz => hinj (Prod.ext (hz.1.trans he.1.symm) (hz.2.trans he.2.symm)))
  exact ⟨e.1,fun i => (show 1-η≤1-38*α by linarith).trans (D.host_large hα.le (by linarith) hZ' hz _ hs i)⟩

end Packing
end
end Erdos101.Capacity

