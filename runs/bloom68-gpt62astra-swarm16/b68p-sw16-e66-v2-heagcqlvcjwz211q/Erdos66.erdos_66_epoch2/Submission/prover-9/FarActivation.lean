import Submission.FarWindow

/-! # Endpoint-activation estimates for the far summand graph

An abstract finite edge relation comes with upper, row and column masses.  The normalized
cardinality/degree estimates of `FarWindow.costs` control all three, multiplicatively with
the activation density; the relations then embed in the context set of all eras and sum. -/

namespace Erdos66.FarActivation
open Finset Erdos66.FarWindow Erdos66.Digit

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- Total potential hit mass and largest potential conditional neighbor masses. -/
structure Small (E : Finset (U × V)) (p : U → ℝ) (q : V → ℝ) (η : ℝ) : Prop where
  total : ∑ e ∈ E, p e.1*q e.2 ≤ η
  row : ∀u, ∑ e ∈ E with e.1=u, q e.2 ≤ η
  col : ∀v, ∑ e ∈ E with e.2=v, p e.1 ≤ η

lemma Small.weak {E : Finset (U × V)} {p : U → ℝ} {q : V → ℝ} {x y : ℝ}
    (h : Small E p q x) (hxy : x ≤ y) : Small E p q y :=
  ⟨h.total.trans hxy,fun u ↦ (h.row u).trans hxy, fun v ↦ (h.col v).trans hxy⟩

lemma Small.mono {E E' : Finset (U × V)} {p : U → ℝ} {q : V → ℝ} {η : ℝ}
    (h : Small E p q η) (hp : ∀u, 0≤p u) (hq : ∀v, 0≤q v) (hs : E' ⊆ E) : Small E' p q η := by
  constructor
  · exact le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ mul_nonneg (hp _) (hq _))) h.total
  · intro u; exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) (fun _ _ _ ↦ hq _)) (h.row u)
  · intro v; exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) (fun _ _ _ ↦ hp _)) (h.col v)

lemma Small.map {U' V' : Type*} [DecidableEq U'] [DecidableEq V'] (f : U ↪ U') (g : V ↪ V')
    {E : Finset (U × V)} {p : U' → ℝ} {q : V' → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (h : Small E (p ∘ f) (q ∘ g) η) : Small (E.map (f.prodMap g)) p q η := by
  constructor
  · simpa [sum_map] using h.total
  · intro z
    rw [filter_map,sum_map]
    by_cases he : ∃u, f u=z
    · obtain ⟨u,rfl⟩ := he
      simpa [Function.comp_def, Function.Embedding.prodMap] using h.row u
    · push Not at he
      simpa [Function.comp_def, Function.Embedding.prodMap,he] using hη
  · intro z
    rw [filter_map,sum_map]
    by_cases he : ∃v, g v=z
    · obtain ⟨v,rfl⟩ := he
      simpa [Function.comp_def, Function.Embedding.prodMap] using h.col v
    · push Not at he
      simpa [Function.comp_def, Function.Embedding.prodMap,he] using hη

private lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (I : Finset ι) (E : ι → Finset α)
    (f : α → ℝ) (hf : ∀x, 0≤f x) : ∑ x ∈ I.biUnion E, f x ≤ ∑ i ∈ I, ∑ x ∈ E i, f x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have hsub : (E i ∪ I.biUnion E) = ((E i \ I.biUnion E) ∪ I.biUnion E) := by ext; simp
    rw [hsub,sum_union sdiff_disjoint]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ hf _)) ih

lemma Small.biUnion {ι : Type*} (I : Finset ι) (E : ι → Finset (U × V)) {p : U → ℝ} {q : V → ℝ}
    (hp : ∀u, 0≤p u) (hq : ∀v, 0≤q v) (η : ι → ℝ) (h : ∀i∈I, Small (E i) p q (η i)) :
    Small (I.biUnion E) p q (∑ i ∈ I, η i) := by
  classical
  constructor
  · exact (sum_biUnion_le I E _ (fun e ↦ mul_nonneg (hp e.1) (hq e.2))).trans (sum_le_sum fun i hi ↦ (h i hi).total)
  · intro u; rw [filter_biUnion]; exact (sum_biUnion_le I _ _ (fun e : U × V ↦ hq e.2)).trans
      (sum_le_sum fun i hi ↦ (h i hi).row u)
  · intro v; rw [filter_biUnion]; exact (sum_biUnion_le I _ _ (fun e : U × V ↦ hp e.1)).trans
      (sum_le_sum fun i hi ↦ (h i hi).col v)

/-- Cost of a sum from a bound on every squared summand. -/
private lemma sqsum_cap {α : Type*} (E : Finset α) (w : α → ℝ) {X cap : ℝ} (hx : 0≤X)
    (h : ∀e∈E, (w e)^2*X ≤ cap) : (∑ e ∈ E, w e)^2 * X ≤ (#E:ℝ)^2*cap := by
  calc
    _ ≤ ((#E:ℝ) * ∑ e ∈ E, (w e)^2) * X := mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq hx
    _ = #E * ∑ e ∈ E, (w e)^2*X := by rw [mul_assoc, sum_mul]
    _ ≤ #E*(∑ _ ∈ E, cap) := mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = _ := by simp; ring

/-- Turn the normalized cardinal/degree estimates into the probability hypotheses fed to
the sparse graph bound. `ea` and `eb` can include log and palette factors at each scale. -/
theorem small_of_cost (E : Finset (U × V)) (p : U → ℝ) (q : V → ℝ)
    (hp : ∀u, 0≤p u) (hq : ∀v, 0≤q v)
    {ma mb X N A B L R : ℝ} (hx : 0<X) (hn : 0<N) (hl : 0<L)
    (ht : (#E:ℝ)^2*ma*mb ≤ 512*A^2*B^2*X*max X R)
    (hu : ∀u, (#(E.filter (fun e ↦ e.1=u)):ℝ)^2*mb*L ≤ 4*A^2*R)
    (hv : ∀v, (#(E.filter (fun e ↦ e.2=v)):ℝ)^2*ma*L ≤ 128*B^2*X)
    {ea eb η : ℝ} (ha0 : 0≤ea) (hb0 : 0≤eb) (hη : 0≤η)
    (hpa : ∀e∈E, (p e.1)^2*X ≤ ea*ma) (hqa : ∀e∈E, (q e.2)^2*N ≤ eb*mb)
    (hsum : 512*A^2*B^2*(max X R)*(ea*eb) ≤ η^2*N)
    (hrow : 4*A^2*R*eb ≤ η^2*(N*L)) (hcol : 128*B^2*ea ≤ η^2*L) : Small E p q η := by
  constructor
  · apply (sq_le_sq₀ (sum_nonneg (fun _ _ ↦ mul_nonneg (hp _) (hq _))) hη).mp
    apply (mul_le_mul_iff_left₀ (mul_pos hx hn)).mp
    have hc := sqsum_cap E (fun e ↦ p e.1*q e.2) (X:=X*N) (cap:=(ea*ma)*(eb*mb)) (by positivity)
      (fun e he ↦ by
        rw [mul_pow]
        calc
          _ = (p e.1^2*X)*(q e.2^2*N) := by ring
          _ ≤ _ := mul_le_mul (hpa e he) (hqa e he) (by positivity)
            ((show 0 ≤ p e.1^2*X by positivity).trans (hpa e he)))
    calc
      _ ≤ (#E:ℝ)^2*((ea*ma)*(eb*mb)) := hc
      _ = ((#E:ℝ)^2*ma*mb)*(ea*eb) := by ring
      _ ≤ (512*A^2*B^2*X*max X R)*(ea*eb) := by gcongr
      _ = X*(512*A^2*B^2*(max X R)*(ea*eb)) := by ring
      _ ≤ X*(η^2*N) := by gcongr
      _ = _ := by ring
  · intro u
    let F := E.filter (fun e ↦ e.1=u)
    apply (sq_le_sq₀ (sum_nonneg (fun _ _ ↦ hq _)) hη).mp
    apply (mul_le_mul_iff_left₀ (mul_pos hn hl)).mp
    have hc := sqsum_cap F (fun e ↦ q e.2) hn.le (fun e he ↦ hqa e (mem_filter.mp he).1)
    calc
      _ = (∑ e ∈ F,q e.2)^2 * N * L := by dsimp [F]; ring
      _ ≤ ((#F:ℝ)^2*(eb*mb))*L := by gcongr
      _ = ((#F:ℝ)^2*mb*L)*eb := by ring
      _ ≤ (4*A^2*R)*eb := mul_le_mul_of_nonneg_right (hu u) hb0
      _ ≤ _ := hrow
  · intro v
    let F := E.filter (fun e ↦ e.2=v)
    apply (sq_le_sq₀ (sum_nonneg (fun _ _ ↦ hp _)) hη).mp
    apply (mul_le_mul_iff_left₀ (mul_pos hx hl)).mp
    have hc := sqsum_cap F (fun e ↦ p e.1) hx.le (fun e he ↦ hpa e (mem_filter.mp he).1)
    calc
      _ = (∑ e ∈ F,p e.1)^2 * X * L := by dsimp [F]; ring
      _ ≤ ((#F:ℝ)^2*(ea*ma))*L := by gcongr
      _ = ((#F:ℝ)^2*ma*L)*ea := by ring
      _ ≤ (128*B^2*X)*ea := mul_le_mul_of_nonneg_right (hv v) ha0
      _ = X*(128*B^2*ea) := by ring
      _ ≤ X*(η^2*L) := by gcongr
      _ = _ := by ring


/-- A normalized graph estimate gives an exponentially small total and conditional means.
The activation-overhead, marginal scale separation, and low-prefix growth are separated
into three simple numerical checks. -/
theorem small_of_exp (E : Finset (U × V)) (p : U → ℝ) (q : V → ℝ)
    (hp : ∀u, 0≤p u) (hq : ∀v, 0≤q v)
    {ma mb X N A B L R : ℝ} (hx : 0<X) (hn : 0<N) (hA : 1≤A) (hB : 1≤B) (hR : 0≤R)
    (ht : (#E:ℝ)^2*ma*mb ≤ 512*A^2*B^2*X*max X R)
    (hu : ∀u, (#(E.filter (fun e ↦ e.1=u)):ℝ)^2*mb*L ≤ 4*A^2*R)
    (hv : ∀v, (#(E.filter (fun e ↦ e.2=v)):ℝ)^2*ma*L ≤ 128*B^2*X)
    {ea eb z : ℝ} (ha0 : 0≤ea) (hb0 : 0≤eb) (hz : 0≤z)
    (hpa : ∀e∈E, (p e.1)^2*X ≤ ea*ma) (hqa : ∀e∈E, (q e.2)^2*N ≤ eb*mb)
    (budget : 512*A^2*B^2*((ea+1)*(eb+1)) ≤ Real.exp z)
    (hscale : max X R ≤ N * Real.exp (-3*z)) (hprefix : Real.exp (3*z) ≤ L) :
    Small E p q (Real.exp (-z)) := by
  have he1 : (4:ℝ)≤512*B^2 := by nlinarith
  have he2 : (128:ℝ)≤512*A^2 := by nlinarith
  have hxt : 512*A^2*B^2*(ea*eb) ≤ Real.exp z := by apply le_trans _ budget; gcongr <;> linarith
  have hyt : 4*A^2*eb ≤ Real.exp z := by
    apply le_trans _ budget
    calc
      _ ≤ (512*B^2)*A^2*(ea+1)*(eb+1) := by
        conv_lhs => rw [← mul_one (4*A^2)]
        gcongr <;> linarith
      _ = _ := by ring
  have hzt : 128*B^2*ea ≤ Real.exp z := by
    apply le_trans _ budget
    calc
      _ ≤ (512*A^2)*B^2*(ea+1)*(eb+1) := by
        conv_lhs => rw [← mul_one (128*B^2*ea)]
        gcongr <;> linarith
      _ = _ := by ring
  have hid : Real.exp (-z)^2 = Real.exp (-2*z) := by rw [sq,←Real.exp_add]; congr 1; ring
  have hdown : Real.exp z * Real.exp (-3*z) = Real.exp (-2*z) := by rw [←Real.exp_add]; congr 1; ring
  have hup : Real.exp z = Real.exp (-2*z)*Real.exp (3*z) := by rw [←Real.exp_add]; congr 1; ring
  have hRN : R ≤ N := by
    refine (le_max_right _ _).trans (hscale.trans ?_)
    exact mul_le_of_le_one_right hn.le (Real.exp_le_one_iff.mpr (by linarith))
  apply small_of_cost E p q hp hq hx hn ((Real.exp_pos _).trans_le hprefix) ht hu hv ha0 hb0 (Real.exp_pos _).le hpa hqa
  · rw [hid, mul_right_comm (512*A^2*B^2) (max X R)]
    calc
      _ ≤ Real.exp z*(N*Real.exp (-3*z)) := mul_le_mul hxt hscale ((le_max_left ..).trans' hx.le) (Real.exp_pos _).le
      _ = _ := by rw [←mul_left_comm, hdown, mul_comm]
  · rw [hid,mul_right_comm]
    calc
      _ ≤ Real.exp z*N := mul_le_mul hyt hRN hR (Real.exp_pos _).le
      _ = Real.exp (-2*z)*(N*Real.exp (3*z)) := by rw [hup]; ring
      _ ≤ _ := by gcongr
  · rw [hid]
    exact hzt.trans (hup.le.trans (by gcongr))

/-- Aggregate a finite cover by exponentially sparse pieces; the number of pieces may itself
be exponential so long as it spends no more than half the exponent budget. -/
theorem small_cover {ι : Type*} (I : Finset ι) (rel : ι → Finset (U × V)) {E : Finset (U × V)}
    {p : U→ℝ} {q : V→ℝ} (hp : ∀u,0≤p u) (hq : ∀v,0≤q v) {z : ℝ}
    (hc : (#I : ℝ) ≤ Real.exp z) (h : ∀i∈I, Small (rel i) p q (Real.exp (-2*z)))
    (hs : E ⊆ I.biUnion rel) : Small E p q (Real.exp (-z)) := by
  refine ((Small.biUnion I rel hp hq _ h).mono hp hq hs).weak ?_
  simp only [sum_const,nsmul_eq_mul]
  calc
    _ ≤ Real.exp z* Real.exp (-2*z) := by gcongr
    _ = Real.exp (-z) := by rw [←Real.exp_add]; congr 1; ring

end Erdos66.FarActivation
