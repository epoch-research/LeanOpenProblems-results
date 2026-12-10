import Mathlib

/-! A finite, intrinsic family of heavy subspaces in finite weighted samples of a K-vector space. -/
namespace Erdos101.HeavyFamily20

open Filter Set Submodule
open scoped Topology

noncomputable section

def Heavy (f : ℕ → ℝ) : Prop := ∃ t > 0, ∃ᶠ n in atTop, t ≤ f n

def Stable {A : Type*} (f : A → ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ t > 0, ∀ᶠ n in atTop, ∀ a, (Heavy (f a) → b ≤ f a n) ∧ (¬ Heavy (f a) → f a n < t)

def cores {A : Type*} [Preorder A] (f : A → ℕ → ℝ) : Set A :=
  {a | Heavy (f a) ∧ ∀ c, c < a → ¬ Heavy (f c)}

private lemma heavy_of_vanish {f g : ℕ → ℝ} (h : Tendsto (fun n => g n - f n) atTop (𝓝 0))
    (hf : Heavy f) : Heavy g := by
  obtain ⟨t,ht,hf⟩ := hf
  have hs := h.eventually_const_lt (show -(t/2) < 0 by linarith)
  refine ⟨t/2,half_pos ht,(hf.and_eventually hs).mono (fun n ⟨hb,hd⟩ => ?_)⟩
  linarith

theorem heavy_iff_of_vanish {f g : ℕ → ℝ} (h : Tendsto (fun n => g n - f n) atTop (𝓝 0)) :
    Heavy f ↔ Heavy g :=
  ⟨heavy_of_vanish h, heavy_of_vanish (by simpa only [neg_sub, neg_zero] using h.neg)⟩

theorem cores_natural {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B)
    (f : A → ℕ → ℝ) (g : B → ℕ → ℝ) (h : ∀ a, Tendsto (fun n => g (e a) n-f a n) atTop (𝓝 0))
    (a : A) : e a ∈ cores g ↔ a ∈ cores f := by
  have hh (a : A) := heavy_iff_of_vanish (h a)
  constructor
  · rintro ⟨ha,hmin⟩
    exact ⟨(hh a).mpr ha, fun c hc hc' => hmin (e c) (e.strictMono hc) ((hh c).mp hc')⟩
  · rintro ⟨ha,hmin⟩
    refine ⟨(hh a).mp ha, fun c hca hc => ?_⟩
    exact hmin (e.symm c) (by simpa using e.symm.strictMono hca) ((hh _).mpr (by simpa using hc))

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

theorem cores_nonempty [FiniteDimensional K V] (f : Submodule K V → ℕ → ℝ)
    (h : ∃ S, Heavy (f S)) : (cores f).Nonempty := by
  classical
  obtain ⟨S,hS⟩ := h
  have hex : ∃ n, ∃ S, Heavy (f S) ∧ Module.finrank K S = n := ⟨_,S,hS,rfl⟩
  obtain ⟨T,hT,hmin⟩ := Nat.find_spec hex
  refine ⟨T,hT,?_⟩
  intro U hU hu
  have := Nat.find_min' hex ⟨U, hu,rfl⟩
  exact (not_lt_of_ge (hmin.trans_le this)) (Submodule.finrank_lt_finrank_of_lt hU)

theorem cores_finite (f : Submodule K V → ℕ → ℝ) (q : I → V) (E : ℕ → Finset I)
    (hlocal : ∀ n (U T : Submodule K V), (∀ i ∈ E n, q i ∈ U ↔ q i ∈ T) → f U n = f T n)
    {b : ℝ} (hb : 0 < b) (hstable : Stable f b) : (cores f).Finite := by
  classical
  obtain ⟨n,hn⟩ := (hstable b hb).exists
  let fromSeed (A : Finset I) := span K (q '' (A : Set I))
  let pool := (E n).powerset.image fromSeed
  apply pool.finite_toSet.subset
  intro T hT
  let A := (E n).filter (fun i => q i ∈ T)
  let U := fromSeed A
  have hUT : U ≤ T := Submodule.span_le.mpr (by
    rintro _ ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2)
  have heq : f U n = f T n := hlocal n U T (fun i hi => ⟨fun h => hUT h,fun h =>
    subset_span ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,rfl⟩⟩)
  have hU : Heavy (f U) := by
    by_contra hc
    exact not_lt_of_ge ((hn T).1 hT.1) (heq ▸ (hn U).2 hc)
  have hEq : U = T := hUT.eq_of_not_lt (fun h => hT.2 U h hU)
  exact Finset.mem_image.mpr ⟨A,Finset.mem_powerset.mpr (Finset.filter_subset ..), hEq⟩

theorem cores_wgp {A : Type*} [Preorder A] {f : A → ℕ → ℝ} {b : ℝ} (hs : Stable f b)
    (t : ℝ) (ht : t > 0) : ∀ᶠ n in atTop, ∀ S ∈ cores f,
      b ≤ f S n ∧ ∀ T, T < S → f T n < t :=
  (hs t ht).mono (fun _ hn S hS => ⟨(hn S).1 hS.1,fun T hT => (hn T).2 (hS.2 T hT)⟩)

def mass (E : ℕ → Finset I) (w : ℕ → I → ℝ) (n : ℕ) (M : Set I) : ℝ := by
  classical exact ∑ i ∈ E n, if i ∈ M then w n i else 0

theorem mass_congr (E : ℕ → Finset I) (w : ℕ → I → ℝ) {n : ℕ} {M T : Set I}
    (h : ∀ i ∈ E n, i ∈ M ↔ i ∈ T) : mass E w n M = mass E w n T := by
  classical
  exact Finset.sum_congr rfl (fun i hi => if_congr (h i hi) rfl rfl)

theorem mass_mono (E : ℕ → Finset I) {w : ℕ → I → ℝ} (hw : ∀ n i, 0 ≤ w n i)
    {n : ℕ} {M T : Set I} (h : ∀ i ∈ E n, i ∈ M → i ∈ T) : mass E w n M ≤ mass E w n T := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  by_cases hM : i ∈ M
  · simp [hM,h _ hi hM]
  · by_cases hT : i ∈ T <;> simp [hT,hM,hw]

end
end Erdos101.HeavyFamily20

namespace Erdos101.SeedReduction20

open Set Filter Submodule Finset IsDedekindDomain
open scoped Matrix

noncomputable section

variable {K D Γ P I : Type*} [Field K] [Fintype D] [LinearOrderedCommGroupWithZero Γ]

def Hit (v : Valuation K Γ) (h x : D → K) : Prop := ∃ i j, v (h ⬝ᵥ x) < v (h i) * v (x j)

lemma hit_iff {v : Valuation K Γ} {h x : D → K} : Hit v h x ↔
    v (h ⬝ᵥ x) < (Finset.univ.sup fun i => v (h i)) * (Finset.univ.sup fun j => v (x j)) := by
  classical
  constructor
  · rintro ⟨i,j,hi⟩
    exact hi.trans_le (mul_le_mul (Finset.le_sup (f := fun i => v (h i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => v (x j)) (Finset.mem_univ j)) zero_le zero_le)
  · intro hlt
    cases isEmpty_or_nonempty D with
    | inl e => exfalso; simp [Finset.univ_eq_empty, bot_eq_zero] at hlt
    | inr e =>
      obtain ⟨i,hi,hm⟩ := Finset.univ.exists_max_image (fun k => v (h k)) Finset.univ_nonempty
      obtain ⟨j,hj,hn⟩ := Finset.univ.exists_max_image (fun k => v (x k)) Finset.univ_nonempty
      exact ⟨i,j,hlt.trans_le (mul_le_mul (Finset.sup_le hm) (Finset.sup_le hn)
        zero_le zero_le)⟩

private lemma sum_lt {α : Type*} (v : Valuation K Γ) {s : Finset α} {f : α → K} {b : Γ}
    (hb : 0 < b) (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot]
    exact (v.map_add ..).trans_lt (max_lt (h _ (Finset.mem_insert_self ..))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))))

variable (v : P → Valuation K Γ) {l : Filter P}

private theorem span_detect (hint : ∀ x : K, ∀ᶠ p in l, v p x ≤ 1)
    (G : Finset I) (q : I → D → K) (hG : span K (q '' (G : Set I)) = ⊤) :
    ∀ᶠ p in l, ∀ h : D → K, h ≠ 0 → ¬ ∀ i ∈ G, Hit (v p) h (q i) := by
  classical
  have has_c (d : D) : ∃ c : G → K, ∑ i, c i • q i.val = Pi.single d 1 :=
    (mem_span_image_finset_iff_exists_fun K).mp (by rw [hG]; trivial)
  choose c hc using has_c
  have hcv : ∀ᶠ p in l, ∀ d i, v p (c d i) ≤ 1 := eventually_all.mpr
    (fun _ => eventually_all.mpr fun _ => hint _)
  have hqv : ∀ᶠ p in l, ∀ i ∈ G, ∀ d, v p (q i d) ≤ 1 := G.eventually_all.mpr
    (fun _ _ => eventually_all.mpr fun _ => hint _)
  filter_upwards [hcv,hqv] with p hpC hpQ
  intro h hn hits
  obtain ⟨d,hd⟩ : ∃ i, h i ≠ 0 := Function.ne_iff.mp hn
  let _ : Nonempty D := ⟨d⟩
  obtain ⟨r,hr,hm⟩ := Finset.univ.exists_max_image (fun i => v p (h i)) Finset.univ_nonempty
  have hr0 := (zero_lt_iff.mpr ((v p).ne_zero_iff.mpr hd)).trans_le (hm _ (Finset.mem_univ d))
  have he (i : G) : v p (h ⬝ᵥ q i.val) < v p (h r) := by
    obtain ⟨j,k,hh⟩ := hits _ i.prop
    exact hh.trans_le ((mul_le_of_le_one_right' (hpQ _ i.prop k)).trans (hm _ (Finset.mem_univ j)))
  have hsum := sum_lt (v p) (s := Finset.univ (α := G)) hr0 (f := fun i => c r i * (h ⬝ᵥ q i.val))
    (fun i _ => by rw [map_mul]; exact (mul_le_of_le_one_left' (hpC _ _)).trans_lt (he i))
  have heq := congrArg (fun x => h ⬝ᵥ x) (hc r)
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_single_one] at heq
  rw [heq] at hsum
  exact hsum.false

theorem seed_reduction (hint : ∀ x : K, ∀ᶠ p in l, v p x ≤ 1) (E : Finset I) (q : I → D → K) :
    ∀ᶠ p in l, ∀ h : D → K, h ≠ 0 → span K (q '' {i | i ∈ E ∧ Hit (v p) h (q i)}) ≠ ⊤ := by
  classical
  let gs : Finset (Finset I) := E.powerset.filter (fun G => span K (q '' (G : Set I)) = ⊤)
  have htest : ∀ᶠ p in l, ∀ G ∈ gs, ∀ h : D → K, h ≠ 0 → ¬ ∀ i ∈ G, Hit (v p) h (q i) :=
    gs.eventually_all.mpr fun G hG =>
      span_detect v hint G q (Finset.mem_filter.mp hG).2
  filter_upwards [htest] with p hp
  intro h hn hs
  let G := E.filter (fun i => Hit (v p) h (q i))
  have heq : (G : Set I) = {i | i ∈ E ∧ Hit (v p) h (q i)} := by ext; simp [G]
  exact hp G (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),heq ▸ hs⟩)
    h hn (fun i hi => (Finset.mem_filter.mp hi).2)

theorem adic_seed (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (E : Finset I) (q : I → D → K) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite, ∀ h : D → K, h ≠ 0 →
      span K (q '' {i | i ∈ E ∧ Hit (p.valuation K) h (q i)}) ≠ ⊤ :=
  seed_reduction (fun p : HeightOneSpectrum R => p.valuation K) (fun x => by
    rw [eventually_cofinite]
    simpa only [not_le, HeightOneSpectrum.Support] using HeightOneSpectrum.Support.finite R x) E q

end
end Erdos101.SeedReduction20

namespace Erdos101.AdelicSeed20

open Set Filter Submodule HeavyFamily20 SeedReduction20 IsDedekindDomain

noncomputable section

variable {K V I D : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype D]
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
variable (E : ℕ → Finset I) (w : ℕ → I → ℝ) (q : I → V)

def chart {S : Submodule K V} (e : S ≃ₗ[K] (D → K)) (i : I) : D → K := by
  classical exact if h : q i ∈ S then e ⟨q i,h⟩ else 0

def source (S : Submodule K V) (n : ℕ) : ℝ := mass E w n (q ⁻¹' (S : Set V))

def reduced {S : Submodule K V} (e : S ≃ₗ[K] (D → K)) (p : HeightOneSpectrum R) (h : D → K)
    (n : ℕ) : ℝ := mass E w n {i | q i ∈ S ∧ Hit (p.valuation K) h (chart q e i)}

theorem transfer_lt (hw : ∀ n i, 0 ≤ w n i) {S : Submodule K V} (e : S ≃ₗ[K] (D → K))
    {n : ℕ} {t : ℝ} (hgood : ∀ T : Submodule K V, T < S → source (K := K) E w q T n < t) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite, ∀ h : D → K, h ≠ 0 → reduced R E w q e p h n < t := by
  classical
  filter_upwards [adic_seed R (E n) (chart q e)] with p hp
  intro h hn
  let B := span K ((chart q e) '' {i | i ∈ E n ∧ Hit (p.valuation K) h (chart q e i)})
  have hb : B ≠ ⊤ := hp h hn
  let T := (B.comap e.toLinearMap).map S.subtype
  have hT (x) : x ∈ T ↔ ∃ hx : x ∈ S, e ⟨x,hx⟩ ∈ B := by
    constructor
    · rintro ⟨⟨y,hy⟩,hx,rfl⟩
      exact ⟨hy,hx⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨_,hx',rfl⟩
  have hlt : T < S := lt_of_le_of_ne (fun x hx => ((hT x).mp hx).choose) (fun heq => by
    apply hb
    apply top_unique
    intro z _
    obtain ⟨y,rfl⟩ := e.surjective z
    have hyv : (y:V) ∈ T := heq.ge y.prop
    have := (hT (y:V)).mp hyv
    exact this.choose_spec)
  apply lt_of_le_of_lt _ (hgood T hlt)
  apply mass_mono E hw
  intro i hi ⟨his,hri⟩
  apply (hT _).mpr
  refine ⟨his,?_⟩
  have hiB : chart q e i ∈ B := subset_span ⟨i,⟨hi,hri⟩,rfl⟩
  simpa [chart,his] using hiB

theorem cofinite_seed (hw : ∀ n i, 0 ≤ w n i) {b : ℝ} (hs : Stable (source (K := K) E w q) b)
    {t : ℝ} (ht : t > 0) : ∀ᶠ n in atTop, ∀ S ∈ cores (source (K := K) E w q), ∀ e : S ≃ₗ[K] (D → K),
      ∀ᶠ p : HeightOneSpectrum R in cofinite, ∀ h : D → K, h ≠ 0 → reduced R E w q e p h n < t :=
  (cores_wgp hs t ht).mono (fun _ hn S hS e => transfer_lt R E w q hw e (hn S hS).2)

theorem cofinite_sparse (hw : ∀ n i, 0 ≤ w n i) {b : ℝ} (hb : b > 0) (hs : Stable (source (K := K) E w q) b)
    {S : Submodule K V} (hS : S ∈ cores (source (K := K) E w q)) (e : S ≃ₗ[K] (D → K))
    (step : ∃ t > 0, ∀ᶠ n in atTop, ∀ᶠ p : HeightOneSpectrum R in cofinite,
      ∀ h : D → K, h ≠ 0 → reduced R E w q e p h n < t →
        ∀ r ≥ n, reduced R E w q e p h r < b/3) :
    ∃ n0 : ℕ, ∀ᶠ p : HeightOneSpectrum R in cofinite, ∀ r ≥ n0, ∀ h : D → K, h ≠ 0 →
      3 * reduced R E w q e p h r < source (K := K) E w q S r := by
  obtain ⟨t,ht,hst⟩ := step
  have hden := (cores_wgp hs b hb).mono (fun r hr => (hr S hS).1)
  obtain ⟨s,hden'⟩ := eventually_atTop.mp hden
  obtain ⟨n,⟨hseed,hstep⟩,hn⟩ := (((cofinite_seed R E w q hw hs (D := D) ht).and hst).and
    (eventually_ge_atTop s)).exists
  refine ⟨n,?_⟩
  filter_upwards [hseed S hS e,hstep] with p hstart hend
  intro r hr h hh
  have H := hend h hh (hstart h hh) r hr
  linarith [hden' r (hn.trans hr)]

end
end Erdos101.AdelicSeed20
