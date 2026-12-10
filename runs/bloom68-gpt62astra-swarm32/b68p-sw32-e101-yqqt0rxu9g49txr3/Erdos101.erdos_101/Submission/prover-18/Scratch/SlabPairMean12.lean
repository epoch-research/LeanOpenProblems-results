import Submission.OrdinaryRosterAPI29
import Submission.Scratch.TruncMean12

/-! # Closed transverse name-pair counts from the unary slab laws alone

Translate the same closed window by twice integer sites so even the boundaries are
disjoint. For n by n windows all visible pairs are injected into a product of two
single-slot O(n) rosters. Apply the truncation argument to these measure-preserving
samples; no second factorial moment nor UI of squared counts is used. -/
noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology
namespace Erdos101.ClosedPairMean
open Ordinary29

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (AddMonoidHom.id Plane) P)

/-- The abscissa and ordinate of an ordered intersection. -/
def cross (m k b c : ℝ) : Plane := let t := (c-b)/(m-k); (t, m*t+b)

def square : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def xy (x : Ω) (p : ℕ × ℕ) : Plane := cross (O.layout.m x p.1) (O.layout.m x p.2)
    (O.layout.b x p.1) (O.layout.b x p.2)

def hit (j l : Fin 4) (x : Ω) (v : Plane) : Set (ℕ × ℕ) :=
  {p | (p.1 ∈ O.layout.line x ∧ O.layout.slot x p.1 = j) ∧
    (p.2 ∈ O.layout.line x ∧ O.layout.slot x p.2 = l) ∧ xy O x p - v ∈ square}

lemma diff_slope {j l : Fin 4} (hjl : j ≠ l) {x} {a b : ℕ} (ha : a ∈ O.layout.line x) (hb : b ∈ O.layout.line x)
    (hj : O.layout.slot x a = j) (hl : O.layout.slot x b = l) : O.layout.m x a ≠ O.layout.m x b := by
  rcases lt_or_gt_of_ne hjl with h|h
  · exact ne_of_lt (sub_pos.mp <| O.gap_pos.trans_le <| O.gap _ _ ha _ hb (hj ▸ hl ▸ h))
  · exact ne_of_gt (sub_pos.mp <| O.gap_pos.trans_le <| O.gap _ _ hb _ ha (hl ▸ hj ▸ h))

lemma cross_right (m k b c : ℝ) (h : m ≠ k) : k*(cross m k b c).1+c=(cross m k b c).2 := by
  dsimp [cross]
  field_simp [sub_ne_zero.mpr h]
  ring

lemma cross_shift (m k b c : ℝ) (v : Plane) (h : m ≠ k) :
    cross m k (b+m*v.1-v.2) (c+k*v.1-v.2) = cross m k b c - v := by
  have ht : ((c+k*v.1-v.2)-(b+m*v.1-v.2))/(m-k) = (c-b)/(m-k)-v.1 := by field_simp [sub_ne_zero.mpr h]; ring
  apply Prod.ext
  · exact ht
  · dsimp [cross]; rw [ht]; ring

/-- Signed intercept estimate for any real point in the displaced closed window. -/
lemma hit_intercepts {j l : Fin 4} (hjl : j ≠ l) {x : Ω} {v : Plane} {p} (h : p ∈ hit O j l x v)
    {a : ℝ} (hx : |(xy O x p).1| ≤ a) (hy : |(xy O x p).2| ≤ a) :
    |O.layout.b x p.1| ≤ (1+|O.M|)*a ∧ |O.layout.b x p.2| ≤ (1+|O.M|)*a := by
  have bound {i : ℕ} (hi : i ∈ O.layout.line x) (H : O.layout.m x i*(xy O x p).1+O.layout.b x i=(xy O x p).2) :
      |O.layout.b x i| ≤ (1+|O.M|)*a := by
    calc |O.layout.b x i| = |(xy O x p).2-O.layout.m x i*(xy O x p).1| := by rw [← H]; ring_nf
         _ ≤ |(xy O x p).2| + |O.layout.m x i*(xy O x p).1| := abs_sub _ _
         _ ≤ (1+|O.M|)*a := by
           rw [abs_mul,add_mul,one_mul]; exact add_le_add hy (mul_le_mul ((O.bound _ _ hi).trans (le_abs_self _)) hx (abs_nonneg _) (abs_nonneg _))
  exact ⟨bound h.1.1 rfl,bound h.2.1.1 (cross_right _ _ _ _ (diff_slope O hjl h.1.1 h.2.1.1 h.1.2 h.2.1.2))⟩

lemma hit_finite {j l : Fin 4} (hjl : j ≠ l) (x : Ω) (v : Plane) : (hit O j l x v).Finite := by
  let R := (1+|O.M|)*(1+max |v.1| |v.2|)
  apply ((O.layout.finiteLines x R).prod (O.layout.finiteLines x R)).subset
  intro p hp
  have hv := hp.2.2
  change (0 ≤ (xy O x p).1-v.1 ∧ (xy O x p).1-v.1 ≤ 1) ∧
    (0 ≤ (xy O x p).2-v.2 ∧ (xy O x p).2-v.2 ≤ 1) at hv
  have ho : ∀ a b : ℝ, 0 ≤ a-b → a-b ≤ 1 → |a| ≤ 1+|b| := by
    intro a b h h'; exact abs_le.mpr ⟨by linarith [neg_abs_le b], by linarith [le_abs_self b]⟩
  have ⟨hb₁,hb₂⟩ := hit_intercepts O hjl hp ((ho _ _ hv.1.1 hv.1.2).trans (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) (le_max_left |v.1| |v.2|)))
    ((ho _ _ hv.2.1 hv.2.2).trans (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) (le_max_right |v.1| |v.2|)))
  exact ⟨⟨hp.1.1,hb₁⟩,hp.2.1.1,hb₂⟩

def ids {j l : Fin 4} (hjl : j ≠ l) (x : Ω) (v : Plane) := (hit_finite O hjl x v).toFinset

@[simp] lemma mem_ids {j l : Fin 4} (hjl : j ≠ l) {x v p} : p ∈ ids O hjl x v ↔ p ∈ hit O j l x v := Set.Finite.mem_toFinset _

lemma measurable_ids {j l : Fin 4} (hjl : j ≠ l) (v : Plane) : Measurable (fun x => ids O hjl x v) := by
  apply measurable_finset_iff.mpr; intro p
  simp only [mem_ids]; apply measurableSet_setOfPred.mp
  have t := ((O.layout.hb p.2).sub (O.layout.hb p.1)).div ((O.layout.hm p.1).sub (O.layout.hm p.2))
  have hxy : Measurable (fun x => xy O x p - v) := (t.prodMk (((O.layout.hm p.1).mul t).add (O.layout.hb p.1))).sub measurable_const
  exact ((O.layout.hline _).inter (measurableSet_eq_fun (O.layout.hslot _) measurable_const)).inter
    (((O.layout.hline _).inter (measurableSet_eq_fun (O.layout.hslot _) measurable_const)).inter
    (hxy (measurableSet_Icc.prod measurableSet_Icc)))

lemma ids_translate {j l : Fin 4} (hjl : j ≠ l) (x : Ω) (v : Plane) :
    (ids O hjl x v).map ((O.lineMove.perm v x).prodCongr (O.lineMove.perm v x)).toEmbedding = ids O hjl (v +ᵥ x) 0 := by
  classical
  let e := O.lineMove.perm v x
  have hh (p : ℕ×ℕ) (h₁ : p.1 ∈ O.layout.line x) (h₂ : p.2 ∈ O.layout.line x)
      (hj : O.layout.slot x p.1 = j) (hl : O.layout.slot x p.2 = l) :
      xy O (v +ᵥ x) (e p.1,e p.2) = xy O x p-v := by
    simp only [xy,e,O.m_cov _ _ _ h₁,O.m_cov _ _ _ h₂,O.b_cov _ _ _ h₁,O.b_cov _ _ _ h₂,AddMonoidHom.id_apply]
    exact cross_shift _ _ _ _ _ (diff_slope O hjl h₁ h₂ hj hl)
  ext p
  obtain ⟨p,rfl⟩ := (e.prodCongr e).surjective p
  simp only [e,Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_ids]
  change _ ↔ (e p.1 ∈ O.layout.line (v +ᵥ x) ∧ O.layout.slot (v +ᵥ x) (e p.1) = j) ∧
    (e p.2 ∈ O.layout.line (v +ᵥ x) ∧ O.layout.slot (v +ᵥ x) (e p.2) = l) ∧ xy O (v +ᵥ x) (e p.1,e p.2) - 0 ∈ square
  rw [O.lineMove.live,O.lineMove.live, sub_zero]
  constructor
  · intro h
    exact ⟨⟨h.1.1,(O.slot_cov _ _ _ h.1.1).trans h.1.2⟩,⟨h.2.1.1,(O.slot_cov _ _ _ h.2.1.1).trans h.2.1.2⟩,(hh p h.1.1 h.2.1.1 h.1.2 h.2.1.2) ▸ h.2.2⟩
  · rintro ⟨⟨h₁,hj⟩,⟨h₂,hl⟩,hp⟩
    rw [O.slot_cov _ _ _ h₁] at hj; rw [O.slot_cov _ _ _ h₂] at hl
    exact ⟨⟨h₁,hj⟩,⟨h₂,hl⟩,(hh p h₁ h₂ hj hl) ▸ hp⟩

def origin (i j : ℕ) : Plane := (2*i,2*j)

def rad (M : ℝ) (n : ℕ) : ℝ := (1+|M|)*(2*(n+1))

def laneSlab (O : OrdinaryModel (AddMonoidHom.id Plane) P) (j : Fin 4) (r : ℝ) (x : Ω) : Finset ℕ :=
  (O.layout.slab x r).filter fun i => O.layout.slot x i = j

lemma charge {j l : Fin 4} (hjl : j ≠ l) (x : Ω) (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (ids O hjl ((origin a b) +ᵥ x) 0).card ≤
      (laneSlab O j (rad O.M n) x).card * (laneSlab O l (rad O.M n) x).card := by
  classical
  have hh a b : (ids O hjl ((origin a b) +ᵥ x) 0).card = (ids O hjl x (origin a b)).card := by
    rw [← ids_translate, Finset.card_map]
  simp_rw [hh]
  let G := Finset.range n ×ˢ Finset.range n
  let H (g : ℕ×ℕ) := ids O hjl x (origin g.1 g.2)
  have ranges (p : ℕ×ℕ) (g : ℕ×ℕ) (hp : p ∈ H g) :
      (0 ≤ (xy O x p).1-2*g.1 ∧ (xy O x p).1-2*g.1 ≤ 1) ∧
      (0 ≤ (xy O x p).2-2*g.2 ∧ (xy O x p).2-2*g.2 ≤ 1) := (mem_ids O hjl).mp hp |>.2.2
  have disj : (G : Set (ℕ×ℕ)).PairwiseDisjoint H := by
    intro g _ g' _ hne
    apply Finset.disjoint_left.mpr; intro p hp hp'
    have uniq {a b : ℕ} {t : ℝ} (ha : 0 ≤ t-2*a ∧ t-2*a ≤ 1) (hb : 0 ≤ t-2*b ∧ t-2*b ≤ 1) : a = b := by
      rcases lt_trichotomy a b with h|h|h
      · have h' : (a : ℝ)+1 ≤ b := by exact_mod_cast h
        linarith
      · exact h
      · have h' : (b : ℝ)+1 ≤ a := by exact_mod_cast h
        linarith
    exact hne (Prod.ext (uniq (ranges p g hp).1 (ranges p g' hp').1) (uniq (ranges p g hp).2 (ranges p g' hp').2))
  have incl : G.biUnion H ⊆ laneSlab O j (rad O.M n) x ×ˢ laneSlab O l (rad O.M n) x := by
    intro p hp
    obtain ⟨g,hg,hp⟩ := Finset.mem_biUnion.mp hp
    have hg₁ : g.1 < n := Finset.mem_range.mp (Finset.mem_product.mp hg).1
    have hg₂ : g.2 < n := Finset.mem_range.mp (Finset.mem_product.mp hg).2
    have hh' := (mem_ids O hjl).mp hp
    have coord {i : ℕ} (hi : i < n) {t : ℝ} (ht : 0 ≤ t-2*i ∧ t-2*i ≤ 1) : |t| ≤ 2*(n+1) := by
      have in' : (i : ℝ) < n := by exact_mod_cast hi
      rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 ≤ t)]; linarith
    have ⟨h₁,h₂⟩ := hit_intercepts O hjl hh' (coord hg₁ (ranges p g hp).1) (coord hg₂ (ranges p g hp).2)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨O.layout.mem_slab.mpr ⟨hh'.1.1,h₁⟩,hh'.1.2⟩,
      Finset.mem_filter.mpr ⟨O.layout.mem_slab.mpr ⟨hh'.2.1.1,h₂⟩,hh'.2.1.2⟩⟩
  have c := Finset.card_le_card incl
  rw [Finset.card_biUnion disj,Finset.card_product] at c
  simpa only [H,G,Finset.sum_product] using c

/-- The density premise is merely an eventual deterministic cap on each UNARY lane after
normalization. It follows from its marked weak slab limit at these radii. -/
theorem integrable_pairs {j l : Fin 4} (hjl : j ≠ l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, ((laneSlab O j (rad O.M n) x).card : ℝ) ≤ a*(n+1) ∧
      ((laneSlab O l (rad O.M n) x).card : ℝ) ≤ b*(n+1)) :
    Integrable (fun x => ((ids O hjl x 0).card : ℝ)) P := by
  apply (TruncMean12.integrable_and_integral_le_of_sum_le (B := 4*a*b) (f := fun x => ((ids O hjl x 0).card : ℝ))
    ((Measurable.of_discrete (f := fun S : Finset (ℕ × ℕ) => (S.card : ℝ))).comp (measurable_ids O hjl 0)) (ae_of_all _ fun _ => by positivity)
    (fun i j => O.preserving (origin i j)) ?_).1
  filter_upwards [hbound] with x hx
  filter_upwards [hx,eventually_ge_atTop (1:ℕ)] with n ⟨h₁,h₂⟩ hn
  have H : (∑ i ∈ Finset.range n, ∑ j' ∈ Finset.range n, ((ids O hjl ((origin i j') +ᵥ x) 0).card : ℝ)) ≤
      ((laneSlab O j (rad O.M n) x).card : ℝ) * ((laneSlab O l (rad O.M n) x).card : ℝ) := by exact_mod_cast charge O hjl x n
  refine H.trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (mul_nonneg ha hb) (show 0≤((n:ℝ)-1)*(3*n+1) by nlinarith)]

theorem lintegral_count_ne_top {j l : Fin 4} (hjl : j ≠ l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, ((laneSlab O j (rad O.M n) x).card : ℝ) ≤ a*(n+1) ∧
      ((laneSlab O l (rad O.M n) x).card : ℝ) ≤ b*(n+1)) :
    (∫⁻ x, ∑' p, (hit O j l x 0).indicator (fun _ => (1:ℝ≥0∞)) p ∂P) ≠ ∞ := by
  classical
  have h (x : Ω) : ∑' p, (hit O j l x 0).indicator (fun _ => (1:ℝ≥0∞)) p = ((ids O hjl x 0).card:ℝ≥0∞) := by
    rw [tsum_eq_sum (s := ids O hjl x 0)]
    · calc
        _ = ∑ _ ∈ ids O hjl x 0, (1:ℝ≥0∞) := Finset.sum_congr rfl fun p hp => Set.indicator_of_mem ((mem_ids O hjl).mp hp) _
        _ = _ := by simp
    · intro p hp; exact indicator_of_notMem (fun h => hp ((mem_ids O hjl).mpr h)) _
  simp_rw [h]
  have A := (integrable_pairs O hjl ha hb hbound).hasFiniteIntegral
  simpa [HasFiniteIntegral] using A.ne

lemma dirac_mass {K : Type*} [MeasurableSpace K] (s : Finset ℕ) (q : ℕ → K) {r : ℝ} (hr : 0 < r) :
    ((FiniteMeasure.mass (⟨r.toNNReal⁻¹ • ∑ i ∈ s, Measure.dirac (q i), inferInstance⟩ : FiniteMeasure K)) : ℝ) =
      s.card / r := by
  unfold FiniteMeasure.mass
  simp only [FiniteMeasure.coeFn_mk, Measure.smul_apply, Measure.finsetSum_apply]
  simp [ENNReal.smul_def, div_eq_inv_mul, hr.le]

lemma event_card_le {K : Type*} [MeasurableSpace K] [TopologicalSpace K] [OpensMeasurableSpace K]
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {s : ℕ → Finset ℕ} {q : ℕ → ℕ → K} {μ : FiniteMeasure K}
    (h : Tendsto (β := FiniteMeasure K) (fun n => ⟨(r n).toNNReal⁻¹ • ∑ i ∈ s n, Measure.dirac (q n i), inferInstance⟩) atTop (𝓝 μ)) :
    ∀ᶠ n in atTop, ((s n).card : ℝ) ≤ (μ.mass+1)*(r n) := by
  have ht := (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := K))).continuousAt.tendsto.comp h
  filter_upwards [ht.eventually_lt_const (show (μ.mass:ℝ)<μ.mass+1 by linarith)] with n hn
  exact (div_le_iff₀ (hr n)).mp <| (dirac_mass (s n) (q n) (hr n)).symm ▸ hn.le

lemma rad_pos (M : ℝ) (n : ℕ) : 0 < rad M n := by dsimp [rad]; positivity
lemma rad_top (M : ℝ) : Tendsto (rad M) atTop atTop :=
  Filter.Tendsto.const_mul_atTop (by positivity) <| Filter.Tendsto.const_mul_atTop (by norm_num) <|
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

end Erdos101.ClosedPairMean
