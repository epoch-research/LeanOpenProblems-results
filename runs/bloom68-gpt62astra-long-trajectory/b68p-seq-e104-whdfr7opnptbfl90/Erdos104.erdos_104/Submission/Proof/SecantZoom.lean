import Submission.Proof.SecantZoomDescent
import Submission.Proof.SecantZoomEmbedding
import Submission.Proof.SecantZoomValuation
import Submission.Proof.SecantZoomPhysical

/-! # Universal two-finite-slopes/vertical secant theorem

`exact_relative` and `exact_square` are the threshold APIs. `envelope` is a
single rate usable even on unrelated or growing families of children. The
rate is over normalized complex readings, **not** over a fixed valued field.
The only incidence input is `StaticChart` (one distinct chart point per
physical mark). Pair-linearity for the physical `MesoPack.Table` is proved.
-/
namespace SecantZoom
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical

/-- Includes zero, so the envelope is defined also for an empty class. -/
def rates (T : ℝ) : Set ℝ := insert 0 {d | ∃ Z : Zoom, T ≤ Z.W ∧ d = Z.m/Z.W}
def envelope (T : ℝ) : ℝ := sSup (rates T)

theorem rates_bdd (T : ℝ) : BddAbove (rates T) := by
  refine ⟨2,fun d hd => ?_⟩
  rcases hd with rfl|⟨Z,_,rfl⟩
  · norm_num
  rcases eq_or_lt_of_le Z.L.W_nonneg with h|h
  · simp [← h]
  · exact (div_le_iff₀ h).mpr (marks_le Z.T Subset.rfl)

theorem envelope_nn (T : ℝ) : 0 ≤ envelope T := le_csSup (rates_bdd T) (Set.mem_insert _ _)
theorem envelope_anti : Antitone envelope := by
  intro t s h; apply csSup_le ⟨0,Set.mem_insert _ _⟩; intro x hx; apply le_csSup (rates_bdd t)
  rcases hx with rfl|⟨Z,hw,rfl⟩ <;> first | exact Set.mem_insert _ _ | exact Set.mem_insert_of_mem _ ⟨Z,h.trans hw,rfl⟩

theorem relative_bound (Z : Zoom) {t : ℝ} (h : t ≤ Z.W) : Z.m ≤ envelope t * Z.W := by
  rcases eq_or_lt_of_le Z.L.W_nonneg with hw|hw
  · have hm := marks_le Z.T Subset.rfl; change Z.m ≤ 2*Z.W at hm; simpa only [← hw,mul_zero] using hm
  · exact (div_le_iff₀ hw).mp (le_csSup (rates_bdd t) (Set.mem_insert_of_mem _ ⟨Z,h,rfl⟩))

theorem envelope_zero (chart : StaticChart) : Tendsto envelope atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro e he
  obtain ⟨t,ht,cap⟩ := uniform_relative chart (e/2) (half_pos he)
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (envelope_nn _)]
  apply lt_of_le_of_lt (b:=e/2) _ (half_lt_self he); apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro d (rfl|⟨Z,h,rfl⟩)
  · exact (half_pos he).le
  · exact (div_le_iff₀ (ht.trans_le (hu.trans h))).mpr (cap Z (hu.trans h))

/-- No fixed number of children, disjointness, or common lists required. -/
theorem growing_children {I : Type*} (A : Finset I) (Z : I → Zoom) (t : ℝ) (h : ∀ i ∈ A, t ≤ (Z i).W) :
    (∑ i ∈ A, (Z i).m) ≤ envelope t * ∑ i ∈ A, (Z i).W := by rw [mul_sum]; exact sum_le_sum fun i hi => relative_bound _ (h i hi)

theorem secant_isLittleO {I : Type*} {l : Filter I} (chart : StaticChart) (Z : I → Zoom)
    (h : Tendsto (fun i => (Z i).W) l atTop) : (fun i => (Z i).m) =o[l] (fun i => (Z i).W) := by
  apply isLittleO_iff.mpr; intro c hc
  obtain ⟨t,_,cap⟩ := uniform_relative chart c hc
  filter_upwards [h.eventually_ge_atTop t] with i hi
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Z i).L.W_nonneg,abs_of_nonneg (show 0 ≤ (Z i).m from Nat.cast_nonneg _)] using cap _ hi

/-- Square little-oh does not require that the *used* lists grow. -/
theorem square_isLittleO {I : Type*} {l : Filter I} (chart : StaticChart) (Z : I → Zoom)
    (n : I → ℕ) (hn : Tendsto n l atTop) (budget : ∀ᶠ i in l, (Z i).L.N ≤ n i) :
    (fun i => (Z i).m) =o[l] (fun i => (n i : ℝ)^2) := by
  apply isLittleO_iff.mpr; intro c hc; obtain ⟨n₀,h⟩ := uniform_square chart c hc
  filter_upwards [hn.eventually_ge_atTop n₀,budget] with i big hi
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (n i:ℝ)),abs_of_nonneg (show 0 ≤ (Z i).m from Nat.cast_nonneg _)] using h _ big _ hi

/-- Summing *relative* little-oh over arbitrarily many growing children.
There need not be any children, and their field data can change with `i`. -/
theorem children_isLittleO {I J : Type*} {l : Filter I} (chart : StaticChart) (A : I → Finset J)
    (Z : I → J → Zoom) (grow : ∀ t : ℝ, ∀ᶠ i in l, ∀ j ∈ A i, t ≤ (Z i j).W) :
    (fun i => ∑ j ∈ A i, (Z i j).m) =o[l] (fun i => ∑ j ∈ A i, (Z i j).W) := by
  apply isLittleO_iff.mpr; intro c hc; obtain ⟨t,_,h⟩ := uniform_relative chart c hc
  filter_upwards [grow t] with i hi
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _ => (show 0 ≤ (Z i j).m from Nat.cast_nonneg _)),abs_of_nonneg (sum_nonneg fun j _ => (Z i j).L.W_nonneg),mul_sum]
  exact sum_le_sum fun j hj => h _ (hi j hj)

/-- For each *fixed* cap, small children together cost little-oh of the
square budget, uniformly in all multiplicities. -/
theorem small_children (chart : StaticChart) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : Zoom} (D : Split Z),
    ∑ u ∈ D.U.filter (fun u => D.w u ≤ t), D.m u ≤ ε*(Z.L.N:ℝ)^2+K := by
  obtain ⟨K,hK,occ⟩ := Split.occupied chart (div_pos he (show 0 < 2*t+1 by linarith))
  refine ⟨(2*t+1)*K,by positivity,fun {Z} D => ?_⟩
  have h := sum_le_card_nsmul (D.U.filter (fun u => D.w u ≤ t)) D.m (2*t) (fun u hu =>
    (marks_le (D.child u).T Subset.rfl).trans (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2 (by norm_num)))
  rw [nsmul_eq_mul] at h
  have c : ((D.U.filter (fun u => D.w u ≤ t)).card:ℝ) ≤ D.U.card := by exact_mod_cast card_filter_le ..
  have hh := mul_le_mul_of_nonneg_left (occ D) (show 0 ≤ 2*t+1 by linarith)
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by linarith : 2*t+1 ≠ 0)] at hh
  nlinarith only [h,hh,mul_le_mul_of_nonneg_right c (show 0 ≤ 2*t by linarith),Nat.cast_nonneg D.U.card (α:=ℝ)]

/-- The threshold is outside *all* field and table quantifiers. -/
theorem exact_relative (chart : StaticChart) (ε : ℝ) (he : 0 < ε) : ∃ t : ℝ, 0 < t ∧
    ∀ {K k : Type*} [Field k] [CharZero k] {D : Digits K k} {T : Table}, Exact D T →
    t ≤ (lists T T.sites).W → (T.sites.card:ℝ) ≤ ε*(lists T T.sites).W := by
  obtain ⟨t,ht,h⟩ := uniform_relative chart ε he; exact ⟨t,ht,fun E => h E.toZoom⟩

theorem exact_square (chart : StaticChart) (ε : ℝ) (he : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ {K k : Type*} [Field k] [CharZero k] {D : Digits K k} {T : Table}, Exact D T →
    T.pins.card ≤ n → (T.sites.card:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨n₀,h⟩ := uniform_square chart ε he
  refine ⟨n₀,fun n hn {K k} _ _ {D T} E hp => h n hn E.toZoom ?_⟩
  have h' (i : Fin 3) : (role T T.sites i).card ≤ n := (card_le_card (show role T T.sites i ⊆ T.pins from fun p hh => by obtain ⟨a,ha,rfl⟩ := mem_image.mp hh; exact T.pin_mem a ha i)).trans hp
  exact max_le (max_le (h' 0) (h' 1)) (h' 2)

theorem Exact.bound {K k : Type*} [Field k] [CharZero k] {D : Digits K k} {T : Table}
    (E : Exact D T) {t : ℝ} (hw : t ≤ (lists T T.sites).W) : (T.sites.card:ℝ) ≤ envelope t * (lists T T.sites).W := relative_bound E.toZoom hw

/-- Ready-to-use normalized valuation formulation. There is no hypothesis
on the cardinality of the residue field or on the number of scales. -/
theorem clock_relative (chart : DedicatedChart) (ε : ℝ) (he : 0 < ε) : ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ {K : Type*} [Field K] (C : Clock K) [CharZero C.k] (T : Table)
      (x y : ℂ → K) (s t : ℂ → C.k),
    Set.InjOn x T.sites → Set.InjOn y T.sites →
    (∀ h ∈ T.sites, s (T.w h 0) ≠ t (T.w h 1)) →
    (∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 0 = T.w g 0 → C.Slope (x h-x g) (y h-y g) (s (T.w h 0))) →
    (∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 1 = T.w g 1 → C.Slope (x h-x g) (y h-y g) (t (T.w h 1))) →
    (∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 2 = T.w g 2 → C.ord (y h-y g) < C.ord (x h-x g)) →
    t₀ ≤ (lists T T.sites).W → (T.sites.card:ℝ) ≤ ε*(lists T T.sites).W := by
  obtain ⟨t₀,ht,bound⟩ := exact_relative chart.staticChart ε he
  exact ⟨t₀,ht,fun C _ T x y s t hx hy hd ha hb hv => bound (C.exact T x y s t hx hy hd ha hb hv)⟩
end
end SecantZoom
