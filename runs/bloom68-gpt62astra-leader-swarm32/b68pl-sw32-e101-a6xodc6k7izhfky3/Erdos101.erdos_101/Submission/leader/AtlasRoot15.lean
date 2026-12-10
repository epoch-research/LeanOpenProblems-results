import Submission.SpatialPath15
import Submission.AtlasArithmetic15

/-! # From stationary true-chart WGP to cofinite-place mixed rarity

Only finitely many distinct local number-field arrays need to be tested at typical roots of
one fixed radius. Their union gives a single finite set of exceptional places, simultaneously
for arbitrary applied lattice frames and residual covectors. -/

namespace Erdos101.AtlasRoot15
open Function Filter Set MeasureTheory Matrix Submodule IsDedekindDomain
open SquareErgodic15 SpatialPath15 AtlasArithmetic15 LocalGauge26
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {Ω I K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Lab : Ω → Type*} {d : ℕ}
variable [Fintype I] [Field K]
abbrev Site := ℤ × ℤ
abbrev box := WeightedAtlas.box

private theorem shift_box (g x : Site) (n : ℕ) : g+x ∈ box g n ↔ x ∈ box 0 n := by
  simp only [box,WeightedAtlas.box,Finset.mem_product, Finset.mem_Icc,Prod.snd_add,Prod.fst_add,
    Prod.fst_zero,Prod.snd_zero]; omega

open Classical in
private theorem sparse_of_count (B : Set Site) (q : ℕ) (hq : 0 < q)
    (h : ∀ R : ℕ, 1 ≤ R → ((((box 0 R).filter (fun e ↦ e ∈ B)).card : ℕ):ℝ) ≤
      (q:ℝ)⁻¹*(R:ℝ)^2) : WeightedAtlas.Sparse q B := by
  classical
  refine ⟨1,fun R hR ↦ Nat.cast_le (α := ℝ).mp ?_⟩
  push_cast
  have he := mul_le_mul_of_nonneg_left (h R hR) (Nat.cast_nonneg (α := ℝ) q)
  simpa [← mul_assoc,ne_of_gt hq] using he

theorem finite_places_at_roots {Pl Y : Type*} [MeasurableSpace Y] [Countable Y] [Nonempty Y]
    [MeasurableSingletonClass Y] [IsFiniteMeasure μ] (A : ZAction μ)
    (data : Ω → Y) (hd : Measurable data) (G : Y → Pl → Prop) (hg : ∀ y, ∀ᶠ p in cofinite, G y p) :
    ∀ᵐ ω ∂μ, ∀ q : ℕ, 0 < q → ∃ exc : Finset Pl, ∃ bad : Set Site, WeightedAtlas.Sparse q bad ∧
      ∀ e ∉ bad, ∀ p ∉ exc, G (data (A.run e ω)) p := by
  classical
  let _ := Encodable.ofCountable Y
  let B := fun (k:ℕ) ω ↦ k < Encodable.encode (data ω)
  have hm (k : ℕ) : Measurable (B k) := (Measurable.of_discrete : Measurable (fun y : Y ↦ k < Encodable.encode y)).comp hd
  have h := bad_sites A B hm (.of_forall fun ω ↦ (eventually_ge_atTop (Encodable.encode (data ω))).mono
    fun _ h ↦ not_lt_of_ge h)
  filter_upwards [h] with ω hω
  intro q hq
  obtain ⟨k,hk⟩ := hω ((q:ℝ)⁻¹) (by positivity)
  let palette : Finset Y := (Finset.range (k+1)).image (fun n ↦ (Encodable.decode n).getD (Classical.arbitrary Y))
  obtain ⟨exc,hexc⟩ : ∃ exc : Finset Pl, ∀ p ∉ exc, ∀ y ∈ palette, G y p := by
    have he := palette.eventually_all.mpr (fun y _ ↦ hg y)
    let exc := (eventually_cofinite.mp he).toFinset
    exact ⟨exc,fun p hp ↦ not_not.mp (by simpa [exc] using hp)⟩
  let bad := {e | B k (A.run e ω)}
  refine ⟨exc,bad,sparse_of_count bad q hq (hk k le_rfl),fun e he p hp ↦ hexc p hp _ ?_⟩
  have m : Encodable.encode (data (A.run e ω)) ≤ k := not_lt.mp he
  exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le m), by rw [Encodable.encodek]; rfl⟩

variable (C : SpatialPath15.Model Ω K I Lab d)

abbrev vector (ω : Ω) (e : Site) (i : I) : Fin d → K := C.q ω (C.row ω e i)

structure Rechart (g : Site) (ω w : Ω) where
  hot : ∀ x, C.hot w x ↔ C.hot ω (g+x)
  F : (Matrix (Fin d) (Fin d) K)ˣ
  unary : Site → I → Kˣ
  change : ∀ x, C.hot w x → ∀ i, vector C ω (g+x) i = unary x i • (F.val *ᵥ vector C w x i)

abbrev Occ := Site × I

def atBox (ω : Ω) (g : Site) (L : ℕ) : Finset Site := by classical exact (box g L).filter (C.hot ω)

private def pull (M : (Matrix (Fin d) (Fin d) K)ˣ) (S : Submodule K (Fin d → K)) : Submodule K (Fin d → K) :=
  S.comap M.val.mulVecLin

@[simp] private lemma mem_pull (M : (Matrix (Fin d) (Fin d) K)ˣ) (S : Submodule K (Fin d → K)) (x : Fin d → K) :
    x ∈ pull M S ↔ M.val *ᵥ x ∈ S := Iff.rfl

private lemma pull_ne_top (M : (Matrix (Fin d) (Fin d) K)ˣ) {S : Submodule K (Fin d → K)} (h : S ≠ ⊤) :
    pull M S ≠ ⊤ := by
  intro he; apply h; apply top_unique; intro y _
  have hy : (↑(M⁻¹) : Matrix _ _ K) *ᵥ y ∈ pull M S := by rw [he]; trivial
  simpa [mulVec_mulVec,← Units.val_mul] using (mem_pull M S _).mp hy

private theorem weight_eq (g : Site) (ω w : Ω) (T : Rechart C g ω w) (L : ℕ)
    (S : Submodule K (Fin d → K)) :
    WeightedAtlas.weight (atBox C ω g L) (fun i x ↦ C.row ω x i) (C.q ω) S =
      (C.web w).incidence (C.q w) (pull T.F S) (C.patch w L) := by
  classical
  rw [C.incidence_eq]; unfold WeightedAtlas.weight atBox
  simp only [Finset.card_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_bij' (fun x _ ↦ -g+x) (fun x _ ↦ g+x)
  · intro x hx; exact (shift_box g _ L).mp (by simpa using hx)
  · intro x hx; exact (shift_box g x L).mpr hx
  · simp
  · simp
  · intro x hx
    have hc : C.hot w (-g+x) ↔ C.hot ω x := by simpa using T.hot (-g+x)
    by_cases ha : C.hot ω x
    · have hw := hc.mpr ha
      simp only [ha,hw,ite_true]; apply Finset.sum_congr rfl; intro i _
      have hq : vector C ω x i = T.unary (-g+x) i • (T.F.val *ᵥ vector C w (-g+x) i) := by simpa using T.change _ hw i
      change (if vector C ω x i ∈ S then _ else _) = (if vector C w (-g+x) i ∈ pull _ S then _ else _)
      simp only [hq,mem_pull,Units.smul_def,S.smul_mem_iff (T.unary _ _).ne_zero]
    · simp [ha,hc]

theorem weight_windows [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K] [IsFiniteMeasure μ]
    (A : ZAction μ) (hh : ∀ i, Measurable (fun ω ↦ C.hot ω i))
    (hq : ∀ x i, Measurable (fun ω ↦ vector C ω x i))
    (ht : ∀ g, ∀ᵐ ω ∂μ, Nonempty (Rechart C g ω (A.run g ω)))
    (hw : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω R):ℝ) ≤ ε*(R:ℝ)^2) :
    ∀ᵐ ω ∂μ, ∀ q > 0, ∃ L > 0, ∃ bad : Set Site, WeightedAtlas.Sparse q bad ∧
      ∀ e, e ∉ bad → ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
        q*WeightedAtlas.weight (atBox C ω e L) (fun i x ↦ C.row ω x i) (C.q ω) S ≤ L^2 := by
  classical
  have h0 (q : ℕ) := C.typical_local_windows A hh hq (((q+1:ℕ):ℝ)⁻¹) (hw.mono <| fun _ h ↦ h _ (by positivity))
  filter_upwards [ae_all_iff.mpr h0,ae_all_iff.mpr ht] with ω hω hT
  rintro (_|q) hpos; · omega
  rcases hω q ((q+1:ℕ):ℝ)⁻¹ (by positivity) with ⟨L₀,hL₀⟩
  let L := L₀+1
  let bad := {e | ∃ S : Submodule K (Fin d → K), S ≠ ⊤ ∧ ((q+1:ℕ):ℝ)⁻¹*(L:ℝ)^2 <
    ((C.web (A.run e ω)).incidence (C.q (A.run e ω)) S (C.patch (A.run e ω) L) : ℝ)}
  refine ⟨L,Nat.succ_pos _,bad,sparse_of_count _ _ hpos (hL₀ L (Nat.le_succ _) ),?_⟩
  intro e he S hS
  obtain ⟨T⟩ := hT e
  have H := not_lt.mp fun hn ↦ he ⟨pull T.F S, pull_ne_top _ hS,hn⟩
  rw [weight_eq C _ _ _ T]; apply Nat.cast_le (α := ℝ).mp
  push_cast; push_cast at H
  have hh := mul_le_mul_of_nonneg_left H (show 0 ≤ (q:ℝ)+1 by positivity)
  simpa [← mul_assoc,show (q:ℝ)+1 ≠ 0 by positivity] using hh

section Arithmetic
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
variable [NeZero d]

abbrev Index (L : ℕ) (I : Type*) := (↥(box 0 L)) × I
abbrev Datum (L : ℕ) (I K : Type*) (d : ℕ) := Index L I → Fin d → K

def data (L : ℕ) (ω : Ω) : Datum L I K d := fun t ↦ vector C ω t.1 t.2

private def Safe {J : Type*} (a : J → Fin d → K) (p : HeightOneSpectrum R) : Prop :=
  ∀ (G : (Matrix (Fin d) (Fin d) K)ˣ) (h : Fin d → K), h ≠ 0 → ∃ S : Submodule K (Fin d → K), S ≠ ⊤ ∧
    ((∀ t, a t ≠ 0 → RedHyper (p.valuation K) h (G.val *ᵥ a t) → a t ∈ S) ∨
     (∀ t, a t ≠ 0 → ¬ RedHyper (p.valuation K) h (G.val *ᵥ a t) → a t ∈ S))

private theorem cof_safe {J : Type*} [Fintype J] (a : J → Fin d → K) :
    ∀ᶠ p in cofinite, Safe R a p := by
  filter_upwards [local_dichotomy R Finset.univ a] with p hp
  intro G h hh
  simpa only [Finset.mem_univ,true_implies] using hp G.val G.ne_zero h hh

structure Target (R K : Type*) (d : ℕ) [CommRing R] [Field K] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] where
  place : HeightOneSpectrum R
  frame : (Matrix (Fin d) (Fin d) K)ˣ
  normal : Fin d → IsLocalRing.ResidueField (place.valuation K).integer
  nz : normal ≠ 0

def mask (ω : Ω) (c : Target R K d) (l : Lab ω) : Prop :=
  c.normal ⬝ᵥ reduced (c.place.valuation K) (c.frame.val *ᵥ C.q ω l) = 0

omit [MeasurableSpace Ω] in
private theorem certified (ω w : Ω) (L : ℕ) (g : Site) (T : Rechart C g ω w)
    (hn : ∀ x, C.hot ω x → ∀ i, vector C ω x i ≠ 0)
    (c : Target R K d) (hc : Safe R (data C L w) c.place) :
    ∃ ct : WeightedAtlas.Certificate K K (Fin d → K) K K (Lab ω) (mask C R ω c),
      ct.actual = C.q ω ∧ ∀ x ∈ atBox C ω g L, ∀ i, C.row ω x i ∈ ct.host := by
  classical
  let P := ((atBox C ω g L) ×ˢ (Finset.univ : Finset I)).image fun t ↦ C.row ω t.1 t.2
  have hP (x) (hx : x ∈ atBox C ω g L) (i) : C.row ω x i ∈ P :=
    Finset.mem_image.mpr ⟨(x,i), Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,rfl⟩
  let v := c.place.valuation K
  obtain ⟨h,hh,hl⟩ := lift_normal v c.normal c.nz
  obtain ⟨S,hS,hd⟩ := hc (c.frame * T.F) h hh
  have move (l) (hl' : l ∈ P) : ∃ t : Index L I, data C L w t ≠ 0 ∧
      (mask C R ω c l ↔ RedHyper v h ((c.frame * T.F).val *ᵥ data C L w t)) ∧
      ((C.q ω l) ∈ pull T.F⁻¹ S ↔ data C L w t ∈ S) := by
    obtain ⟨⟨x,i⟩,hxi,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨hx,_⟩ := Finset.mem_product.mp hxi
    obtain ⟨hx',hot⟩ := Finset.mem_filter.mp hx
    let t : Index L I := (⟨-g+x,(shift_box g _ L).mp (by simpa using hx')⟩,i)
    have hw : C.hot w (-g+x) := (T.hot _).mpr (by simpa using hot)
    have he : C.q ω (C.row ω x i) = T.unary (-g+x) i • (T.F.val *ᵥ data C L w t) := by
      simpa only [add_neg_cancel_left,data,t] using T.change _ hw i
    have hq := hn x hot i
    have hq' : data C L w t ≠ 0 := fun hz ↦ hq (by simp [he,hz])
    have hnx : c.frame.val *ᵥ C.q ω (C.row ω x i) ≠ 0 := fun hz ↦ hq <| by
      simpa [mulVec_mulVec,← Units.val_mul] using congrArg (c.frame⁻¹).val.mulVec hz
    refine ⟨t,hq',?_,?_⟩
    · change c.normal ⬝ᵥ reduced v _ = 0 ↔ _
      rw [hl _ hnx,he,mulVec_smul,red_smul,mulVec_mulVec,Units.val_mul]
    · rw [he,mem_pull,mulVec_smul,mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec,
          Units.smul_def,S.smul_mem_iff (T.unary _ _).ne_zero]
  have hone : (∀ l ∈ P, mask C R ω c l → C.q ω l ∈ pull T.F⁻¹ S) ∨
      (∀ l ∈ P, ¬ mask C R ω c l → C.q ω l ∈ pull T.F⁻¹ S) := by
    apply hd.imp <;> intro H l hl' hm <;> obtain ⟨t,ht,hm',hp⟩ := move l hl'
    · exact hp.mpr (H t ht (hm'.mp hm))
    · exact hp.mpr (H t ht (hm'.not.mp hm))
  obtain ⟨ct,ha,hct⟩ := binary_cert P (C.q ω) (mask C R ω c) _ (pull_ne_top _ hS) hone
  exact ⟨ct,ha,by rwa [hct]⟩

open Classical in
theorem cofinite_mixed [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K] [IsFiniteMeasure μ]
    (A : ZAction μ) (hh : ∀ i, Measurable (fun ω ↦ C.hot ω i))
    (hq : ∀ x i, Measurable (fun ω ↦ vector C ω x i))
    (ht : ∀ g, ∀ᵐ ω ∂μ, Nonempty (Rechart C g ω (A.run g ω)))
    (hn : ∀ᵐ ω ∂μ, ∀ x, C.hot ω x → ∀ i, vector C ω x i ≠ 0)
    (hw : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω n):ℝ) ≤ ε*(n:ℝ)^2) :
    ∀ᵐ ω ∂μ, ∀ q > 0, ∃ exc : Finset (HeightOneSpectrum R), ∃ N, ∀ c : Target R K d, c.place ∉ exc →
      ∀ n ≥ N, q*((box 0 n).filter (fun e ↦ C.hot ω e ∧
        WeightedAtlas.mixed (fun i x ↦ C.row ω x i) (mask C R ω c) e)).card ≤ n^2 := by
  classical
  have H (L : ℕ) := finite_places_at_roots A (data C L) (measurable_pi_lambda _ fun t ↦ hq t.1 t.2)
    (Safe R) (fun a ↦ cof_safe R a)
  filter_upwards [weight_windows C A hh hq ht hw,ae_all_iff.mpr H,ae_all_iff.mpr ht,hn] with ω hW hH hT hn
  apply WeightedAtlas.cofinite_rare (j := K) (κ := fun _ ↦ K) (V₀ := fun _ ↦ K) (W₀ := fun _ ↦ K)
    (·.place) (mask C R ω) (C.q ω) (fun i x ↦ C.row ω x i) {e | C.hot ω e}
  · intro q hq; obtain ⟨L,hL,bad,hb,hu⟩ := hW q hq
    exact ⟨L,hL,bad,hb,fun e _ ↦ hu e⟩
  · intro L q hq; obtain ⟨exc,bad,hb,hu⟩ := hH L q hq
    refine ⟨exc,bad,hb,?_⟩; intro c hc e _ he
    exact certified C R _ _ L e (hT e).some hn c (hu e he c.place hc)

end Arithmetic
end
end Erdos101.AtlasRoot15
