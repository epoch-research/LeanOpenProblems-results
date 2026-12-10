import Submission.RealLens104

/-! # Simultaneous exchange on the original hubs and marks

All the binary lenses are realized in one finite Galois intermediate field of the given
coordinate field. We use its actual automorphism group, not independent sign choices.
-/

namespace Erdos104.MultiExchange

open RealLens Finset

variable {K : Type*} [Field K]

private def pointEmbedding {F : Subfield K} (L : IntermediateField F K) : Pt L ↪ Pt K :=
  (Function.Embedding.subtype (· ∈ L)).prodMap (Function.Embedding.subtype (· ∈ L))

/-- Act coordinatewise on `Pt L` and extend by the identity off its image. This is a
permutation of points, not a field or order automorphism of all of `K`. -/
noncomputable def pointPerm {F : Subfield K} (L : IntermediateField F K) :
    Gal(L/F) →* Equiv.Perm (Pt K) :=
  (Equiv.Perm.viaEmbeddingHom (pointEmbedding L)).comp (MulAction.toPermHom (Gal(L/F)) (Pt L))

theorem pointPerm_apply {F : Subfield K} {L : IntermediateField F K} (g : Gal(L/F))
    {p : Pt K} (hp : Based L.toSubfield p) :
    pointPerm L g p = ((g (⟨p.1, hp.1⟩ : L) : K), (g (⟨p.2, hp.2⟩ : L) : K)) :=
  Equiv.Perm.viaEmbedding_apply (MulAction.toPermHom (Gal(L/F)) (Pt L) g) (pointEmbedding L)
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)

private theorem based_mono {F : Subfield K} (L : IntermediateField F K) {p : Pt K}
    (hp : Based F p) : Based L.toSubfield p :=
  ⟨L.algebraMap_mem (⟨p.1, hp.1⟩ : F), L.algebraMap_mem (⟨p.2, hp.2⟩ : F)⟩

theorem pointPerm_base {F : Subfield K} {L : IntermediateField F K} (g : Gal(L/F))
    {p : Pt K} (hp : Based F p) : pointPerm L g p = p := by
  rw [pointPerm_apply g (based_mono L hp)]
  exact Prod.ext (congrArg ((↑) : L → K) (g.commutes (⟨p.1, hp.1⟩ : F)))
    (congrArg ((↑) : L → K) (g.commutes (⟨p.2, hp.2⟩ : F)))

theorem pointPerm_inc {F : Subfield K} {L : IntermediateField F K} (g : Gal(L/F))
    {p q : Pt K} (hp : Based L.toSubfield p) (hq : Based L.toSubfield q) (e : Inc p q) :
    Inc (pointPerm L g p) (pointPerm L g q) := by
  let u : Pt L := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  let v : Pt L := (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
  have huv : Inc u v := Subtype.ext e
  rw [pointPerm_apply g hp, pointPerm_apply g hq]
  let fg := L.val.toRingHom.comp g.toRingHom
  change Inc (mapPt fg u) (mapPt fg v)
  simpa only [Inc, distSq, mapPt, map_add, map_pow, map_sub, map_one] using congrArg fg huv

/-- Nonbasedness is detected by the fixed field of the one extension containing the point. -/
theorem exists_moving {F : Subfield K} {L : IntermediateField F K}
    [FiniteDimensional F L] [IsGalois F L] {p : Pt K}
    (hp : Based L.toSubfield p) (hn : ¬ Based F p) : ∃ g : Gal(L/F), pointPerm L g p ≠ p := by
  by_contra! fixed
  apply hn
  have mem (x : K) (hx : x ∈ L) (hf : ∀ g : Gal(L/F), (g (⟨x, hx⟩ : L) : K) = x) : x ∈ F := by
    obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (⟨x, hx⟩ : L)).mpr
      (fun g => Subtype.ext (hf g))
    exact (show (y : K) = x from congrArg ((↑) : L → K) hy) ▸ y.2
  have fix (g : Gal(L/F)) := (pointPerm_apply g hp).symm.trans (fixed g)
  exact ⟨mem _ hp.1 (fun g => congrArg Prod.fst (fix g)),
    mem _ hp.2 (fun g => congrArg Prod.snd (fix g))⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A single finite Galois field contains the actual intersection point of every listed lens,
including tangent lenses. There is no bound of two on the degree of this field. -/
theorem common_lens_field {M : Type*} (F : Subfield K) (T : Finset M) (α b q : M → Pt K)
    (base : ∀ m ∈ T, Based F (α m) ∧ Based F (b m)) (proper : ∀ m ∈ T, α m ≠ b m)
    (incs : ∀ m ∈ T, Inc (α m) (q m) ∧ Inc (b m) (q m)) :
    ∃ L : IntermediateField F K, FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ m ∈ T, Based L.toSubfield (q m) := by
  classical
  choose t hx hy ht using fun m : T => parametrise (proper m m.2) (incs m m.2).1 (incs m m.2).2
  have hs (m : T) : (t m)^2 ∈ F := by
    obtain ⟨ha, hb⟩ := base m m.2
    rw [ht m]; apply F.sub_mem _ (F.div_mem F.one_mem (ofNat_mem F 4))
    exact F.div_mem F.one_mem (F.add_mem (F.pow_mem (F.sub_mem hb.1 ha.1) 2)
      (F.pow_mem (F.sub_mem hb.2 ha.2) 2))
  obtain ⟨L, htL, hfin, hGal⟩ := galois_of_squares F t hs
  refine ⟨L, hfin, hGal, ?_⟩
  intro m hm
  let j : T := ⟨m, hm⟩
  have ha := based_mono L (base m hm).1
  have hb := based_mono L (base m hm).2
  constructor
  · rw [show (q m).1 = _ from hx j]
    exact L.sub_mem (L.div_mem (L.add_mem ha.1 hb.1) (ofNat_mem L 2))
      (L.mul_mem (htL j) (L.sub_mem hb.2 ha.2))
  · rw [show (q m).2 = _ from hy j]
    exact L.add_mem (L.div_mem (L.add_mem ha.2 hb.2) (ofNat_mem L 2))
      (L.mul_mem (htL j) (L.sub_mem hb.1 ha.1))

private theorem hub_based {M : Type*} {S : Subfield K} {T : Finset M} {q : M → Pt K} {o : Pt K}
    (rich : 2 < T.card) (base : ∀ m ∈ T, Based S (q m))
    (inc : ∀ m ∈ T, Inc (q m) o) (inj : Set.InjOn q T) : Based S o := by
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.1 rich
  exact based_of_three (base u hu) (base v hv) (base w hw) (fun h => huv (inj hu hv h))
    (fun h => huw (inj hu hw h)) (fun h => hvw (inj hv hw h)) (inc u hu) (inc v hv) (inc w hw)

section Averaging

/-- In a finite group action, one element moves at least half of a list of nonfixed points.
Labels can repeat points; the count is on the given labels in `s`. -/
theorem exists_moves_half {G I P : Type*} [Group G] [Finite G] [MulAction G P] [DecidableEq P]
    (s : Finset I) (x : I → P) (moves : ∀ i ∈ s, ∃ g : G, g • x i ≠ x i) :
    ∃ g : G, s.card ≤ 2 * (s.filter fun i => g • x i ≠ x i).card := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let W (g : G) (i : I) : ℕ := if g • x i ≠ x i then 1 else 0
  have col (i) (hi : i ∈ s) : (∑ _g : G, 1) ≤ 2 * ∑ g : G, W g i := by
    obtain ⟨h, hh⟩ := moves i hi
    have pair (g : G) : 1 ≤ W g i + W (h * g) i := by
      by_cases hf : g • x i = x i
      · simp [W, mul_smul, hf, hh]
      · simp [W, hf]
    have perm : (∑ g : G, W (h * g) i) = ∑ g : G, W g i :=
      Equiv.sum_comp (Equiv.mulLeft h) (fun g => W g i)
    simpa only [sum_add_distrib, perm, two_mul] using
      (sum_le_sum (s := (univ : Finset G)) (fun g _ => pair g))
  have big : (∑ _g : G, ∑ _i ∈ s, 1) ≤ ∑ g : G, 2 * ∑ i ∈ s, W g i := by
    calc
      _ = ∑ i ∈ s, ∑ _g : G, 1 := sum_comm
      _ ≤ ∑ i ∈ s, 2 * ∑ g : G, W g i := sum_le_sum col
      _ = _ := by simp_rw [mul_sum]; rw [sum_comm]
  obtain ⟨g, _, hg⟩ := exists_le_of_sum_le univ_nonempty big
  exact ⟨g, by simpa only [W, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one] using hg⟩

end Averaging

/-- At a hub moved by the specified automorphism, take exactly the marks whose original
points move. Three fixed marks would determine both the hub and its distinct image. -/
theorem flips_at_moved_hub {F : Subfield K} {L : IntermediateField F K} (g : Gal(L/F))
    {M : Type*} (T : Finset M) (α b q : M → Pt K) {o : Pt K} (ho : Based L.toSubfield o)
    (moved : pointPerm L g o ≠ o) (hq : ∀ m ∈ T, Based L.toSubfield (q m))
    (base : ∀ m ∈ T, Based F (α m) ∧ Based F (b m)) (proper : ∀ m ∈ T, α m ≠ b m)
    (incs : ∀ m ∈ T, Inc (α m) (q m) ∧ Inc (b m) (q m) ∧ Inc (q m) o)
    (inj : Set.InjOn q T) :
    let f := pointPerm L g
    ∃ S ⊆ T, T.card ≤ S.card + 2 ∧ ∀ m ∈ S, f (q m) = flip (α m) (b m) (q m) ∧
      f (q m) ≠ q m ∧ Inc (f (q m)) (f o) := by
  classical
  let f := pointPerm L g
  let fixed := T.filter fun m => f (q m) = q m
  let kept := T.filter fun m => f (q m) ≠ q m
  have sub : fixed ⊆ T := filter_subset ..
  have ec (m) (hm : m ∈ T) : Inc (f (q m)) (f o) := pointPerm_inc g (hq m hm) ho (incs m hm).2.2
  have common {m} (hm : m ∈ fixed) : Inc (q m) (f o) := (mem_filter.mp hm).2 ▸ ec m (sub hm)
  have few : fixed.card ≤ 2 := by
    by_contra! many
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.1 many
    exact moved (eq_of_three (fun h => huv (inj (sub hu) (sub hv) h))
      (fun h => huw (inj (sub hu) (sub hw) h)) (fun h => hvw (inj (sub hv) (sub hw) h))
      (common hu) (common hv) (common hw) (incs u (sub hu)).2.2 (incs v (sub hv)).2.2 (incs w (sub hw)).2.2)
  have parts : fixed.card + kept.card = T.card := card_filter_add_card_filter_not _
  refine ⟨kept, filter_subset .., by omega, ?_⟩
  intro m hm
  obtain ⟨hmT, hn⟩ := mem_filter.mp hm
  have endInc {a : Pt K} (ha : Based F a) (ea : Inc a (q m)) : Inc a (f (q m)) := by
    simpa only [pointPerm_base g ha] using pointPerm_inc g (based_mono L ha) (hq m hmT) ea
  obtain ⟨ea, eb, _⟩ := incs m hmT
  have dich := lens_dichotomy (proper m hmT) ea eb (endInc (base m hmT).1 ea) (endInc (base m hmT).2 eb)
  exact ⟨dich.resolve_left hn, hn, ec m hmT⟩

section Exchange

variable {I M : Type*} (F : Subfield K) (s : Finset I) (c : I → Pt K) (E : I → Finset M)
    (α b q : M → Pt K)
    (nonbased : ∀ i ∈ s, ¬ Based F (c i)) (rich : ∀ i ∈ s, 2 < (E i).card)
    (base : ∀ i ∈ s, ∀ m ∈ E i, Based F (α m) ∧ Based F (b m))
    (proper : ∀ i ∈ s, ∀ m ∈ E i, α m ≠ b m)
    (incs : ∀ i ∈ s, ∀ m ∈ E i, Inc (α m) (q m) ∧ Inc (b m) (q m) ∧ Inc (q m) (c i))
    (inj : ∀ i ∈ s, Set.InjOn q (↑(E i) : Set M))
include nonbased rich base proper incs inj

/-- Strong form: exhibit the common finite Galois extension and an element of its actual
automorphism group. `h` is precisely the filter of moved hubs for its global permutation. -/
theorem many_moved_galois :
    ∃ L : IntermediateField F K, FiniteDimensional F L ∧ IsGalois F L ∧
      (∀ i ∈ s, Based L.toSubfield (c i) ∧ ∀ m ∈ E i, Based L.toSubfield (q m)) ∧
      ∃ g : Gal(L/F),
        let f := pointPerm L g
        let h := s.filter fun i => f (c i) ≠ c i
        s.card ≤ 2 * h.card ∧ ∀ i ∈ h, ∃ S ⊆ E i, (E i).card ≤ S.card + 2 ∧
          ∀ m ∈ S, f (q m) = flip (α m) (b m) (q m) ∧ f (q m) ≠ q m ∧ Inc (f (q m)) (f (c i)) := by
  classical
  have allMarks {P : M → Prop} (hp : ∀ i ∈ s, ∀ m ∈ E i, P m) : ∀ m ∈ s.biUnion E, P m := by
    intro m hm
    obtain ⟨i, hi, hm'⟩ := mem_biUnion.mp hm
    exact hp i hi m hm'
  obtain ⟨L, hfin, hGal, hq⟩ := common_lens_field F (s.biUnion E) α b q (allMarks base)
    (allMarks proper) (allMarks fun i hi m hm => ⟨(incs i hi m hm).1, (incs i hi m hm).2.1⟩)
  have qL (i) (hi : i ∈ s) (m) (hm : m ∈ E i) := hq m (mem_biUnion.mpr ⟨i, hi, hm⟩)
  have cL (i) (hi : i ∈ s) := hub_based (rich i hi) (qL i hi) (fun m hm => (incs i hi m hm).2.2) (inj i hi)
  let _ : MulAction (Gal(L/F)) (Pt K) := MulAction.compHom _ (pointPerm L)
  obtain ⟨g, hcard⟩ := exists_moves_half (G := Gal(L/F)) s c
    (fun i hi => exists_moving (cL i hi) (nonbased i hi))
  refine ⟨L, hfin, hGal, fun i hi => ⟨cL i hi, qL i hi⟩, g, hcard, ?_⟩
  intro i hi
  obtain ⟨his, hmove⟩ := mem_filter.mp hi
  exact flips_at_moved_hub g (E i) α b q (cL i his) hmove (qL i his) (base i his) (proper i his)
    (incs i his) (inj i his)

/-- One map exchanges almost all marks at each of at least half the original hubs. Only
within-hub injectivity of the original site pointer `q` is required. -/
theorem many_moved [DecidableEq M] :
    ∃ (f : Pt K → Pt K) (h : Finset I), h ⊆ s ∧ s.card ≤ 2 * h.card ∧
      Set.InjOn f (↑(s.image c ∪ (s.biUnion E).image q) : Set (Pt K)) ∧
      ∀ i ∈ h, f (c i) ≠ c i ∧ ∃ L ⊆ E i, (E i).card ≤ L.card + 2 ∧
        ∀ m ∈ L, f (q m) = flip (α m) (b m) (q m) ∧ f (q m) ≠ q m ∧ Inc (f (q m)) (f (c i)) := by
  obtain ⟨L, _, _, _, g, hcard, hmarks⟩ := many_moved_galois F s c E α b q nonbased rich base proper incs inj
  exact ⟨pointPerm L g, _, filter_subset .., hcard, (pointPerm L g).injective.injOn,
    fun i hi => ⟨(mem_filter.mp hi).2, hmarks i hi⟩⟩

end Exchange
end Erdos104.MultiExchange
