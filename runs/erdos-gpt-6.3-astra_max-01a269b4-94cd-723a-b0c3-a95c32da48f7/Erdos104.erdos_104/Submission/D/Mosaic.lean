import Submission.D.Patch

/-!
# A mosaic on a compact patch

Adjoining a two-slot projection to the defining equations gives an injective
strict derivative. Thus on each of finitely many pieces of the patch the
projection has a Lipschitz inverse. We use this to count dyadic boxes meeting
the patch over any fixed pair of boxes, uniformly in the scale.
-/

noncomputable section
namespace Erdos104.D
namespace Mosaic
open Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Local control by two slots -/

/-- A projection detecting all directions missed by the differential. -/
def Detects (π : Triple V →L[ℝ] V × V) : Prop :=
  ∀ L, Sees L → ∀ x, L x = 0 → π x = 0 → x = 0

def ab : Triple V →L[ℝ] V × V :=
  (ContinuousLinearMap.fst ℝ V (V × V)).prod
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))

def bc : Triple V →L[ℝ] V × V := ContinuousLinearMap.snd ℝ V (V × V)

def ca : Triple V →L[ℝ] V × V :=
  ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).prod
    (ContinuousLinearMap.fst ℝ V (V × V))

lemma detects_ab : Detects (ab (V := V)) := by
  rintro L h ⟨x,y,z⟩ hL he
  change (x,y) = (0,0) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [(h z).2.2 hL]
  rfl

lemma detects_bc : Detects (bc (V := V)) := by
  rintro L h ⟨x,y,z⟩ hL he
  change (y,z) = (0,0) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [(h x).1 hL]
  rfl

lemma detects_ca : Detects (ca (V := V)) := by
  rintro L h ⟨x,y,z⟩ hL he
  change (z,x) = (0,0) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [(h y).2.1 hL]
  rfl

/-- Near a point with injective strict derivative we have a lower Lipschitz bound. -/
lemma local_lower {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : X →L[ℝ] Y} {p : X} (hf : HasStrictFDerivAt f L p)
    (hi : ∀ v, L v = 0 → v = 0) :
    ∃ U ∈ 𝓝 p, ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (f x) (f y) := by
  obtain ⟨K, hK, hL⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.mpr hi)
  obtain ⟨c, hc, hcK⟩ := exists_between (inv_pos.mpr hK)
  obtain ⟨U, hU, ha⟩ := hf.approximates_deriv_on_nhds (.inr hc)
  have hl : AntilipschitzWith (K⁻¹ - c)⁻¹ (U.domRestrict f) := by
    convert! (hL.domRestrict U).add_lipschitzWith ha.lipschitz_sub hcK using 1
    funext x
    change f x = L x + (f x - L x)
    abel
  refine ⟨U, hU, _, NNReal.coe_nonneg (K⁻¹ - c)⁻¹, ?_⟩
  exact fun x hx y hy => hl.le_mul_dist ⟨x,hx⟩ ⟨y,hy⟩

/-- On a piece controlled by `π`, closeness of projections forces closeness
of all three entries. -/
def Controlled (π : Triple V →L[ℝ] V × V) (T : Set (Triple V)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ K * dist (π x) (π y)

variable {S : Set (Triple V)} {π : Triple V →L[ℝ] V × V}

/-- Compactness lets us reason by finite unions of controlled pieces. -/
lemma on_pieces [FiniteDimensional ℝ V] (h : Patch S) (hπ : Detects π)
    {P : Set (Triple V) → Prop} (he : P ∅)
    (hmono : ∀ ⦃s t⦄, s ⊆ t → P t → P s)
    (hunion : ∀ ⦃s t⦄, P s → P t → P (s ∪ t))
    (hp : ∀ T, Controlled π T → P T) : P S := by
  refine h.1.induction_on he hmono hunion ?_
  intro p hps
  obtain ⟨F, L, hf, hl, hz⟩ := h.2 p hps
  have hi : ∀ v, (L.prod π) v = 0 → v = 0 := by
    intro v hv
    exact hπ L hl v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  obtain ⟨U, hu, K, hK, H⟩ := local_lower (hf.prodMk π.hasStrictFDerivAt) hi
  refine ⟨S ∩ U, inter_mem_nhdsWithin S hu, hp _ ⟨K, hK, ?_⟩⟩
  rintro x ⟨hx,hxu⟩ y ⟨hy,hyu⟩
  have hxy := H x hxu y hyu
  rw [Prod.dist_eq (x := (F x, π x)), hz x hx, hz y hy, dist_self, max_eq_right dist_nonneg] at hxy
  exact hxy

/-! ### Dyadic labels in linear coordinates -/

section Grid
open Finset
variable {d : ℕ} (e : V ≃L[ℝ] (Fin d → ℝ))

def cube (k : ℕ) (x : V) : Fin d → ℤ := fun i => ⌊(2:ℝ)^k * e x i⌋

def label (k : ℕ) (x : V) : ℕ := Encodable.encode (cube e k x)

def radius : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] V)‖

lemma parent_cube (k : ℕ) (x : V) :
    (fun i => cube e (k+1) x i / 2) = cube e k x := by
  funext i
  have h := Int.floor_div_natCast ((2:ℝ)^(k+1) * e x i) 2
  norm_num at h
  unfold cube
  rw [← h, show (2:ℝ)^(k+1) * e x i / 2 = (2:ℝ)^k * e x i by ring]

lemma label_parent {k : ℕ} {x y : V} (h : label e (k+1) x = label e (k+1) y) :
    label e k x = label e k y := by
  have hc : cube e (k+1) x = cube e (k+1) y := Encodable.encode_injective h
  rw [label, label, ← parent_cube e k x, ← parent_cube e k y, hc]

lemma scaled_dist (k : ℕ) (x y C : ℝ) :
    dist x y ≤ C / (2:ℝ)^k ↔ dist ((2:ℝ)^k * x) ((2:ℝ)^k * y) ≤ C := by
  have h : 0 < (2:ℝ)^k := by positivity
  rw [le_div_iff₀' h, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos h]

lemma dist_of_floor_eq {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : dist x y ≤ 1 := by
  obtain ⟨hx, hx'⟩ := Int.floor_eq_iff.mp h
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [hx, hx', Int.floor_le y, Int.lt_floor_add_one y]

lemma label_dist {k : ℕ} {x y : V} (h : label e k x = label e k y) :
    dist x y ≤ radius e / (2:ℝ)^k := by
  have hc : cube e k x = cube e k y := Encodable.encode_injective h
  have hd : dist (e x) (e y) ≤ 1 / (2:ℝ)^k := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [scaled_dist]
    exact dist_of_floor_eq (congrFun hc i)
  calc
    dist x y ≤ radius e * dist (e x) (e y) := e.antilipschitz.le_mul_dist x y
    _ ≤ radius e * (1 / (2:ℝ)^k) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = _ := by rw [← mul_div_assoc, mul_one]

lemma floor_offset {x y : ℝ} {r : ℤ} (h : dist x y ≤ (r : ℝ)) :
    ⌊x⌋ - ⌊y⌋ ∈ Finset.Icc (-r) r := by
  rw [Real.dist_eq, abs_le] at h
  have h₁ : ⌊x⌋ ≤ ⌊y⌋ + r := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by linarith only [h.2])
  have h₂ : ⌊y⌋ ≤ ⌊x⌋ + r := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by linarith only [h.1])
  exact Finset.mem_Icc.mpr (by omega)

/-- A ball of radius `C` times the mesh size meets a bounded number of labels:
all their lattice offsets from the center lie in one fixed finite box. -/
lemma nearby_labels (C : ℝ) :
    ∃ N : ℕ, ∀ (k : ℕ) (x : V), ∃ W : Finset ℕ, W.card ≤ N ∧
      ∀ y, dist y x ≤ C / (2:ℝ)^k → label e k y ∈ W := by
  let A := ‖(e : V →L[ℝ] (Fin d → ℝ))‖
  let r : ℤ := ⌈A * C⌉
  let offsets : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-r) r
  refine ⟨offsets.card, fun k x =>
    ⟨offsets.image (fun z => Encodable.encode (z + cube e k x)), card_image_le, ?_⟩⟩
  intro y hy
  refine mem_image.mpr ⟨cube e k y - cube e k x, ?_, by rw [sub_add_cancel]; rfl⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply floor_offset
  apply le_trans _ (Int.le_ceil (A * C))
  rw [← scaled_dist]
  calc
    dist (e y i) (e x i) ≤ dist (e y) (e x) := dist_le_pi_dist _ _ i
    _ ≤ A * dist y x := e.lipschitz.dist_le_mul y x
    _ ≤ A * (C / (2:ℝ)^k) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = _ := (mul_div_assoc _ _ _).symm

lemma fine_mesh {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ t : ℕ, ∀ k ≥ t, A / (2:ℝ)^k < ε := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop (A / ε)))
  exact ⟨t, fun k hk => (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀' hε).mp (ht k hk))⟩

end Grid

/-! ### Uniform bounds on the fibers -/

open Finset
variable {d : ℕ} (e : V ≃L[ℝ] (Fin d → ℝ))

/-- Start with the indiscrete partition, then take successively finer grids. -/
def color : ℕ → V → ℕ
  | 0 => fun _ => 0
  | k+1 => label e k

def box (n : ℕ) (x : Triple V) : Edge :=
  (color e n x.1, color e n x.2.1, color e n x.2.2)

def tint (a b c : ℕ → V) (n : ℕ) : Paint where
  a := color e n ∘ a
  b := color e n ∘ b
  c := color e n ∘ c

omit [NormedSpace ℝ V] in
lemma triple_dist_le {x y : Triple V} {R : ℝ} :
    dist x y ≤ R ↔ dist x.1 y.1 ≤ R ∧ dist x.2.1 y.2.1 ≤ R ∧ dist x.2.2 y.2.2 ≤ R := by
  simp only [Prod.dist_eq, max_le_iff]

/-- A uniform bound on all the boxes over each prescribed pair of colors. -/
def PairBound (π : Triple V →L[ℝ] V × V) (T : Set (Triple V)) : Prop :=
  ∃ D : ℕ, ∀ n i j, ∃ W : Finset Edge, W.card ≤ D ∧ ∀ x ∈ T,
    color e n (π x).1 = i ∧ color e n (π x).2 = j → box e n x ∈ W

lemma local_bound (h : Controlled π S) : PairBound e π S := by
  obtain ⟨K, hK, H⟩ := h
  obtain ⟨B, hB⟩ := nearby_labels e (K * radius e)
  refine ⟨1 + B * (B * B), ?_⟩
  rintro (_ | k) i j
  · exact ⟨{(0,0,0)}, by simp, fun _ _ _ => mem_singleton.mpr rfl⟩
  by_cases hx : ∃ x ∈ S, label e k (π x).1 = i ∧ label e k (π x).2 = j
  · obtain ⟨x, hx, hx₁, hx₂⟩ := hx
    obtain ⟨U, hU, hu⟩ := hB k x.1
    obtain ⟨W, hW, hw⟩ := hB k x.2.1
    obtain ⟨Z, hZ, hz⟩ := hB k x.2.2
    refine ⟨U ×ˢ (W ×ˢ Z), ?_, ?_⟩
    · rw [card_product, card_product]
      exact (Nat.mul_le_mul hU (Nat.mul_le_mul hW hZ)).trans (Nat.le_add_left _ _)
    rintro y hy ⟨hy₁,hy₂⟩
    have hp : dist (π y) (π x) ≤ radius e / (2:ℝ)^k := by
      rw [Prod.dist_eq]
      exact max_le (label_dist e (hy₁.trans hx₁.symm)) (label_dist e (hy₂.trans hx₂.symm))
    have hd := (H y hy x hx).trans (mul_le_mul_of_nonneg_left hp hK)
    rw [← mul_div_assoc, triple_dist_le] at hd
    exact mem_product.mpr ⟨hu _ hd.1, mem_product.mpr ⟨hw _ hd.2.1, hz _ hd.2.2⟩⟩
  · exact ⟨∅, by simp, fun x hxs hxy => (hx ⟨x, hxs, hxy⟩).elim⟩

lemma pair_bound [FiniteDimensional ℝ V] (h : Patch S) (hπ : Detects π) : PairBound e π S := by
  refine on_pieces h hπ (P := PairBound e π) ?_ ?_ ?_ (fun _ => local_bound e)
  · exact ⟨0, fun _ _ _ => ⟨∅, le_rfl, fun _ hx => hx.elim⟩⟩
  · rintro s t hst ⟨D,H⟩
    refine ⟨D, fun n i j => ?_⟩
    obtain ⟨W,hW,hw⟩ := H n i j
    exact ⟨W,hW,fun x hx => hw x (hst hx)⟩
  · rintro s t ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B, fun n i j => ?_⟩
    obtain ⟨U,hU,hu⟩ := hA n i j
    obtain ⟨W,hW,hw⟩ := hB n i j
    refine ⟨U ∪ W, (card_union_le _ _).trans (Nat.add_le_add hU hW), ?_⟩
    rintro x (hx | hx) hp
    · exact mem_union.mpr (.inl (hu x hx hp))
    · exact mem_union.mpr (.inr (hw x hx hp))

lemma filter_card {E : System} {a b c : ℕ → V} {D n : ℕ}
    (hE : ∀ x ∈ E, paint a b c x ∈ S) {P : Edge → Prop} [DecidablePred P]
    {W : Finset Edge} (hW : W.card ≤ D) (hw : ∀ x ∈ S, P (box e n x) → box e n x ∈ W) :
    ((E.image (tint e a b c n).showAt).filter P).card ≤ D := by
  refine (card_le_card ?_).trans hW
  intro t ht
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact hw _ (hE x hx) hp

lemma laws [FiniteDimensional ℝ V] (h : Patch S) :
    ∃ L : ℕ, ∀ D ≥ L, ∀ {E : System} (a b c : ℕ → V),
      (∀ x ∈ E, paint a b c x ∈ S) → ∀ n, bounded D E (tint e a b c n) := by
  obtain ⟨A,hA⟩ := pair_bound e h detects_ab
  obtain ⟨B,hB⟩ := pair_bound e h detects_bc
  obtain ⟨C,hC⟩ := pair_bound e h detects_ca
  refine ⟨A+B+C, ?_⟩
  intro D hD E a b c hE n i j
  obtain ⟨U,hU,hu⟩ := hA n i j
  obtain ⟨W,hW,hw⟩ := hB n i j
  obtain ⟨Z,hZ,hz⟩ := hC n i j
  exact ⟨filter_card e hE (hU.trans (by omega)) hu, filter_card e hE (hW.trans (by omega)) hw,
    filter_card e hE (hZ.trans (by omega)) hz⟩

/-! ### Refinement and separation -/

/-- The first step uses an ambient diameter bound `R`. At all later steps a
parent has diameter at most twice the usual bound at the child scale. -/
lemma parent_dist {n : ℕ} {R : ℝ} {x y : V} (hd : dist x y ≤ R)
    (hc : color e n x = color e n y) :
    dist x y ≤ max R (radius e * 2) / (2:ℝ)^n := by
  cases n with
  | zero =>
    rw [pow_zero, div_one]
    exact hd.trans (le_max_left _ _)
  | succ k =>
    calc
      dist x y ≤ radius e / (2:ℝ)^k := label_dist e hc
      _ = radius e * 2 / (2:ℝ)^(k+1) := by rw [pow_succ, mul_div_mul_right _ _ (by norm_num)]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

lemma refinements (R : ℝ) :
    ∃ L : ℕ, ∀ D ≥ L, ∀ {E : System} (u : ℕ → V) (g : Edge → ℕ),
      (∀ x ∈ E, ∀ y ∈ E, dist (u (g x)) (u (g y)) ≤ R) → ∀ n,
      refines D (E.image g) (color e n ∘ u) (color e (n+1) ∘ u) := by
  obtain ⟨L,hL⟩ := nearby_labels e (max R (radius e * 2))
  refine ⟨L, ?_⟩
  intro D hD E u g hd n
  refine ⟨?_, fun i => ?_⟩
  · intro x _ y _ hxy
    cases n with
    | zero => rfl
    | succ k => exact label_parent e hxy
  · rcases ((E.image g).filter (fun x => (color e n ∘ u) x = i)).eq_empty_or_nonempty with
      hem | ⟨x,hx⟩
    · rw [hem, image_empty, card_empty]
      exact Nat.zero_le _
    obtain ⟨hx,hxi⟩ := mem_filter.mp hx
    obtain ⟨W,hW,hw⟩ := hL n (u x)
    refine (card_le_card (image_subset_iff.mpr ?_)).trans (hW.trans hD)
    intro y hy
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact hw _ (parent_dist e (hd q hq p hp) (hyi.trans hxi.symm))

/-- One choice of the degree works for every system painted inside the patch. -/
lemma assemble [FiniteDimensional ℝ V] (h : Patch S) :
    ∃ D : ℕ, 0 < D ∧ ∀ {E : System} (a b c : ℕ → V),
      (∀ x ∈ E, paint a b c x ∈ S) → ∃ m : Mosaic D E, m.p = tint e a b c := by
  obtain ⟨R,hR⟩ := Metric.isBounded_iff.mp h.1.isBounded
  obtain ⟨L,hL⟩ := refinements e R
  obtain ⟨M,hM⟩ := laws e h
  let D := L + M + 1
  refine ⟨D, Nat.succ_pos _, ?_⟩
  intro E a b c hE
  have hr := hL D (by unfold D; omega) (E := E)
  have hb := hM D (by unfold D; omega) a b c hE
  have hd := fun x hx y hy => triple_dist_le.mp (hR (hE x hx) (hE y hy))
  refine ⟨⟨tint e a b c, fun _ _ _ _ => rfl, hb, ?_⟩, rfl⟩
  intro n
  exact ⟨hr a fst (fun x hx y hy => (hd x hx y hy).1) n,
    hr b mid (fun x hx y hy => (hd x hx y hy).2.1) n,
    hr c lst (fun x hx y hy => (hd x hx y hy).2.2) n⟩

lemma show_dist {a b c : ℕ → V} {k : ℕ} {x y : Edge}
    (h : (tint e a b c (k+1)).showAt x = (tint e a b c (k+1)).showAt y) :
    dist (paint a b c x) (paint a b c y) ≤ radius e / (2:ℝ)^k := by
  exact triple_dist_le.mpr ⟨label_dist e (congrArg fst h), label_dist e (congrArg mid h),
    label_dist e (congrArg lst h)⟩

end Mosaic

open Mosaic
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem make_mosaic {S : Set (Triple V)} (h : Patch S) :
    ∃ D : ℕ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ {E : System} (a b c : ℕ → V),
      (∀ e ∈ E, paint a b c e ∈ S) → ∃ m : Mosaic D E,
        (∀ F ⊆ E, ∀ k, t ≤ k → oneTag (m.p k) F →
          ∀ e ∈ F, ∀ f ∈ F, dist (paint a b c e) (paint a b c f) < ε) ∧
        ∀ F ⊆ E, (∀ k, oneTag (m.p k) F) →
          ∀ e ∈ F, ∀ f ∈ F, paint a b c e = paint a b c f := by
  let u := (Module.finBasis ℝ V).equivFunL
  obtain ⟨D,hD,H⟩ := assemble u h
  refine ⟨D,hD, ?_⟩
  intro ε hε
  obtain ⟨t,ht⟩ := fine_mesh hε (radius u)
  refine ⟨t+1, ?_⟩
  intro E a b c hE
  obtain ⟨m,hm⟩ := H a b c hE
  refine ⟨m, ?_, ?_⟩
  · intro F _ k hk htag x hx y hy
    rw [hm] at htag
    cases k with
    | zero => omega
    | succ k =>
      exact (show_dist u (htag x hx y hy)).trans_lt (ht k (Nat.le_of_succ_le_succ hk))
  · intro F _ htag x hx y hy
    by_contra hne
    obtain ⟨k,hk⟩ := fine_mesh (dist_pos.mpr hne) (radius u)
    have heq := htag (k+1) x hx y hy
    rw [hm] at heq
    exact (hk k le_rfl).not_ge (show_dist u heq)

end Erdos104.D
