import Submission.Proof.Work12.PadModel
import Submission.Proof.Work.CanonicalBill
import Submission.Proof.Work.CanonicalRestrict

/-! # Residual incidences in a split completion

A form-preserving embedding transports the blue caps at twice the input radius.
On a true maximal null in a completion we test the projected space of covectors:
either its own rank bounds the original red population or its coannihilator bounds
the original blue population. Thus no lifted incidence is deleted, even before a
cap for the lifted red residual is known.
-/

namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap Finset Submodule
open Module (finrank)

section Blue
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

open Classical in
/-- An injective relabeling on the actual finite list preserves the size of every
whole-space containment test, with the predicate pulled back to original labels. -/
theorem card_inside_image {ι : Type*} (A : Finset ι) (g : ι → Space W)
    (hg : Set.InjOn g (A : Set ι)) (J : Space W) :
    (inside (A.image g) J).card = (A.filter fun i => g i ≤ J).card := by
  classical
  rw [inside, filter_image]
  exact card_image_of_injOn (hg.mono (filter_subset ..))

open Classical in
/-- For subspaces mapped along an injection the pulled-back test is exactly the comap. -/
theorem card_inside_map (j : V →ₗ[ℝ] W) (hj : Function.Injective j)
    (Y : Finset (Space V)) (J : Space W) :
    (inside (Y.image fun S => S.map j) J).card = (inside Y (J.comap j)).card := by
  rw [card_inside_image Y _ (map_injective_of_injective hj).injOn]
  simp only [inside, map_le_iff_le_comap]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

open Classical in
/-- Transport blue goodness through any injective form-preserving map. Tests contained
in the range pull back at the same order; a test outside the range loses at least
one rank. At equal order a canonical test contains only itself. -/
theorem good_blue_map {F : LinearMap.BilinForm ℝ V} {G : LinearMap.BilinForm ℝ W}
    (j : V →ₗ[ℝ] W) (hj : Function.Injective j) (hs : G.IsSymm)
    (hform : ∀ x y, G (j x) (j y) = F x y) {B f R : ℕ} {Y : Finset (Space V)}
    (hR : 1 ≤ R) (hY : Good (RealCanon F) B f R Y) :
    Good (RealCanon G) B f (2*R) (Y.image fun S => S.map j) := by
  classical
  have car (k : ℕ) (S : Space V) : RealCanon G k (S.map j) ↔ RealCanon F k S :=
    QuadricCore.carrier_map_iff j hj hform k S
  have mem (T) (hT : T ∈ Y.image fun S => S.map j) : RealCanon G f T := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    exact (car f S).mpr (hY.mem_carrier S hS)
  have grow (n : ℕ) : R ^ n ≤ (2*R) ^ n := Nat.pow_le_pow_left (by omega) n
  refine ⟨mem, card_image_le.trans (hY.size.trans (grow _)), ?_⟩
  intro l hfl hl J hJ
  rcases eq_or_lt_of_le hfl with rfl | hlt
  · rw [Nat.sub_self, pow_zero, ← card_singleton J]
    apply card_le_card
    intro T hT
    obtain ⟨hT, hle⟩ := mem_inside.mp hT
    exact mem_singleton.mpr (QuadricCore.Carrier.eq_of_le_of_same_order (mem T hT) hJ hs hle)
  rw [card_inside_map j hj]
  let T := J.comap j
  by_cases hin : J ≤ j.range
  · have eq : T.map j = J := map_comap_eq_self hin
    have hc : RealCanon F l T := (car l T).mp (eq.symm ▸ hJ)
    exact (hY.cap l hlt.le hl T hc).trans (grow _)
  · have hr : finrank ℝ T = finrank ℝ ↥(j.range ⊓ J) := calc
      _ = finrank ℝ (T.map j) := (T.equivMapOfInjective j hj).finrank_eq
      _ = _ := congrArg (fun L : Space W => finrank ℝ L) (map_comap_eq j J)
    have hltJ := Submodule.finrank_lt_finrank_of_lt (inf_lt_right.mpr hin)
    have hJr : finrank ℝ J ≤ l+2 := by rcases hJ with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have cut : CanonicalBill.RankCut F l T := Or.inl (by omega)
    have hsF : F.IsSymm := ⟨fun x y => (hform x y).symm.trans ((hs.eq ..).trans (hform y x))⟩
    calc
      _ ≤ 2 * R^(l-f) := CanonicalBill.canonical_inside hsF hR hY hl cut
      _ ≤ (2*R)^(l-f) := by
        rw [mul_pow]
        apply Nat.mul_le_mul_right
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ l-f)

end Blue

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {P B e f R : ℕ} {Q : QuadraticForm ℝ V} {X X0 : Finset (Space (Dual V))} {Y : Finset (Space V)}

open Classical in
/-- The blue image of any completion is good at the common lifted radius `2*R`. -/
theorem pad_blue_good [FiniteDimensional ℝ V] (C : Model P B e Q X) (hR : 1 ≤ R)
    (hY : Good (RealCanon (associated Q)) B f R Y) :
    Good (RealCanon (associated C.Q')) B f (2*R) (Y.image fun S => S.map C.j) :=
  good_blue_map C.j C.inj ⟨associated_isSymm ℝ C.Q'⟩ C.form hR hY

/-- Recovery makes the red label map injective on the actual original labels. -/
theorem pad_lift_injOn (C : Model P B e Q X) : Set.InjOn C.lift (X : Set (Space (Dual V))) := by
  intro U hU T hT h
  exact (C.recover U hU).symm.trans ((congrArg (Submodule.map C.pi) h).trans (C.recover T hT))

/-- Orthogonality to an embedded blue space is exactly annihilation by the projected
covector space, for an arbitrary test space in the completion. -/
theorem pad_perp_map_iff (C : Model P B e Q X) (T : Space C.W) (S : Space V) :
    Perp (associated C.Q') T (S.map C.j) ↔ Annihilates (T.map C.pi) S := by
  rw [perp_iff, annihilates_iff]
  constructor
  · rintro h _ ⟨w, hw, rfl⟩ s hs
    exact (C.pair w s).symm.trans (h w hw _ (Submodule.mem_map_of_mem hs))
  · rintro h w hw _ ⟨s, hs, rfl⟩
    exact (C.pair w s).trans (h _ (Submodule.mem_map_of_mem hw) s hs)

/-- Equivalence of the true incidence predicates on original labels. -/
theorem pad_lift_perp_iff (C : Model P B e Q X) {U : Space (Dual V)} (hU : U ∈ X) (S : Space V) :
    Perp (associated C.Q') (C.lift U) (S.map C.j) ↔ Annihilates U S := by
  rw [pad_perp_map_iff, C.recover U hU]

open Classical in
/-- The image of the true flag set is exactly the true flag set of the images. -/
theorem pad_flags_image (C : Model P B e Q X) (hsub : X0 ⊆ X) (Y : Finset (Space V)) :
    (flags Annihilates X0 Y).image (fun z => (C.lift z.1, z.2.map C.j)) =
      flags (Perp (associated C.Q')) (X0.image C.lift) (Y.image fun S => S.map C.j) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨⟨U,S⟩, hUS, rfl⟩ := mem_image.mp hz
    obtain ⟨hU, hS, ha⟩ := mem_flags.mp hUS
    exact mem_flags.mpr ⟨mem_image_of_mem _ hU, mem_image_of_mem _ hS,
      (pad_lift_perp_iff C (hsub hU) S).mpr ha⟩
  · intro hz
    obtain ⟨hL, hT, hp⟩ := mem_flags.mp hz
    obtain ⟨U, hU, hu⟩ := mem_image.mp hL
    obtain ⟨S, hS, hs⟩ := mem_image.mp hT
    refine mem_image.mpr ⟨(U,S), mem_flags.mpr ⟨hU, hS, ?_⟩, Prod.ext hu hs⟩
    exact (pad_lift_perp_iff C (hsub hU) S).mp (by rwa [hu, hs])

open Classical in
/-- Neither color identifies labels of flags. -/
theorem pad_flags_card (C : Model P B e Q X) (hsub : X0 ⊆ X) (Y : Finset (Space V)) :
    (flags Annihilates X0 Y).card =
      (flags (Perp (associated C.Q')) (X0.image C.lift) (Y.image fun S => S.map C.j)).card := by
  rw [← pad_flags_image C hsub]
  symm
  apply card_image_of_injOn
  intro z hz z' hz' h
  exact Prod.ext (pad_lift_injOn C (hsub (mem_flags.mp hz).1) (hsub (mem_flags.mp hz').1)
    (congrArg Prod.fst h)) (map_injective_of_injective C.inj (congrArg Prod.snd h))

variable [FiniteDimensional ℝ V]

open Classical in
/-- On every true maximal null, at least one lifted population is bounded at the
*original* radius one order below budget. No goodness of the lifted red is used. -/
theorem pad_maxNull_alternative (C : Model P B e Q X) (he : e < P) (hf : f < B)
    (hdim : finrank ℝ V = P+B+1) (hR : 1 ≤ R) (hX : Good LinearCarrier P e R X)
    (hY : Good (RealCanon (associated Q)) B f R Y) (hsub : X0 ⊆ X)
    (M : Space C.W) (hM : MaxNull (associated C.Q') B M) :
    (inside (X0.image C.lift) M).card ≤ R^(P-e-1) ∨
      (inside (Y.image fun S => S.map C.j) M).card ≤ 2 * R^(B-f-1) := by
  classical
  let T := M.map C.pi
  by_cases ht : finrank ℝ T ≤ P
  · left
    rw [card_inside_image X0 C.lift ((pad_lift_injOn C).mono hsub)]
    calc
      _ ≤ (inside X T).card := card_le_card fun U hU => by
        obtain ⟨hu, hle⟩ := mem_filter.mp hU
        refine mem_inside.mpr ⟨hsub hu, ?_⟩
        rw [← C.recover U (hsub hu)]
        exact map_mono hle
      _ ≤ R^(P-1-e) := CanonicalBill.linear_inside hR hX (by omega) (by omega)
      _ = _ := by rw [show P-1-e = P-e-1 by omega]
  · right
    have hperp : Perp (associated C.Q') M ((M.comap C.j).map C.j) := (map_comap_le ..).trans hM.2
    have hco : M.comap C.j ≤ T.dualCoannihilator :=
      le_dualAnnihilator_iff_le_dualCoannihilator.mp ((pad_perp_map_iff C M _).mp hperp)
    have rank_sum : finrank ℝ T + finrank ℝ T.dualCoannihilator = P+B+1 :=
      (Subspace.finrank_add_finrank_dualCoannihilator_eq T).trans hdim
    have cut : CanonicalBill.RankCut (associated Q) (B-1) T.dualCoannihilator := Or.inl (by omega)
    rw [card_inside_map C.j C.inj]
    calc
      _ ≤ (inside Y T.dualCoannihilator).card := card_le_card fun S hS =>
        mem_inside.mpr ⟨(mem_inside.mp hS).1, (mem_inside.mp hS).2.trans hco⟩
      _ ≤ 2 * R^(B-1-f) := CanonicalBill.canonical_inside ⟨associated_isSymm ℝ Q⟩ hR hY (by omega) cut
      _ = _ := by rw [show B-1-f = B-f-1 by omega]

open Classical in
/-- There is no simultaneously rich maximal null, irrespective of the red lift's caps. -/
theorem pad_no_double_rich (C : Model P B e Q X) (hPB : P ≤ B) (he : e < P) (hf : f < B)
    (hdim : finrank ℝ V = P+B+1) (hR : 1 ≤ R) (hX : Good LinearCarrier P e R X)
    (hY : Good (RealCanon (associated Q)) B f R Y) (hsub : X0 ⊆ X)
    (M : Space C.W) (hM : MaxNull (associated C.Q') B M) :
    ¬ (Rich (X0.image C.lift) (B-(B-P+e)) (2*R) 4 M ∧
      Rich (Y.image fun S => S.map C.j) (B-f) (2*R) 4 M) := by
  rintro ⟨hx,hy⟩
  unfold Rich at hx hy
  rw [show B-(B-P+e) = P-e by omega] at hx
  have grow (n : ℕ) : R ^ n ≤ (2*R) ^ n := Nat.pow_le_pow_left (by omega) n
  rcases pad_maxNull_alternative C he hf hdim hR hX hY hsub M hM with h | h
  · have := grow (P-e-1)
    omega
  · have := grow (B-f-1)
    omega

open Classical in
/-- Exact residual equality with the *ordinary* split flags, at threshold `4` and
radius `2*R`. Lifted red goodness is needed only to price this common count. -/
theorem pad_residual_eq (C : Model P B e Q X) (hPB : P ≤ B) (he : e < P) (hf : f < B)
    (hdim : finrank ℝ V = P+B+1) (hR : 1 ≤ R) (hX : Good LinearCarrier P e R X)
    (hY : Good (RealCanon (associated Q)) B f R Y) (hsub : X0 ⊆ X) :
    (flags Annihilates X0 Y).card =
      (ordinary (associated C.Q') B (B-P+e) f (2*R) 4 (X0.image C.lift) (Y.image fun S => S.map C.j)).card := by
  rw [pad_flags_card C hsub Y]
  apply congrArg Finset.card
  ext z
  simp only [ordinary, mem_flags]
  constructor
  · rintro ⟨hx,hy,hp⟩
    refine ⟨hx,hy,hp,?_⟩
    rintro ⟨M,hM,-,-,hr,hb⟩
    exact pad_no_double_rich C hPB he hf hdim hR hX hY hsub M hM ⟨hr,hb⟩
  · rintro ⟨hx,hy,hp,-⟩
    exact ⟨hx,hy,hp⟩

open Classical in
/-- Price the residual using just the split claim at the lifted orders. The constant
is uniform before the choice of ambient spaces, radius, families and completion.
Neither admissibility nor any restriction on `ε` is needed. -/
theorem pad_residual_price {P B e f : ℕ} {ε : ℝ} (hPB : P ≤ B) (he : e < P) (hf : f < B)
    (SClaim : SplitClaim RealCanon B (B-P+e) f 4 ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = P+B+1 → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X : Finset (Space (Dual V))) (Y : Finset (Space V)), Good LinearCarrier P e R X →
      Good (RealCanon (associated Q)) B f R Y → ∀ (C : Model P B e Q X) (X0 : Finset (Space (Dual V))),
      X0 ⊆ X → Good (RealCanon (associated C.Q')) B (B-P+e) (2*R) (X0.image C.lift) →
      ((flags Annihilates X0 Y).card : ℝ) ≤ K * price (P-e) (B-f) R ε := by
  classical
  obtain ⟨K, hK, bill⟩ := SClaim
  let t : ℝ := (((P-e+(B-f)-1 : ℕ) : ℝ) + ε)
  refine ⟨K * (2 : ℝ)^t, mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro V _ _ _ Q hdim R hR X Y hX hY C X0 hsub hgood
  have h := bill C.W C.Q' C.dim C.pos C.neg (2*R) (by omega) _ _ hgood (pad_blue_good C hR hY)
  rw [show B-(B-P+e) = P-e by omega] at h
  rw [pad_residual_eq C hPB he hf hdim hR hX hY hsub]
  refine h.trans_eq ?_
  change K * ((2*R : ℕ) : ℝ)^t = K * (2 : ℝ)^t * (R : ℝ)^t
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg R), mul_assoc]

end Erdos1083.Pad12
