import Submission.HeightCover14
import Submission.Block30
import Submission.RRExtend16


namespace Erdos101.RRCover16
open Erdos101.HeightCover14 Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

private def off (b : Fin 4) (i : Fin 3) : Fin 4 := b + i.succ
private theorem off_ne : ∀ (b : Fin 4) (i : Fin 3), off b i ≠ b := by decide
private theorem off_row : ∀ b, Function.Injective (off b) := by decide
private theorem off_col : ∀ (i : Fin 3) (b c : Fin 4), off b i = off c i → b = c := by decide


private theorem orient (G : Web ι) (R : Finset ι) (T : Finset (Finset ι))
    (hT : ∀ t ∈ T, t.card = 3 ∧ t ⊆ R ∧ ∃ e ∈ G.edges, t ⊆ e) :
    ∃ ed : (↥T) → Fin 3 → (↥R), (∀ t, Function.Injective (ed t)) ∧
      (∀ t i, (ed t i).val ∈ t.val) ∧
      ∀ i j, i ≠ j → Function.Injective (fun t => (ed t i, ed t j)) := by
  classical
  have supp (t : T) : ∃ p : G.edges, t.val ⊆ p.val := by
    obtain ⟨p,hp,ht⟩ := (hT t.val t.property).2.2
    exact ⟨⟨p,hp⟩,ht⟩
  choose p hp using supp
  let enum (e : G.edges) := (Finset.equivFinOfCardEq (G.four _ e.property)).symm
  let v (e : G.edges) (j : Fin 4) : ι := (enum e j).val
  have vinj (e : G.edges) : Function.Injective (v e) := Subtype.val_injective.comp (enum e).injective
  have vmem (e : G.edges) (i : Fin 4) : v e i ∈ e.val := (enum e i).property
  have omitOne (t : T) : ∃ b : Fin 4, v (p t) b ∉ t.val := by
    obtain ⟨y,hy,hyt⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show t.val.card < (p t).val.card by rw [(hT _ t.property).1,G.four _ (p t).property]; decide)
    exact ⟨(enum (p t)).symm ⟨y,hy⟩,by simpa [v] using hyt⟩
  choose b hb using omitOne
  have htEq (t : T) : t.val = (p t).val.erase (v (p t) (b t)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun eq => hb t (eq ▸ hx), hp t hx⟩
    · rw [Finset.card_erase_of_mem (vmem _ _),G.four _ (p t).property,(hT _ t.property).1]
  let label (t : T) (i : Fin 3) := v (p t) (off (b t) i)
  have labMem (t : T) (i : Fin 3) : label t i ∈ t.val := by
    rw [htEq t]
    exact Finset.mem_erase.mpr ⟨fun h => off_ne _ _ (vinj _ h),vmem _ _⟩
  have labInj (t : T) : Function.Injective (label t) := (vinj _).comp (off_row _)
  let ed (t : T) (i : Fin 3) : ↥R := ⟨label t i, (hT _ t.property).2.1 (labMem t i)⟩
  refine ⟨ed,fun t _ _ h => labInj t (congrArg (fun y : ↥R => y.val) h),labMem,?_⟩
  intro i j hij t u h
  have hi : label t i = label u i := congrArg (fun z : (↥R) × (↥R) => z.1.val) h
  have hj : label t j = label u j := congrArg (fun z : (↥R) × (↥R) => z.2.val) h
  have he : p t = p u := Subtype.ext <| G.unique (p t).property (p u).property ((labInj _).ne hij)
    (hp _ (labMem t i)) (hp _ (labMem t j)) (hi ▸ hp _ (labMem u i)) (hj ▸ hp _ (labMem u j))
  change v (p t) (off (b t) i) = v (p u) (off (b u) i) at hi
  rw [he] at hi
  have hmiss := off_col _ _ _ (vinj _ hi)
  exact Subtype.ext <| by rw [htEq t,htEq u,he,hmiss]

variable {F V W μ : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
  [AddCommGroup W] [Module ℝ W] [Fintype μ] [DecidableEq μ] [Nonempty μ]


theorem capture (G : Web ι) (H : F → ℝ) (P : ι → V) (s : ℝ) (K : ℕ)
    (B : ι → (μ → ℝ) →ₗ[ℝ] W) (hinj : ∀ i ∈ G.sites, Function.Injective (B i)) {r : ℕ}
    (hr : ∀ e ∈ G.edges, ∀ a : Fin 3 → ι, Function.Injective a → (∀ i, a i ∈ e) →
      Module.finrank ℝ (⨆ i, (B (a i)).range : Submodule ℝ W) ≤ r)
    (hdim : 2 * r ≤ 5 * Fintype.card μ)
    (desc : ∀ (S : Finset ι) (x : ι), (∃ z : μ → ℝ, z ≠ 0 ∧ ∃ w : ι → μ → ℝ,
      B x z = ∑ j ∈ S, B j (w j)) → Erdos101.HeightCover14.Rep H P S s x) :
    ∀ R ⊆ G.sites, ∀ T : Finset (Finset ι),
      (∀ t ∈ T, t.card = 3 ∧ t ⊆ R ∧ ∃ e ∈ G.edges, t ⊆ e) →
      G.sites.card^2 ≤ 4*K^2*T.card →
      ∃ A ⊆ R, A.card ≤ 80*K^2 ∧ ∃ Z ⊆ R, G.sites.card ≤ 24*K^2*Z.card ∧
        ∀ x ∈ Z, Erdos101.HeightCover14.Rep H P A s x := by
  classical
  intro R hR T hT hd
  by_cases h0 : G.sites.card = 0
  · exact ⟨∅,empty_subset _,by simp,∅,empty_subset _,by simp [h0],by simp⟩
  have hn := Nat.pos_of_ne_zero h0
  have hTpos : 0 < T.card := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    simp [he] at hd
    exact h0 (by simp [hd])
  obtain ⟨ed,hed,heMem,hePair⟩ := orient G R T hT
  have hRank (t : T) : Module.finrank ℝ (⨆ i, (B (ed t i).val).range : Submodule ℝ W) ≤ r := by
    obtain ⟨e,he,hsub⟩ := (hT _ t.property).2.2
    exact hr e he _ (Subtype.val_injective.comp (hed t)) (fun i => hsub (heMem t i))
  have hRG := Finset.card_le_card hR
  have hk : 20*Fintype.card (↥R)^2 < (80*K^2+1)*Fintype.card (↥T) := by
    simp only [Fintype.card_coe]
    calc
      _ ≤ 20*G.sites.card^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRG _)
      _ ≤ 20*(4*K^2*T.card) := Nat.mul_le_mul_left _ hd
      _ = (80*K^2)*T.card := by ring
      _ < _ := by rw [Nat.add_mul,one_mul]; omega
  obtain ⟨S,Z,hS,hZ,hCap⟩ := Erdos101.Block30.residual_maps (fun i : ↥R => B i.val)
    (fun i => hinj _ (hR i.property)) ed hePair hRank hdim hk
  simp only [Fintype.card_coe] at hZ
  have hZ' : G.sites.card ≤ 24*K^2*Z.card := by
    refine Nat.le_of_mul_le_mul_left ?_ hn
    calc
      _ = G.sites.card^2 := (sq _).symm
      _ ≤ 4*K^2*T.card := hd
      _ ≤ 4*K^2*(6*R.card*Z.card) := Nat.mul_le_mul_left _ hZ
      _ ≤ 4*K^2*(6*G.sites.card*Z.card) := by gcongr
      _ = _ := by ring
  let v : (↥R) ↪ ι := Function.Embedding.subtype (· ∈ R)
  have hsub (S' : Finset (↥R)) : S'.map v ⊆ R := by
    rintro _ hx
    obtain ⟨x,_,rfl⟩ := mem_map.mp hx
    exact x.property
  refine ⟨S.map v, hsub _, by rw [card_map]; omega, Z.map v, hsub _, by simpa using hZ', ?_⟩
  rintro _ hx
  obtain ⟨x,hxZ,rfl⟩ := mem_map.mp hx
  obtain ⟨z,hz,w,hw⟩ := hCap x hxZ
  apply desc
  refine ⟨z,hz,fun j => if h : j ∈ R then w ⟨j,h⟩ else 0,?_⟩
  simpa [v,Finset.sum_map] using hw


theorem full_cover_of_maps (G : Web ι) (H : F → ℝ) (P : ι → V) (K : ℕ) (L s C : ℝ)
    (hK : 0 < K) (h0 : H 0 ≤ s) (hL : 0 ≤ L) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hadd : ∀ v w, H (v+w) ≤ H v + H w + C) (hmul : ∀ v w, H (v*w) ≤ H v + H w)
    (hdeg : ∀ x ∈ G.sites, G.sites.card ≤ K * (G.star x).card) (he : EdgeCoeffs G H P L)
    (B : ι → (μ → ℝ) →ₗ[ℝ] W) (hinj : ∀ i ∈ G.sites, Function.Injective (B i)) {r : ℕ}
    (hr : ∀ e ∈ G.edges, ∀ a : Fin 3 → ι, Function.Injective a → (∀ i, a i ∈ e) →
      Module.finrank ℝ (⨆ i, (B (a i)).range : Submodule ℝ W) ≤ r)
    (hdim : 2 * r ≤ 5 * Fintype.card μ)
    (desc : ∀ (S : Finset ι) (x : ι), (∃ z : μ → ℝ, z ≠ 0 ∧ ∃ w : ι → μ → ℝ,
      B x z = ∑ j ∈ S, B j (w j)) → Erdos101.HeightCover14.Rep H P S s x) :
    ∃ J ⊆ G.sites, J.card ≤ (24*K^2)*(80*K^2) ∧
      ∀ x ∈ G.sites, Erdos101.HeightCover14.Rep H P J (4*s + 6*L + 3*C) x :=
  full_cover G H P K (24*K^2) (80*K^2) L s C (by positivity) h0 hL hs hC hadd hmul hdeg he
    (capture G H P s K B hinj hr hdim desc)

section FunctionField
open Erdos101 Erdos101.RRBlocks16 TauCeti TauCeti.AlgebraicGeometry
variable {k f Q : Type*} [Field k] [Field f] [Algebra k f] [Algebra k ℂ]
  [AddCommGroup Q] [Module f Q] [Module k Q] [IsScalarTower k f Q]


theorem function_field_cover (G : Web ι) (q : ι → Q) (hF : IsFunctionField k f)
    (hex : IsIntegrallyClosedIn k f) (p : Place k f) (K L : ℕ) (hK : 0 < K)
    (hdeg : ∀ x ∈ G.sites, G.sites.card ≤ K * (G.star x).card)
    (hq : ∀ i, q i ≠ 0)
    (hsep : ∀ x ∈ G.sites, ∀ y ∈ G.sites, x ≠ y → ∀ c : f, q x ≠ c • q y)
    (edgeC : EdgeCoeffs G (fun a => (height hF a : ℝ)) q L) :
    let s : ℕ := 18*genus k f + 16*L + 10*p.degree
    ∃ J ⊆ G.sites, J.card ≤ (24*K^2)*(80*K^2) ∧
      ∀ x ∈ G.sites, Erdos101.HeightCover14.Rep (fun a => (height hF a : ℝ)) q J (4*(s : ℝ) + 6*L) x := by
  classical
  let s : ℕ := 18*genus k f + 16*L + 10*p.degree
  let H (a : f) : ℝ := height hF a
  obtain ⟨m, hm, B, hB, htriple, hdesc⟩ := RRExtend16.complex_system hF hex p L q hq
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let r := 5*m/2
  have hdim : 2*r ≤ 5*Fintype.card (Fin m) := by
    rw [Fintype.card_fin, Nat.mul_comm 2]; exact Nat.div_mul_le_self _ _
  have hr (e : Finset ι) (he : e∈G.edges) (a : Fin 3 → ι) (inj : Function.Injective a)
      (ha : ∀ i, a i ∈ e) : Module.finrank ℝ (⨆ i, (B (a i)).range : Submodule ℝ (TensorProduct k ℂ Q)) ≤ r := by
    obtain ⟨u,v,hU,hV,eq⟩ := edgeC e he _ (ha 0) _ (ha 1) (inj.ne (by decide)) _ (ha 2)
    have hu : u ≠ 0 := by
      rintro rfl
      exact hsep _ (G.supported _ he (ha 2)) _ (G.supported _ he (ha 1)) (inj.ne (by decide)) v (by simpa using eq)
    have hv : v ≠ 0 := by
      rintro rfl
      exact hsep _ (G.supported _ he (ha 2)) _ (G.supported _ he (ha 0)) (inj.ne (by decide)) u (by simpa using eq)
    change (height hF u : ℝ) ≤ (L : ℝ) at hU
    change (height hF v : ℝ) ≤ (L : ℝ) at hV
    have h := htriple (a 0) (a 1) (a 2) (Units.mk0 u hu) (Units.mk0 v hv)
      (show height hF u ≤ L by exact_mod_cast hU) (show height hF v ≤ L by exact_mod_cast hV) eq
    rw [iSup_fin_three]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa only [Nat.mul_comm 2] using h)
  have descend (S : Finset ι) (x : ι) (h : ∃ z : Fin m → ℝ, z ≠ 0 ∧ ∃ w : ι → Fin m → ℝ,
      B x z = ∑ j ∈ S, B j (w j)) : Erdos101.HeightCover14.Rep H q S s x := by
    obtain ⟨c,hc,eq⟩ := hdesc S x h
    refine ⟨c,fun j _ => ?_, eq⟩
    change (height hF (c j) : ℝ) ≤ (s : ℝ)
    exact_mod_cast hc j
  have h0 : H 0 ≤ (s : ℝ) := by simp [H]
  have hadd (v w : f) : H (v+w) ≤ H v + H w + 0 := by
    simp only [H,add_zero]; exact_mod_cast height_add hF v w
  have hmul (v w : f) : H (v*w) ≤ H v + H w := by
    dsimp only [H]; exact_mod_cast height_mul hF v w
  simpa only [mul_zero,add_zero] using full_cover_of_maps G H q K L s 0 hK h0
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl hadd hmul hdeg edgeC B (fun i _ => hB i) hr hdim descend


theorem height_cover (G : Web ι) (q : ι → Q) (hF : IsFunctionField k f)
    (hex : IsIntegrallyClosedIn k f) (p : Place k f) (K L : ℕ) (hK : 0 < K)
    (hdeg : ∀ x ∈ G.sites, G.sites.card ≤ K * (G.star x).card)
    (hq : ∀ i, q i ≠ 0)
    (hsep : ∀ x ∈ G.sites, ∀ y ∈ G.sites, x ≠ y → ∀ c : f, q x ≠ c • q y)
    (hedge : ∀ e ∈ G.edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → ∀ z ∈ e,
      ∃ a b : f, height hF a ≤ L ∧ height hF b ≤ L ∧ q z = a • q x + b • q y) :
    ∃ J ⊆ G.sites, J.card ≤ 1920 * K^4 ∧ ∀ i ∈ G.sites, ∃ c : ι → f,
      (∀ j, height hF (c j) ≤ 72*genus k f+70*L+40*p.degree) ∧ q i = ∑ j ∈ J, c j • q j := by
  have edgeC : EdgeCoeffs G (fun a ↦ (height hF a : ℝ)) q L := by
    intro e he x hx y hy hxy z hz
    obtain ⟨a,b,ha,hb,eq⟩ := hedge e he x hx y hy hxy z hz
    exact ⟨a,b,by dsimp; exact_mod_cast ha,by dsimp; exact_mod_cast hb,eq⟩
  obtain ⟨J,hJ,hJc,hcover⟩ := function_field_cover G q hF hex p K L hK hdeg hq hsep edgeC
  refine ⟨J,hJ,by convert hJc using 1 <;> ring, fun i hi ↦ ?_⟩
  obtain ⟨c,hc,eq⟩ := hcover i hi
  let d j := if j ∈ J then c j else 0
  use d
  constructor
  · intro j
    by_cases hj : j ∈ J
    · simp only [d, if_pos hj]
      have hh := hc j hj
      dsimp only at hh
      have hnat : height hF (c j) ≤ 4*(18*genus k f+16*L+10*p.degree)+6*L := by exact_mod_cast hh
      omega
    · simp [d, hj]
  · exact eq.trans (sum_congr rfl fun j hj ↦ by simp [d,hj])

end FunctionField




end Erdos101.RRCover16
