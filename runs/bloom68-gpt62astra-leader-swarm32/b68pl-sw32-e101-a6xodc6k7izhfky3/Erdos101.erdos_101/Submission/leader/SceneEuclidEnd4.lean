import FormalConjecturesUtil

/-! The finite nonvisit terminal. Its only scene input is definitionally `Scene4.spatial`. -/
open Finset EuclideanGeometry Filter
noncomputable section
namespace Erdos101.SceneEuclidEnd4

private abbrev P := ℝ × ℝ
private abbrev V := P × ℝ
open Classical in
private def cap (S : Finset V) :=
  ∀ p v : V, (S.filter fun x ↦ ∃ t : ℝ, x = p + t • v).card ≤ 4
open Classical in
private def dircap (S : Finset V) :=
  ∀ l : V →ₗ[ℝ] ℝ, l ≠ 0 → (S.filter fun d ↦ l d = 0).card ≤ 4
private def adj (D : Finset V) (x y : V) := ∃ d ∈ D, ∃ t : ℝ, d ≠ 0 ∧ t ≠ 0 ∧ x-y = t • d
open Classical in
private abbrev spatial := ∀ K : ℕ, 0 < K → ∃ N, ∀ n ≥ N, ∀ X Y D : Finset V,
  X.card ≤ n → Y.card ≤ n → D.card ≤ n → cap X → cap Y → dircap D →
  K * ((X ×ˢ Y).filter fun e ↦ adj D e.1 e.2).card < n^2

private theorem cap_of_dircap {D : Finset V} (h : dircap D) : cap D := by
  classical
  intro p v
  let M := Submodule.span ℝ ({p,v} : Set V)
  have hd : ({p,v} : Finset V).card < Module.finrank ℝ V := card_le_two.trans_lt (by norm_num [V,P])
  obtain ⟨l,hl,hker⟩ := M.exists_le_ker_of_lt_top (span_lt_top_of_card_lt_finrank (by simpa using hd))
  apply (card_le_card ?_).trans (h l hl)
  intro x hx; obtain ⟨hx,t,rfl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,hker (M.add_mem (Submodule.subset_span (by simp))
    (M.smul_mem t (Submodule.subset_span (by simp))))⟩

private def xy : ℝ² ≃ₗ[ℝ] P :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)
private abbrev hom (p : ℝ²) : V := (xy p,1)
private abbrev euclRay (p : ℝ²) : Fin 3 → ℝ := ![p 0,p 1,1]

-- A homogeneous plane cuts the height-one chart in at most an affine line.
private theorem zero_collinear {l : V →ₗ[ℝ] ℝ} (hl : l ≠ 0) :
    Collinear ℝ {x : ℝ² | l (hom x) = 0} := by
  let Z := {x : ℝ² | l (hom x) = 0}
  change Collinear ℝ Z
  rcases Set.eq_empty_or_nonempty Z with h | ⟨p,hp⟩
  · rw [h]; exact collinear_empty ..
  let f := (l.comp (LinearMap.inl ℝ P ℝ)).comp xy.toLinearMap
  let c := l (0,1)
  have split (x : ℝ²) (z : ℝ) : l (xy x,z) = f x + z*c := by
    have he : (xy x,z) = (xy x,0) + z • ((0,1) : V) := by simp
    rw [he,map_add,map_smul]; rfl
  have hz {x} (hx : x ∈ Z) : f x + c = 0 := by simpa only [one_mul] using (split x 1).symm.trans hx
  have hf : f ≠ 0 := by
    intro he; have hc : c = 0 := by simpa [he] using hz hp
    apply hl; apply LinearMap.ext; rintro ⟨x,z⟩; simpa [he,hc] using split (xy.symm x) z
  have hle : vectorSpan ℝ Z ≤ f.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩; change f (x-p) = 0; rw [map_sub]; linarith only [hz hx,hz hp]
  have hd := (Module.Dual.finrank_ker_add_one_of_ne_zero hf).trans finrank_euclideanSpace_fin
  exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hle).trans (by omega))

private def lift {I : Type*} (p : I ↪ ℝ²) (s : I → ℝˣ) : I ↪ V :=
  ⟨fun i ↦ (s i : ℝ) • hom (p i), by
    intro i j h
    have hs : (s i : ℝ) = s j := by simpa [hom] using congrArg Prod.snd h
    change (s i : ℝ) • hom (p i) = (s j : ℝ) • hom (p j) at h
    rw [hs] at h
    exact p.injective (xy.injective (congrArg Prod.fst (smul_right_injective V (s j).ne_zero h)))⟩

private theorem lift_dircap {I : Type*} (T : Finset I) (p : I ↪ ℝ²) (s : I → ℝˣ)
    {host : Set ℝ²} (hCap : NonCollinearFor 5 host) (hp : ∀ i ∈ T, p i ∈ host) :
    dircap (T.map (lift p s)) := by
  classical
  intro l hl; rw [filter_map,card_map]; by_contra! hlt
  obtain ⟨A,hA,hfive⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  apply hCap (A.map p) ?_ (A.map p).finite_toSet (by simpa using hfive) ((zero_collinear hl).subset ?_)
  · intro x hx; obtain ⟨i,hi,rfl⟩ := mem_map.mp hx; exact hp i (mem_filter.mp (hA hi)).1
  · intro x hx; obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have hz : l ((s i : ℝ) • hom (p i)) = 0 := (mem_filter.mp (hA hi)).2
    change l (hom (p i)) = 0
    simpa only [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (s i).ne_zero] using hz

/-- The tag can be `Panel.static ∘ Panel.pin`; inactive or repeated tags need no injection. -/
theorem tag_card_le {η A : Type*} [Fintype A] (S : Finset η) (pin : η → A) (pt : A → ℝ²) :
    (S.image (pt ∘ pin)).card ≤ Fintype.card A := by
  classical
  rw [← image_image]; exact card_image_le.trans (card_le_univ _)

/-- Apply with the real switches from `Seeded.nonvisiting_flat` and the first two fields of
`Primary.gain_spec`. The threshold is uniform even over the types of the catalogs. -/
theorem flat_sparse (sparse : spatial) (K : ℕ) (hK : 0 < K) : ∃ N, ∀ n ≥ N,
    ∀ {η U W : Type*} [Fintype U] [Fintype W] (S : Finset η) (u : S → U) (v : S → W)
      (p : U ↪ ℝ²) (q : W ↪ ℝ²) (a : η → ℝ²) (host : Set ℝ²),
      Function.Injective (fun e ↦ (u e,v e)) → NonCollinearFor 5 host →
      (∀ i, p i ∈ host) → (∀ j, q j ∈ host) → (∀ e ∈ S, a e ∈ host) →
      Fintype.card U ≤ n → Fintype.card W ≤ n → (S.image a).card ≤ n →
      ∀ (F : U → ℝˣ) (G : W → ℝˣ) (g : η → ℝˣ), (∀ e : S, g e = F (u e) * G (v e)) →
      (∀ e : S, g e ≠ 1 ∧ ∀ j, euclRay (p (u e)) j - (g e : ℝ) * euclRay (q (v e)) j =
        (1 - (g e : ℝ)) * euclRay (a e) j) → K * S.card < n^2 := by
  classical
  obtain ⟨N,H⟩ := sparse K hK
  refine ⟨N,?_⟩; intro n hn η U W _ _ S u v p q a host huv hCap hp hq ha hU hW hA F G g hfg hg
  let x := lift p (fun i ↦ (F i)⁻¹)
  let y := lift q G
  let d := lift (Function.Embedding.refl ℝ²) (fun _ ↦ 1)
  have hd (z : ℝ²) : d z = hom z := one_smul ℝ _
  let D := (S.image a).map d
  have hcD : dircap D := lift_dircap _ _ _ hCap fun z hz ↦ by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz; exact ha e he
  have H' := H n hn (univ.map x) (univ.map y) D (by simpa using hU) (by simpa using hW)
    (by simpa [D] using hA) (cap_of_dircap (lift_dircap _ _ _ hCap fun i _ ↦ hp i))
    (cap_of_dircap (lift_dircap _ _ _ hCap fun j _ ↦ hq j)) hcD
  let b : S ↪ V × V := (⟨_,huv⟩ : S ↪ U × W).trans (x.prodMap y)
  suffices h : univ.map b ⊆ ((univ.map x) ×ˢ (univ.map y)).filter (fun e ↦ adj D e.1 e.2) by
    simpa only [card_map,card_univ,Fintype.card_coe] using (Nat.mul_le_mul_left K (card_le_card h)).trans_lt H'
  intro z hz; obtain ⟨e,_,rfl⟩ := mem_map.mp hz
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_map_of_mem x (mem_univ _),mem_map_of_mem y (mem_univ _)⟩,?_⟩
  let r : ℝ := ↑((F (u e))⁻¹)
  have hr : r ≠ 0 := ((F (u e))⁻¹).ne_zero
  have hmul : r * (g e : ℝ) = G (v e) := by simp [r,hfg e]
  have h1 : 1 - (g e : ℝ) ≠ 0 := sub_ne_zero.mpr fun he ↦ (hg e).1 (Units.ext he.symm)
  have he : hom (p (u e)) - (g e : ℝ) • hom (q (v e)) = (1 - (g e : ℝ)) • hom (a e) :=
    Prod.ext (Prod.ext ((hg e).2 0) ((hg e).2 1)) ((hg e).2 2)
  refine ⟨d (a e),mem_map_of_mem d (mem_image_of_mem a e.2),r*(1-(g e : ℝ)),?_,mul_ne_zero hr h1,?_⟩
  · rw [hd]; exact fun h ↦ one_ne_zero (congrArg Prod.snd h : (1 : ℝ) = 0)
  · rw [hd]; change r • hom (p (u e)) - (G (v e) : ℝ) • hom (q (v e)) = _
    simpa only [smul_sub,smul_smul,hmul] using congrArg (r • ·) he

/-- Filter terminal with the literal retained-set estimate (active row/column images, not whole
catalogs). No choice of a sequence of flat switches or retained sets is needed. -/
theorem nonvisit_false (sparse : spatial) {I : Type*} {l : Filter I} {K : ℕ} (hK : 0 < K)
    (n : I → ℕ) (grow : ∀ N, ∃ᶠ i in l, N ≤ n i)
    {η U W : I → Type*} [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (W i)]
    (A : ∀ i, Finset (η i)) (u : ∀ i, η i → U i) (v : ∀ i, η i → W i)
    (p : ∀ i, U i → ℝ²) (q : ∀ i, W i → ℝ²) (a : ∀ i, η i → ℝ²) (host : I → Set ℝ²)
    (g : ∀ i, η i → ℝˣ)
    (scene : ∀ᶠ i in l, Set.InjOn (fun e ↦ (u i e,v i e)) (A i) ∧ NonCollinearFor 5 (host i) ∧
      Set.InjOn (p i) ((A i).image (u i)) ∧ Set.InjOn (q i) ((A i).image (v i)) ∧
      Set.MapsTo (p i) ((A i).image (u i)) (host i) ∧ Set.MapsTo (q i) ((A i).image (v i)) (host i) ∧
      (∀ e ∈ A i, a i e ∈ host i) ∧ ((A i).image (u i)).card ≤ n i ∧ ((A i).image (v i)).card ≤ n i ∧
      ((A i).image (a i)).card ≤ n i ∧
      n i ^ 2 ≤ K * (A i).card ∧ ∀ e ∈ A i, g i e ≠ 1 ∧ ∀ j,
        euclRay (p i (u i e)) j - (g i e : ℝ) * euclRay (q i (v i e)) j = (1-(g i e : ℝ)) * euclRay (a i e) j)
    (keep : ∀ᶠ i in l, ∃ (F : U i → ℝˣ) (G : W i → ℝˣ) (S : Finset (η i)), S ⊆ A i ∧
      (A i).card^2 ≤ 3*((A i).image (u i)).card*((A i).image (v i)).card*S.card ∧
      ∀ e ∈ S, g i e = F (u i e) * G (v i e)) : False := by
  obtain ⟨N,H⟩ := flat_sparse sparse (3*K^2) (by positivity)
  obtain ⟨i,hn,hscene,F,G,S,hS,hs,hfg⟩ := ((grow N).and_eventually (scene.and keep)).exists
  obtain ⟨hi,hCap,jp,jq,hp,hq,ha,hU,hW,hA,hd,hg⟩ := hscene
  let x (e : S) : (A i).image (u i) := ⟨u i e,mem_image_of_mem _ (hS e.2)⟩
  let y (e : S) : (A i).image (v i) := ⟨v i e,mem_image_of_mem _ (hS e.2)⟩
  have hlt := H (n i) hn S x y ⟨_,jp.injective⟩ ⟨_,jq.injective⟩ (a i) (host i)
    (fun e f h ↦ Subtype.ext (hi (hS e.2) (hS f.2) (congrArg (Prod.map Subtype.val Subtype.val) h)))
    hCap (fun j ↦ hp j.2) (fun j ↦ hq j.2) (fun e he ↦ ha e (hS he)) (by simpa using hU) (by simpa using hW)
    ((card_le_card (image_subset_image hS)).trans hA) (fun j ↦ F j.val) (fun j ↦ G j.val) (g i)
    (fun e ↦ hfg e e.2) (fun e ↦ hg e (hS e.2))
  have hLR := Nat.mul_le_mul hU hW
  nlinarith only [Nat.mul_le_mul hd hd, Nat.mul_le_mul_left (K^2) hs, Nat.mul_le_mul_left (3*K^2*S.card) hLR,
    Nat.mul_lt_mul_of_pos_left hlt ((Nat.zero_le _).trans_lt hlt)]

end Erdos101.SceneEuclidEnd4
