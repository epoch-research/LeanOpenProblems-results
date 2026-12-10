import Submission.TwinRows
/-! Paired circumcircles. -/
namespace Erdos104.TwinRows
variable {F E K : Type*} [Field F] [Field E] [Field K]
def mapPt (f : F →+* E) (p : Pt F) : Pt E := (f p.1, f p.2)
theorem mapPt_injective (f : F →+* E) : Function.Injective (mapPt f) := fun _ _ h =>
  Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
theorem d_map (f : F →+* E) (a b : Pt F) : d (mapPt f a) (mapPt f b) = f (d a b) := by
  simp [d,mapPt]
theorem disc_map (f : F →+* E) (a b : Pt F) : disc (mapPt f a) (mapPt f b) = f (disc a b) := by
  simp [disc,d_map,map_ofNat]
theorem root_map (f : F →+* E) (q a b : Pt F) :
    root (mapPt f q) (mapPt f a) (mapPt f b) = f (root q a b) := by simp [root,mapPt,map_ofNat]
theorem Star.map (f : F →+* E) {a b c c' q r : Pt F} (h : Star a b c c' q r) :
    Star (mapPt f a) (mapPt f b) (mapPt f c) (mapPt f c') (mapPt f q) (mapPt f r) := by
  refine ⟨by simp [d_map,h.qa],by simp [d_map,h.qb],by simp [d_map,h.qc],by simp [d_map,h.ra],
    by simp [d_map,h.rb],by simp [d_map,h.rc],?_⟩
  simpa [mapPt,Prod.ext_iff] using congrArg (mapPt f) h.opp
theorem Star.of_map (f : F →+* E) {a b c c' q r : Pt F}
    (h : Star (mapPt f a) (mapPt f b) (mapPt f c) (mapPt f c') (mapPt f q) (mapPt f r)) :
    Star a b c c' q r := by
  have one (x y : Pt F) (hd : d (mapPt f x) (mapPt f y) = 1) : d x y = 1 :=
    f.injective ((d_map _ _ _).symm.trans (hd.trans (map_one f).symm))
  exact ⟨one _ _ h.qa, one _ _ h.qb, one _ _ h.qc,one _ _ h.ra,one _ _ h.rb,one _ _ h.rc,
    mapPt_injective f (by simpa [mapPt,Prod.ext_iff] using h.opp)⟩
theorem Fits.map (f : F →+* E) {a b c c' : Pt F} (h : Fits a b c c') :
    Fits (mapPt f a) (mapPt f b) (mapPt f c) (mapPt f c') := by
  obtain ⟨q,r,h⟩ := h
  exact (h.map f).fits
theorem Clean.of_map (f : F →+* E) {a a' c c' g g' : Pt F}
    (h : Clean (mapPt f a) (mapPt f a') (mapPt f c) (mapPt f c') (mapPt f g) (mapPt f g')) :
    Clean a a' c c' g g' := fun x y z hx hy hz => by
  simpa only [(mapPt_injective f).eq_iff] using
    h _ _ _ ⟨hx.1.map f,hx.2.map f⟩ ⟨hy.1.map f,hy.2.map f⟩ ⟨hz.1.map f,hz.2.map f⟩
def Over (S : Subfield K) (a : Pt K) := a.1 ∈ S ∧ a.2 ∈ S
theorem Over.mono {S T : Subfield K} {a : Pt K} (h : Over S a) (ht : S≤T) : Over T a :=
  ⟨ht h.1, ht h.2⟩
theorem disc_mem {S : Subfield K} {a c : Pt K} (ha : Over S a) (hc : Over S c) : disc a c ∈ S := by
  have hh := S.mul_mem (S.sub_mem ha.1 hc.1) (S.sub_mem ha.2 hc.2)
  exact S.mul_mem hh (S.sub_mem hh (ofNat_mem S 4))
section charZero
variable [CharZero K]
theorem over_of_root {S : Subfield K} {a c q : Pt K} (ha : Over S a) (hc : Over S c)
    (hne : a ≠ c) (hqa : d q a=1) (hqc : d q c=1) (hroot : root q a c ∈ S) : Over S q := by
  have hgap := (coord_ne_of_hit hne hqa hqc).2
  have hs : (root q a c / (c.2-a.2) + a.1 + c.1) / 2 = q.1 := by
    unfold root
    rw [mul_div_cancel_right₀ _ hgap]
    ring
  have hfst : q.1 ∈ S := hs ▸ S.div_mem (S.add_mem (S.add_mem (S.div_mem hroot (S.sub_mem hc.2 ha.2)) ha.1) hc.1) (ofNat_mem S 2)
  have hk : (q.1-a.1)⁻¹=q.2-a.2 := inv_eq_of_mul_eq_one_right hqa
  exact ⟨hfst,by simpa only [hk,sub_add_cancel] using S.add_mem (S.inv_mem (S.sub_mem hfst ha.1)) ha.2⟩
end charZero
section galois
variable [Algebra F K] [IsGalois F K]
private theorem either_sq {s t : K} {d e : F}
    (hs : s^2=algebraMap F K d) (ht : t^2=algebraMap F K e)
    (h2 : ∀ σ τ : K ≃ₐ[F] K, (σ s,σ t)=(s,t) ∨ (τ s,τ t)=(s,t) ∨ (σ s,σ t)=(τ s,τ t)) :
    IsSquare d ∨ IsSquare e ∨ IsSquare (d*e) := by
  have one (u : K) (c : F) (hu : u^2=algebraMap F K c) (h : ∀ σ : K ≃ₐ[F] K, σ u=u) : IsSquare c := by
    obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed u).mpr h
    exact ⟨v, (algebraMap F K).injective (by rw [← pow_two, map_pow,hv,hu])⟩
  by_cases h : ∀ σ : K ≃ₐ[F] K, σ s=s
  · exact Or.inl (one s d hs h)
  by_cases h' : ∀ σ : K ≃ₐ[F] K, σ t=t
  · exact Or.inr (Or.inl (one t e ht h'))
  push Not at h h'
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ,hτ⟩ := h'
  have heq := ((h2 σ τ).resolve_left (fun hh => hσ (congrArg Prod.fst hh))).resolve_left
    (fun hh => hτ (congrArg Prod.snd hh))
  have hσ' : σ t ≠ t := fun h => hτ ((congrArg Prod.snd heq).symm.trans h)
  have neg (e : K ≃ₐ[F] K) (x : K) (y : F) (h : x^2=algebraMap F K y) (hn : e x ≠ x) : e x= -x := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp _).resolve_left hn
    rw [← map_pow,h,e.commutes]
  refine Or.inr (Or.inr (one (s*t) (d*e) (by rw [mul_pow,hs,ht,map_mul]) (fun g => ?_)))
  rcases (h2 σ g).resolve_left (fun hh => hσ (congrArg Prod.fst hh)) with hg | hg
  · exact (map_mul ..).trans (congrArg (fun w : K×K => w.1*w.2) hg)
  · rw [map_mul, ← show σ s * σ t = g s * g t from congrArg (fun w : K×K => w.1*w.2) hg, neg σ s d hs hσ, neg σ t e ht hσ', neg_mul_neg]
theorem Clean.square_galois {a a' c c' g g' : Pt F} {b q r : Pt K}
    (h : Star (mapPt (algebraMap F K) a) b (mapPt (algebraMap F K) c) (mapPt (algebraMap F K) c') q r)
    (h' : Fits (mapPt (algebraMap F K) a') b (mapPt (algebraMap F K) g) (mapPt (algebraMap F K) g'))
    (ac : a≠c) (ac' : a≠c') (ab : mapPt (algebraMap F K) a≠b)
    (bc : b≠mapPt (algebraMap F K) c) (bc' : b≠mapPt (algebraMap F K) c')
    (hclean : Clean (mapPt (algebraMap F K) a) (mapPt (algebraMap F K) a') (mapPt (algebraMap F K) c)
      (mapPt (algebraMap F K) c') (mapPt (algebraMap F K) g) (mapPt (algebraMap F K) g')) :
    IsSquare (disc a c) ∨ IsSquare (disc a c') ∨ IsSquare (disc a c * disc a c') := by
  let f := algebraMap F K
  let u := fun σ : K ≃ₐ[F] K => mapPt σ.toRingEquiv.toRingHom
  have fix (σ : K ≃ₐ[F] K) (p : Pt F) : u σ (mapPt f p) = mapPt f p := Prod.ext (σ.commutes _) (σ.commutes _)
  have hσ (σ : K ≃ₐ[F] K) : Star (mapPt f a) (u σ b) (mapPt f c) (mapPt f c') (u σ q) (u σ r) := by
    rw [← fix σ a, ← fix σ c, ← fix σ c']; exact h.map σ.toRingEquiv.toRingHom
  have hσ' (σ : K ≃ₐ[F] K) : Fits (mapPt f a') (u σ b) (mapPt f g) (mapPt f g') := by
    rw [← fix σ a', ← fix σ g, ← fix σ g']; exact h'.map σ.toRingEquiv.toRingHom
  let s := root q (mapPt f a) (mapPt f c)
  let t := root r (mapPt f a) (mapPt f c')
  apply either_sq (s:=s) (t:=t) ((root_sq h.qa h.qc).trans (disc_map ..)) ((root_sq h.ra h.rc).trans (disc_map ..))
  intro σ τ
  have maps (ν : K ≃ₐ[F] K) : (ν s, ν t) = (root (u ν q) (mapPt f a) (mapPt f c), root (u ν r) (mapPt f a) (mapPt f c')) := by
    apply Prod.ext
    · change ν s = root _ _ _
      rw [← fix ν a, ← fix ν c]; exact (root_map ν.toRingEquiv.toRingHom q (mapPt f a) (mapPt f c)).symm
    · change ν t = root _ _ _
      rw [← fix ν a, ← fix ν c']; exact (root_map ν.toRingEquiv.toRingHom r (mapPt f a) (mapPt f c')).symm
  have out {b₁ b₂ q₁ q₂ r₁ r₂ : Pt K}
      (ha₁ : Star (mapPt f a) b₁ (mapPt f c) (mapPt f c') q₁ r₁)
      (ha₂ : Star (mapPt f a) b₂ (mapPt f c) (mapPt f c') q₂ r₂)
      (hne₁ : mapPt f a ≠ b₁) (hne₂ : b₁≠mapPt f c) (hne₃ : b₁≠mapPt f c') (hb : b₁=b₂) :
      (root q₁ (mapPt f a) (mapPt f c), root r₁ (mapPt f a) (mapPt f c'))=
      (root q₂ (mapPt f a) (mapPt f c), root r₂ (mapPt f a) (mapPt f c')) := by
    subst b₂
    have hq := unique_center hne₁ ((mapPt_injective f).ne ac) hne₂ ⟨ha₂.qa,ha₂.qb,ha₂.qc⟩ ⟨ha₁.qa,ha₁.qb,ha₁.qc⟩
    have hr := unique_center hne₁ ((mapPt_injective f).ne ac') hne₃ ⟨ha₂.ra,ha₂.rb,ha₂.rc⟩ ⟨ha₁.ra,ha₁.rb,ha₁.rc⟩
    rw [hq, hr]
  have act_ab (ν : K ≃ₐ[F] K) : mapPt f a ≠ u ν b := by rw [← fix ν a]; exact (mapPt_injective _).ne ab
  have act_bc (ν : K ≃ₐ[F] K) (p : Pt F) (hb : b≠mapPt f p) : u ν b ≠ mapPt f p := by
    rw [← fix ν p]; exact (mapPt_injective _).ne hb
  rw [maps σ,maps τ]
  rcases hclean (u σ b) b (u τ b) ⟨(hσ σ).fits,hσ' σ⟩ ⟨h.fits,h'⟩ ⟨(hσ τ).fits,hσ' τ⟩ with h₁|h₂|h₃
  · exact Or.inl (out (hσ σ) h (act_ab σ) (act_bc σ _ bc) (act_bc σ _ bc') h₁)
  · exact Or.inr (Or.inl (out (hσ τ) h (act_ab τ) (act_bc τ _ bc) (act_bc τ _ bc') h₂.symm))
  · exact Or.inr (Or.inr (out (hσ σ) (hσ τ) (act_ab σ) (act_bc σ _ bc) (act_bc σ _ bc') h₃))
end galois
end Erdos104.TwinRows
