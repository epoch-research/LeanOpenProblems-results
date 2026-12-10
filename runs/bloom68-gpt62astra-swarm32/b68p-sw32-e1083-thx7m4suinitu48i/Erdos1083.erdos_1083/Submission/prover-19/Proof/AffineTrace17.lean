import Submission.Proof.ConedPatch17
import Submission.Proof.Work.HighNull9

/-! .                                                                            

                                                                               
                                                                                
                                                                               
-/
namespace Erdos1083.ConedPatch17
noncomputable section
open Module LinearMap MvPolynomial ConeDep17 FlatDivisor
variable {σ : Type*} [Fintype σ] {s : Set (σ → ℝ)} {m h D P d : ℕ}
local notation "V₀" => (σ → ℝ)
local notation "V₁" => (Option σ → ℝ)

/-- .                                                                                  -/
abbrev OpenProjection (t : Set V₀) (j : ℕ) : Prop :=
  ∃ i : Fin j ↪ σ, (interior ((fun x : V₀ ↦ x ∘ i) '' t)).Nonempty

omit [Fintype σ] in
theorem OpenProjection.mono {t t' : Set V₀} {k : ℕ} (ht : OpenProjection t k) (hs : t ⊆ t') : OpenProjection t' k := by
  obtain ⟨i,hi⟩ := ht; exact ⟨i,hi.mono (interior_mono (Set.image_mono hs))⟩

/-- .                                               -/
def flatTrace (s : Set V₀) (L : Submodule ℝ V₁) : Set V₀ :=
  {x | x ∈ s ∧ gradeOne x ∈ L}

/-- .                                                                         
                                                                                  -/
def nullTrace (s : Set V₀) (L : Submodule ℝ V₁) (B : LinearMap.BilinForm ℝ V₁) : Set V₀ :=
  {x | x ∈ flatTrace s L ∧ B (gradeOne x) (gradeOne x) = 0}

omit [Fintype σ] in
theorem nullTrace_eq_flatTrace (B : LinearMap.BilinForm ℝ V₁) (L : Submodule ℝ V₁)
    (hs : ∀ x ∈ s, B (gradeOne x) (gradeOne x) = 0) : nullTrace s L B = flatTrace s L :=
  Set.ext fun x ↦ ⟨And.left,fun hx ↦ ⟨hx,hs x hx.1⟩⟩

private def proj (i : Fin m ↪ σ) : V₁ →ₗ[ℝ] (Fin m → ℝ) := LinearMap.funLeft ℝ ℝ (some ∘ i)

omit [Fintype σ] in
private theorem proj_image (i : Fin m ↪ σ) (t : Set V₀) :
    proj i '' (gradeOne '' t) = (fun x : V₀ ↦ x ∘ i) '' t := by
  rw [Set.image_image]; rfl

/-- .                                                                              
                                                      -/
theorem Data.full_flat (H : Data s h D P) (L : Submodule ℝ V₁) (hm : finrank ℝ L = m+1)
    (ht : OpenProjection (flatTrace s L) m) : ∀ v ∈ L, ∀ q ∈ H.eqs, eval v q = 0 := by
  obtain ⟨i,hi⟩ := ht
  let Z := gradeOne '' flatTrace s L
  have hL : Z ⊆ L := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
  let Z' := L.subtype ⁻¹' Z
  have he : (proj i).domRestrict L '' Z' = proj i '' Z := by
    ext z; exact ⟨fun ⟨v,hv,hv'⟩ ↦ ⟨v.val,hv,hv'⟩,fun ⟨v,hv,hv'⟩ ↦ ⟨⟨v,hL hv⟩,hv,hv'⟩⟩
  have hopen : (interior ((proj i).domRestrict L '' Z')).Nonempty := by rw [he]; exact proj_image i _ ▸ hi
  intro v hv q hq
  obtain ⟨d,hd⟩ := H.homogeneous q hq
  apply HighTrace17.normalized_flat L.subtype ((LinearMap.proj none : Dual ℝ V₁).domRestrict L)
    ((proj i).domRestrict L) hm Z' ?_ (.of_interior hopen) q hd ?_ ⟨v,hv⟩
  · intro z hz
    obtain ⟨w,_,heq⟩ := hz
    exact congrFun heq.symm none
  · intro z hz
    obtain ⟨w,hw,heq⟩ := hz
    change eval (L.subtype z) q = 0
    rw [← heq]; exact H.vanish w hw.1 q hq

/-- .                                                                     
                                                                                   -/
theorem Data.full_quad (H : Data s h D P) (B : LinearMap.BilinForm ℝ V₁) (hs : B.IsSymm)
    (L : Submodule ℝ V₁) (hm : finrank ℝ L = m) (hr : 3 ≤ finrank ℝ (B.restrict L).range)
    (ht : OpenProjection (nullTrace s L B) (m-2)) :
    ((∃ x ∈ L, 0 < B x x) ∧ ∃ x ∈ L, B x x < 0) ∧
      ∀ v ∈ L, B v v = 0 → ∀ q ∈ H.eqs, eval v q = 0 := by
  obtain ⟨i,hi⟩ := ht
  let Z := gradeOne '' nullTrace s L B
  have hL : Z ⊆ L := by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2
  have hQ : ∀ z ∈ Z, B z z = 0 := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
  have hopen : (interior (proj i '' Z)).Nonempty := by change (interior (proj i '' (gradeOne '' _))).Nonempty; rwa [proj_image]
  obtain ⟨⟨p,hp⟩,⟨n,hn⟩⟩ := JetSigns9.signs_of_high hs L hm hr (proj i) Z hL hQ hopen
  refine ⟨⟨⟨p.val,p.property,hp⟩,⟨n.val,n.property,hn⟩⟩,?_⟩
  intro v hv hv' q hq
  obtain ⟨d,hd⟩ := H.homogeneous q hq
  exact HighTrace17.real_submodule_full B hs L hm hr ⟨p.val,p.property,hp⟩ ⟨n.val,n.property,hn⟩
    (.proj none) (proj i) Z hL (by rintro _ ⟨x,_,rfl⟩; rfl) hQ hopen q hd
    (by rintro _ ⟨x,hx,rfl⟩; exact H.vanish x hx.1.1 q hq) v hv hv'

end
end Erdos1083.ConedPatch17
