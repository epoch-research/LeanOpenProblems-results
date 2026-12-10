import FormalConjecturesUtil

/-! .                                                

                                                                                  
                                                                                       
-/

noncomputable section
namespace Erdos1083.NullAdjacency16
open Submodule Module LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- .                  -/
abbrev IsNull (B : LinearMap.BilinForm ℝ E) (U : Submodule ℝ E) := U ≤ B.orthogonal U

/-- .                                                                           -/
structure Page (B : LinearMap.BilinForm ℝ E) (K : Submodule ℝ E) (e : ℕ) (U : Submodule ℝ E) : Prop where
  null : IsNull B U
  dim : finrank ℝ U = e+1
  meet : finrank ℝ (U ⊓ K : Submodule ℝ E) = e
  trans : ¬ U ≤ B.orthogonal K

/-- .                                            -/
def proj (B : LinearMap.BilinForm ℝ E) (K : Submodule ℝ E) : E →ₗ[ℝ] Dual ℝ (B.orthogonal K) :=
  (B.orthogonal K).dualRestrict.comp B

omit [FiniteDimensional ℝ E] in
@[simp] theorem proj_apply (B : LinearMap.BilinForm ℝ E) (K : Submodule ℝ E) (x : E) (y : B.orthogonal K) :
    proj B K x y = B x y := rfl

variable {B : LinearMap.BilinForm ℝ E} {K U V : Submodule ℝ E} {e : ℕ}

theorem ker_proj (hs : B.IsSymm) (hn : B.Nondegenerate) (K : Submodule ℝ E) :
    ker (proj B K) = K := by
  calc
    ker (proj B K) = B.orthogonal (B.orthogonal K) := by
      ext x
      constructor
      · intro hx y hy
        have h := LinearMap.congr_fun (mem_ker.mp hx) (⟨y, hy⟩ : B.orthogonal K)
        exact (hs.eq y x).trans h
      · intro hx
        apply mem_ker.mpr
        ext y
        exact (hs.eq x _).trans (hx y y.property)
    _ = K := LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl K

theorem proj_surjective (hn : B.Nondegenerate) (K : Submodule ℝ E) :
    Function.Surjective (proj B K) := by
  exact (LinearMap.dualMap_surjective_of_injective (B.orthogonal K).subtype_injective).comp
    (B.toDual hn).surjective

/-- .                                     -/
theorem rank_map_add_inf_ker {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F) (S : Submodule ℝ E) :
    finrank ℝ (S.map p) + finrank ℝ (S ⊓ ker p : Submodule ℝ E) = finrank ℝ S := by
  have h := (p.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq,
    map_comap_eq, range_subtype] at h
  exact h

theorem page_proj_rank (hs : B.IsSymm) (hn : B.Nondegenerate) (hp : Page B K e U) :
    finrank ℝ (U.map (proj B K)) = 1 := by
  have h := rank_map_add_inf_ker (proj B K) U
  rw [ker_proj hs hn, hp.meet, hp.dim] at h
  omega

private theorem sup_line_of_codim_one {S H : Submodule ℝ E} (hSH : S ≤ H)
    (hcod : finrank ℝ H = finrank ℝ S + 1) {x : E} (hx : x ∈ H) (hxs : x ∉ S) :
    S ⊔ ℝ ∙ x = H := by
  have hlt : S < S ⊔ ℝ ∙ x := lt_of_le_of_ne le_sup_left (by
    intro he
    have hx' : x ∈ S ⊔ ℝ ∙ x := (le_sup_right : (ℝ ∙ x) ≤ _) (mem_span_singleton_self x)
    exact hxs (he.symm ▸ hx'))
  exact eq_of_le_of_finrank_le (sup_le hSH (((span_singleton_le_iff_mem _ _).mpr hx))) (by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    omega)

/-- .                                               -/
theorem cross_ne_zero (hs : B.IsSymm) (hK : IsNull B K) (hKdim : finrank ℝ K = e+1)
    (hp : Page B K e U) {u k : E} (hu : u ∈ U) (huk : u ∉ K)
    (hk : k ∈ K) (hku : k ∉ U) : B u k ≠ 0 := by
  intro hzero
  let S := U ⊓ K
  have hSu : S ⊔ ℝ ∙ u = U := sup_line_of_codim_one inf_le_left
    (by change finrank ℝ U = finrank ℝ (U ⊓ K : Submodule ℝ E)+1; rw [hp.dim, hp.meet])
    hu (fun h => huk h.2)
  have hSk : S ⊔ ℝ ∙ k = K := sup_line_of_codim_one inf_le_right
    (by change finrank ℝ K = finrank ℝ (U ⊓ K : Submodule ℝ E)+1; rw [hKdim, hp.meet])
    hk (fun h => hku h.1)
  apply hp.trans
  rw [← hSu]
  refine sup_le (fun x hx y hy => hK hx.2 y hy) ((span_singleton_le_iff_mem _ _).mpr ?_)
  intro y hy
  rw [← hSk] at hy
  obtain ⟨s, hs', z, hz, rfl⟩ := mem_sup.mp hy
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
  simp [hp.null hu s hs'.1, hs.eq k u, hzero]

/-- .                                                                  -/
theorem null_on_sup (hs : B.IsSymm) (hK : IsNull B K) (hKdim : finrank ℝ K = e+1)
    (hp : Page B K e U) {x : E} (hx : x ∈ U ⊔ K) (hxx : B x x = 0) :
    x ∈ U ∨ x ∈ K := by
  obtain ⟨u, hu, k, hk, rfl⟩ := mem_sup.mp hx
  by_cases hku : k ∈ U
  · exact Or.inl (U.add_mem hu hku)
  by_cases huk : u ∈ K
  · exact Or.inr (K.add_mem huk hk)
  exfalso
  apply cross_ne_zero hs hK hKdim hp hu huk hk hku
  simp only [map_add, LinearMap.add_apply, hp.null hu u hu, hK hk k hk, hs.eq k u,
    add_zero, zero_add] at hxx
  linarith

omit [FiniteDimensional ℝ E] in
private theorem le_or_of_union {X Y Z : Submodule ℝ E}
    (h : ∀ z ∈ Z, z ∈ X ∨ z ∈ Y) : Z ≤ X ∨ Z ≤ Y := by
  by_contra! hno
  obtain ⟨u, hu, hux⟩ := SetLike.not_le_iff_exists.mp hno.1
  obtain ⟨v, hv, hvy⟩ := SetLike.not_le_iff_exists.mp hno.2
  have hy := (h u hu).resolve_left hux
  have hx := (h v hv).resolve_right hvy
  rcases h (u+v) (Z.add_mem hu hv) with hsum | hsum
  · exact hux (by simpa using X.sub_mem hsum hx)
  · exact hvy (by simpa using Y.sub_mem hsum hy)

theorem proj_inj_on_pages (hs : B.IsSymm) (hn : B.Nondegenerate) (hK : IsNull B K)
    (hKdim : finrank ℝ K = e+1) (hU : Page B K e U) (hV : Page B K e V)
    (heq : U.map (proj B K) = V.map (proj B K)) : U = V := by
  have hej := congrArg (Submodule.comap (proj B K)) heq
  rw [comap_map_eq, comap_map_eq, ker_proj hs hn] at hej
  have hsub : V ≤ U := (le_or_of_union (fun v hv => null_on_sup hs hK hKdim hU
    (hej ▸ (show v ∈ V ⊔ K from (le_sup_left : V ≤ V ⊔ K) hv)) (hV.null hv v hv))).resolve_right
      (fun hvk => hV.trans (hvk.trans hK))
  exact (eq_of_le_of_finrank_le hsub (by rw [hU.dim, hV.dim])).symm

omit [FiniteDimensional ℝ E] in
/-- .                                                                          -/
theorem perp_iff_proj_annihilates {S : Submodule ℝ E} (hS : S ≤ B.orthogonal K) :
    S ≤ B.orthogonal U ↔ U.map (proj B K) ≤ (S.submoduleOf (B.orthogonal K)).dualAnnihilator := by
  constructor
  · intro h _ hq
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hq
    exact (mem_dualAnnihilator _).mpr (fun s hs => h (show s.val ∈ S from hs) u hu)
  · intro hann s hs u hu
    have hab := (mem_dualAnnihilator (proj B K u)).mp (hann (mem_map_of_mem hu))
    exact hab ⟨s, hS hs⟩ hs

/-- .                                                                     -/
theorem ker_restrict_polar (hs : B.IsSymm) (hn : B.Nondegenerate) :
    ker (B.restrict (B.orthogonal K)) = K.submoduleOf (B.orthogonal K) := by
  ext x
  change (B.restrict (B.orthogonal K)) x = 0 ↔ x.val ∈ K
  exact (show (proj B K x.val = 0) ↔ x.val ∈ K by
    change x.val ∈ ker (proj B K) ↔ _
    rw [ker_proj hs hn])

omit [FiniteDimensional ℝ E] in
theorem proj_transverse (hs : B.IsSymm) (hK : IsNull B K) (hU : Page B K e U) :
    ¬ U.map (proj B K) ≤ (K.submoduleOf (B.orthogonal K)).dualAnnihilator := by
  intro hf
  apply hU.trans
  intro u hu k hk
  exact (hs.eq _ _).trans (((mem_dualAnnihilator (proj B K u)).mp
    (hf (mem_map_of_mem hu))) ⟨k, hK hk⟩ hk)

theorem preimage_rank (hs : B.IsSymm) (hn : B.Nondegenerate) (hKdim : finrank ℝ K = e+1)
    {l : ℕ} {L : Submodule ℝ (Dual ℝ (B.orthogonal K))} (hd : finrank ℝ L = l+1) :
    finrank ℝ (L.comap (proj B K)) = l+e+2 := by
  have hker : ker (proj B K) ≤ L.comap (proj B K) := fun u hu => by
    change proj B K u ∈ L
    rw [mem_ker.mp hu]
    exact L.zero_mem
  have h := rank_map_add_inf_ker (proj B K) (L.comap (proj B K))
  rw [map_comap_eq, range_eq_top.mpr (proj_surjective hn K), top_inf_eq,
    inf_eq_right.mpr hker, ker_proj hs hn, hd, hKdim] at h
  omega

theorem preimage_not_null (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hU : Page B K e U) {L : Submodule ℝ (Dual ℝ (B.orthogonal K))}
    (hc : U.map (proj B K) ≤ L) : ¬ IsNull B (L.comap (proj B K)) := by
  have hK : K ≤ L.comap (proj B K) := by
    intro u hu
    change proj B K u ∈ L
    have hk : u ∈ ker (proj B K) := by rwa [ker_proj hs hn]
    simp [mem_ker.mp hk]
  have hUle := map_le_iff_le_comap.mp hc
  intro hbad
  exact hU.trans (fun _ hu k hk => hbad (hUle hu) k (hK hk))

end Erdos1083.NullAdjacency16
