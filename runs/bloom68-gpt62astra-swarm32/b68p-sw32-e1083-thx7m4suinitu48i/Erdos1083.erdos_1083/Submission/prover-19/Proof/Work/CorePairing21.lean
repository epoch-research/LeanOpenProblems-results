import FormalConjecturesUtil

/-!
.                       

                                                                                  
                                                                              
                                                                                       
                                                                                         
                                                                                          
                                                                                        
                                    
-/

namespace Erdos1083.CorePairing21

open Module Submodule LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (B : LinearMap.BilinForm k V) (L : Submodule k V)

/-- .                                                 -/
abbrev Y := B.orthogonal L

/-- .                                                              -/
abbrev Lsub := L.submoduleOf (Y B L)

/-- .                  -/
abbrev E1 := (Y B L) ⧸ Lsub B L

/-- .                                           -/
abbrev project := (Lsub B L).mkQ

/-- .                                                              -/
abbrev pullback (T : Submodule k (E1 B L)) := T.comap (project B L)

/-- .                                                                                     -/
noncomputable abbrev ell := finrank k L - finrank k (L ⊓ B.ker : Submodule k V)

theorem project_surjective : Function.Surjective (project B L) := (Lsub B L).mkQ_surjective

@[simp] theorem ker_project : (project B L).ker = Lsub B L := (Lsub B L).ker_mkQ

/-- .                                                                  -/
theorem project_eq_iff_sub_mem (x y : Y B L) :
    project B L x = project B L y ↔ (x : V) - (y : V) ∈ L :=
  Submodule.Quotient.eq (Lsub B L)

theorem project_eq_iff_exists_add (x y : Y B L) :
    project B L x = project B L y ↔ ∃ l : L, (x : V) = (y : V) + (l : V) := by
  rw [project_eq_iff_sub_mem]
  constructor
  · intro h
    exact ⟨⟨(x : V) - (y : V), h⟩, by simp⟩
  · rintro ⟨l, hl⟩
    simpa only [hl, add_sub_cancel_left] using l.property

/-- .                                                                                        
                                                             -/
def form (hSym : B.IsSymm) (hL : L ≤ Y B L) : LinearMap.BilinForm k (E1 B L) :=
  LinearMap.IsRefl.liftQ₂ (B.restrict (Y B L)) (Lsub B L) (hSym.restrict _).isRefl <| by
    change L.comap (Y B L).subtype ≤ _
    rw [← Submodule.range_inclusion L (Y B L) hL]
    rintro _ ⟨l, rfl⟩
    exact LinearMap.ext fun y ↦ y.property l l.property

variable {B L}

theorem form_project_project (hSym : B.IsSymm) (hL : L ≤ Y B L) (x y : Y B L) :
    form B L hSym hL (project B L x) (project B L y) = B x y := rfl

--                                                                                  
@[simp] theorem form_mk_mk (hSym : B.IsSymm) (hL : L ≤ Y B L) (x y : Y B L) :
    form B L hSym hL (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := rfl

theorem form_isSymm (hSym : B.IsSymm) (hL : L ≤ Y B L) : (form B L hSym hL).IsSymm := by
  constructor
  intro u v
  obtain ⟨x, rfl⟩ := project_surjective B L u
  obtain ⟨y, rfl⟩ := project_surjective B L v
  exact hSym.eq x y

/-- .                                             -/
theorem ker_le_Y (hSym : B.IsSymm) (L : Submodule k V) : B.ker ≤ Y B L := by
  rw [← BilinForm.orthogonal_top_eq_ker hSym.isRefl]
  exact BilinForm.orthogonal_le le_top

/-- .                                                                               -/
theorem comap_ker_form (hSym : B.IsSymm) (hL : L ≤ Y B L) :
    (form B L hSym hL).ker.comap (project B L) = (B.orthogonal (Y B L)).submoduleOf (Y B L) := by
  ext x
  constructor
  · intro hx y hy
    exact (hSym.eq y x).trans <| LinearMap.congr_fun
      (show form B L hSym hL (project B L x) = 0 from hx) (project B L ⟨y, hy⟩)
  · intro hx
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := project_surjective B L z
    exact (hSym.eq x y).trans (hx y y.property)

/-                                            -/

theorem finrank_Lsub (hL : L ≤ Y B L) : finrank k (Lsub B L) = finrank k L :=
  (Submodule.submoduleOfEquivOfLe hL).finrank_eq

section Finite

variable [FiniteDimensional k V]

/-- .                                                           -/
theorem orthogonal_Y (hSym : B.IsSymm) (L : Submodule k V) :
    B.orthogonal (Y B L) = L ⊔ B.ker := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le (BilinForm.le_orthogonal_orthogonal hSym.isRefl) (ker_le_Y hSym (Y B L)))
  have h₁ := BilinForm.finrank_add_finrank_orthogonal' (B := B) L
  have h₂ := BilinForm.finrank_add_finrank_orthogonal' (B := B) (Y B L)
  rw [inf_eq_right.mpr (ker_le_Y hSym L)] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq L B.ker
  simp only [Y] at h₂ ⊢
  omega

/-- .                                                                                      -/
theorem ker_form (hSym : B.IsSymm) (hL : L ≤ Y B L) :
    (form B L hSym hL).ker = (B.ker.submoduleOf (Y B L)).map (project B L) := by
  apply Submodule.comap_injective_of_surjective (project_surjective B L)
  rw [comap_ker_form hSym hL, orthogonal_Y hSym L,
    Submodule.submoduleOf_sup_of_le hL (ker_le_Y hSym L)]
  exact ((Lsub B L).comap_map_mkQ _).symm

/-- .                                                                                         -/
theorem finrank_range_domRestrict (B : LinearMap.BilinForm k V) (L : Submodule k V) :
    finrank k (B.domRestrict L).range = ell B L := by
  have h := (B.domRestrict L).finrank_range_add_finrank_ker
  rw [← L.finrank_map_subtype_eq, BilinForm.toLin_restrict_ker_eq_inf_ker] at h
  exact Nat.eq_sub_of_add_eq h

/-- .                                        -/
theorem finrank_Y_add_ell (B : LinearMap.BilinForm k V) (L : Submodule k V) :
    finrank k (Y B L) + ell B L = finrank k V := by
  have h := BilinForm.finrank_add_finrank_orthogonal' (B := B) L
  have hle := Submodule.finrank_mono (inf_le_left : L ⊓ B.ker ≤ L)
  unfold Y ell
  omega

theorem finrank_E1_add_finrank_L (hL : L ≤ Y B L) :
    finrank k (E1 B L) + finrank k L = finrank k (Y B L) := by
  rw [← finrank_Lsub hL]
  exact (Lsub B L).finrank_quotient_add_finrank

/-- .                                                       -/
theorem finrank_E1 (hL : L ≤ Y B L) :
    finrank k (E1 B L) = finrank k V - ell B L - finrank k L := by
  have := finrank_Y_add_ell B L
  have := finrank_E1_add_finrank_L hL
  omega

private theorem finrank_comap_surj {A A' : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup A'] [Module k A'] [FiniteDimensional k A] (p : A →ₗ[k] A')
    (hp : Function.Surjective p) (T : Submodule k A') :
    finrank k (T.comap p) = finrank k T + finrank k p.ker := by
  have hk : p.ker ≤ T.comap p := Submodule.comap_mono bot_le
  have h := (p.domRestrict (T.comap p)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hp, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hk).finrank_eq] at h
  exact h.symm

/-- .                                                                     -/
theorem finrank_pullback (hL : L ≤ Y B L) (T : Submodule k (E1 B L)) :
    finrank k (pullback B L T) = finrank k T + finrank k L := by
  rw [pullback, finrank_comap_surj _ (project_surjective B L), ker_project, finrank_Lsub hL]

/-- .                                                              -/
theorem finrank_ker_form_add (hSym : B.IsSymm) (hL : L ≤ Y B L) :
    finrank k (form B L hSym hL).ker + finrank k (B.ker ⊓ L : Submodule k V) = finrank k B.ker := by
  have h := finrank_pullback hL (form B L hSym hL).ker
  unfold pullback at h
  rw [comap_ker_form, orthogonal_Y hSym L,
    (Submodule.submoduleOfEquivOfLe (sup_le hL (ker_le_Y hSym L))).finrank_eq] at h
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L B.ker
  rw [inf_comm B.ker L]
  omega

theorem finrank_ker_form (hSym : B.IsSymm) (hL : L ≤ Y B L) :
    finrank k (form B L hSym hL).ker = finrank k B.ker - finrank k (B.ker ⊓ L : Submodule k V) :=
  Nat.eq_sub_of_add_eq (finrank_ker_form_add hSym hL)

/-- .                                                                       -/
theorem finrank_range_form_add (hSym : B.IsSymm) (hL : L ≤ Y B L) :
    finrank k (form B L hSym hL).range + 2 * ell B L = finrank k B.range := by
  have hY := finrank_Y_add_ell B L
  have hE := finrank_E1_add_finrank_L hL
  have hK := finrank_ker_form_add hSym hL
  rw [inf_comm B.ker L] at hK
  have h₁ := (form B L hSym hL).finrank_range_add_finrank_ker
  have h₂ := B.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono (inf_le_left : L ⊓ B.ker ≤ L)
  unfold ell at hY ⊢
  omega

end Finite

/-                                       -/

variable (B L)

theorem Lsub_le_pullback (T : Submodule k (E1 B L)) : Lsub B L ≤ pullback B L T :=
  (Lsub B L).le_comap_mkQ T

/-- .                                                                          -/
theorem pullback_map_project {S : Submodule k (Y B L)} (hS : Lsub B L ≤ S) :
    pullback B L (S.map (project B L)) = S :=
  ((Lsub B L).comap_map_mkQ S).trans (sup_eq_right.mpr hS)

/-- .                                                                    -/
def projectOn (T : Submodule k (E1 B L)) : pullback B L T →ₗ[k] T :=
  (project B L).restrict fun _ hx ↦ hx

theorem projectOn_surjective (T : Submodule k (E1 B L)) : Function.Surjective (projectOn B L T) := by
  rintro ⟨u, hu⟩
  obtain ⟨x, rfl⟩ := project_surjective B L u
  exact ⟨⟨x, hu⟩, rfl⟩

theorem ker_projectOn (T : Submodule k (E1 B L)) :
    (projectOn B L T).ker = (Lsub B L).submoduleOf (pullback B L T) := by
  rw [projectOn, LinearMap.ker_restrict, ker_project]
  rfl

variable {B L}

/-- .                                                                                        -/
theorem exists_diag_pullback_iff (hSym : B.IsSymm) (hL : L ≤ Y B L)
    (T : Submodule k (E1 B L)) (P : k → Prop) :
    (∃ x ∈ pullback B L T, P (B x x)) ↔ ∃ z ∈ T, P (form B L hSym hL z z) := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨project B L x, hx, h⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, rfl⟩ := project_surjective B L z
    exact ⟨x, hz, h⟩

/-- .                                                           -/
theorem pullback_le_orthogonal_iff (hSym : B.IsSymm) (hL : L ≤ Y B L)
    (T : Submodule k (E1 B L)) :
    pullback B L T ≤ (B.restrict (Y B L)).orthogonal (pullback B L T) ↔
      T ≤ (form B L hSym hL).orthogonal T := by
  constructor
  · intro h v hv u hu
    obtain ⟨y, rfl⟩ := project_surjective B L v
    obtain ⟨x, rfl⟩ := project_surjective B L u
    exact h (show y ∈ pullback B L T from hv) x hu
  · intro h y hy x hx
    exact h hy (project B L x) hx

/-- .                                                               -/
theorem ker_restrict_pullback (hSym : B.IsSymm) (hL : L ≤ Y B L) (T : Submodule k (E1 B L)) :
    ((B.restrict (Y B L)).restrict (pullback B L T)).ker =
      ((form B L hSym hL).restrict T).ker.comap (projectOn B L T) := by
  ext x
  constructor
  · intro hx
    apply LinearMap.ext
    intro u
    obtain ⟨y, rfl⟩ := projectOn_surjective B L T u
    exact LinearMap.congr_fun (show ((B.restrict (Y B L)).restrict (pullback B L T)) x = 0 from hx) y
  · intro hx
    exact LinearMap.ext fun y ↦ LinearMap.congr_fun
      (show ((form B L hSym hL).restrict T) (projectOn B L T x) = 0 from hx) (projectOn B L T y)

/-- .                                                                                       
                                                                                      -/
def HasCanonicalOrder [LinearOrder k] (C : LinearMap.BilinForm k V) (S : Submodule k V) (t : ℕ) : Prop :=
  (S ≤ C.orthogonal S ∧ finrank k S = t + 1) ∨
  ((∃ x ∈ S, 0 < C x x) ∧ (∃ x ∈ S, C x x < 0) ∧
    3 ≤ finrank k (C.restrict S).range ∧ finrank k S = t + 2)

variable [FiniteDimensional k V]

/-- .                                                                                 -/
theorem project_null_extension (hSym : B.IsSymm) (hL : L ≤ Y B L) {S : Submodule k V}
    (hLS : L ≤ S) (hS : S ≤ B.orthogonal S) (hd : finrank k S = finrank k L + 1) :
    let T := (S.submoduleOf (Y B L)).map (project B L)
    finrank k T = 1 ∧ T ≤ (form B L hSym hL).orthogonal T := by
  dsimp only
  have hSY : S ≤ Y B L := hS.trans (BilinForm.orthogonal_le hLS)
  have hinc : Lsub B L ≤ S.submoduleOf (Y B L) := Submodule.comap_mono hLS
  have hpre := pullback_map_project B L hinc
  constructor
  · have h := finrank_pullback hL ((S.submoduleOf (Y B L)).map (project B L))
    rw [hpre, (Submodule.submoduleOfEquivOfLe hSY).finrank_eq, hd, Nat.add_comm (finrank k L) 1] at h
    exact (Nat.add_right_cancel h).symm
  · rw [← pullback_le_orthogonal_iff hSym hL, hpre]
    exact fun _ hv u hu ↦ hS hv u hu

/-- .                                                                                 -/
theorem finrank_ker_restrict_pullback (hSym : B.IsSymm) (hL : L ≤ Y B L) (T : Submodule k (E1 B L)) :
    finrank k ((B.restrict (Y B L)).restrict (pullback B L T)).ker =
      finrank k ((form B L hSym hL).restrict T).ker + finrank k L := by
  rw [ker_restrict_pullback hSym hL, finrank_comap_surj _ (projectOn_surjective B L T), ker_projectOn,
    (Submodule.submoduleOfEquivOfLe (Lsub_le_pullback B L T)).finrank_eq, finrank_Lsub hL]

theorem finrank_range_restrict_pullback (hSym : B.IsSymm) (hL : L ≤ Y B L) (T : Submodule k (E1 B L)) :
    finrank k ((B.restrict (Y B L)).restrict (pullback B L T)).range =
      finrank k ((form B L hSym hL).restrict T).range := by
  have h := ((B.restrict (Y B L)).restrict (pullback B L T)).finrank_range_add_finrank_ker
  have h' := ((form B L hSym hL).restrict T).finrank_range_add_finrank_ker
  rw [finrank_ker_restrict_pullback hSym hL T, finrank_pullback hL T] at h
  omega

/-- .                                                                                   -/
theorem hasCanonicalOrder_pullback_iff [LinearOrder k] (hSym : B.IsSymm) (hL : L ≤ Y B L)
    (T : Submodule k (E1 B L)) (t : ℕ) :
    HasCanonicalOrder (B.restrict (Y B L)) (pullback B L T) (t + finrank k L) ↔
      HasCanonicalOrder (form B L hSym hL) T t := by
  have hd := finrank_pullback hL T
  have h₁ : finrank k (pullback B L T) = t + finrank k L + 1 ↔ finrank k T = t + 1 := by omega
  have h₂ : finrank k (pullback B L T) = t + finrank k L + 2 ↔ finrank k T = t + 2 := by omega
  unfold HasCanonicalOrder
  rw [pullback_le_orthogonal_iff hSym hL, h₁, h₂, finrank_range_restrict_pullback hSym hL T]
  exact or_congr Iff.rfl <| and_congr (exists_diag_pullback_iff hSym hL T (0 < ·)) <|
    and_congr (exists_diag_pullback_iff hSym hL T (· < 0)) Iff.rfl

end Erdos1083.CorePairing21
