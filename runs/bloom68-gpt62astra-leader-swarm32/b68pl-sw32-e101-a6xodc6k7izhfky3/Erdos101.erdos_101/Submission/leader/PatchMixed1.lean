import Submission.FreqPatchWeb1
import Submission.SceneActual1
import Submission.SpatialPath15

namespace Erdos101.PatchMixed1
open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {K V A E L J : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem catalogue (W : Seed.Ordinal.Web L E) (P : W.Params) (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    (B : MixedScene1.Web K V A J) (S : ℕ → Finset J) (ev : J → E)
    (hs : ∀ᶠ r : ℕ in atTop, ∀ e ∈ S r, ev e ∈ W.freqSquare r)
    (hi : ∀ᶠ r : ℕ in atTop, Set.InjOn ev (S r : Set J)) (pick : L → Option A)
    (hslot : ∀ i e, ∃ l ∈ W.rows (ev e), pick l = some (B.row i e))
    (hcap : ∀ᶠ r : ℕ in atTop, B.CapOn (eraseNone ((W.squareCatalog P r).image pick))) :
    ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset A, B.CapOn C ∧ C.card ≤ c*r ∧
      k*((S r).filter (fun e => ¬ B.Hit C e)).card ≤ r^2 := by
  intro k hk
  have hslots i e : some (B.row i e) ∈ (W.rows (ev e)).image pick := mem_image.mpr (hslot i e)
  obtain ⟨c,hc⟩ := W.locations_hcat P T hD S ev hs hi pick (fun i e => some (B.row i e)) hslots
    (fun C => B.CapOn (eraseNone C)) hcap k hk
  refine ⟨c, hc.mono ?_⟩
  rintro r ⟨C,h₁,h₂,h₃⟩
  refine ⟨eraseNone C,h₁,(card_eraseNone_le C).trans h₂,(Nat.mul_le_mul_left _ (card_le_card ?_)).trans h₃⟩
  intro e he
  obtain ⟨he,hmiss⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, fun hh => hmiss (fun i => mem_eraseNone.mpr (hh i))⟩

abbrev Site := ℤ × ℤ
abbrev Q (r : ℕ) := SpanPath15.box 0 r

theorem square_ne (r : ℕ) : (Q r).Nonempty := ⟨0,SpanPath15.mem_own _ _⟩

theorem square_size (r : ℕ) : r^2 ≤ (Q r).card := by
  rw [Q, SpanPath15.box_card]; apply Nat.pow_le_pow_left; omega

def patch (hot : Site → Prop) (r : ℕ) : Finset {z // hot z} := (Q r).subtype hot
@[simp] theorem mem_patch {hot : Site → Prop} {r : ℕ} {z : {x // hot x}} : z ∈ patch hot r ↔ z.val ∈ Q r :=
  Finset.mem_subtype

theorem square_catalogue (W : Seed.Ordinal.Web L E) (P : W.Params) (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    {hot : Site → Prop} (B : MixedScene1.Web K V A {z // hot z}) (ev : {z // hot z} → E)
    (hx : ∀ e, (W.pos (ev e)).re = (e.val.1 : ℝ)) (hy : ∀ e, (W.pos (ev e)).im = (e.val.2 : ℝ))
    (pick : L → Option A) (hslot : ∀ i e, ∃ l ∈ W.rows (ev e), pick l = some (B.row i e))
    (hcap : ∀ᶠ r : ℕ in atTop, B.CapOn (eraseNone ((W.squareCatalog P r).image pick))) :
    ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset A, B.CapOn C ∧ C.card ≤ c*r ∧
      k*((patch hot r).filter (fun e => ¬ B.Hit C e)).card ≤ r^2 := by
  refine catalogue W P T hD B (patch hot) ev (.of_forall ?_) (.of_forall fun _ => Set.injOn_of_injective ?_) pick hslot hcap
  · intro r e he
    have h := mem_patch.mp he
    rw [W.mem_freqSquare,hx,hy,abs_le,abs_le]
    simp only [Q,SpanPath15.mem_box,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add] at h
    exact_mod_cast h
  · intro x y hxy
    apply Subtype.ext; apply Prod.ext
    · exact_mod_cast ((hx x).symm.trans ((congrArg (fun e => (W.pos e).re) hxy).trans (hx y)))
    · exact_mod_cast ((hy x).symm.trans ((congrArg (fun e => (W.pos e).im) hxy).trans (hy y)))

theorem uniform_real [Infinite K] (σ : K →+* ℝ) (B : MixedScene1.Web K V A J) (S : ℕ → Finset J)
    (hcat : ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset A, B.CapOn C ∧ C.card ≤ c*r ∧
      k*((S r).filter (fun e => ¬ B.Hit C e)).card ≤ r^2) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ r in atTop, ∀ U : Submodule K V, (((S r).filter (B.Mixed U)).card : ℝ) ≤ t*(r:ℝ)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/t)
  have hk' : 0 < (k:ℝ) := (one_div_pos.mpr ht).trans hk
  have h1 := (div_lt_iff₀ ht).mp hk
  filter_upwards [B.uniform_mixed DirectionEnd1.verifiedSpatial σ S hcat k (by exact_mod_cast hk')] with r hr U
  let c := ((S r).filter (B.Mixed U)).card
  have h₂ : (k:ℝ)*c < (r:ℝ)^2 := by exact_mod_cast hr U
  calc (c:ℝ) = 1*c := (one_mul _).symm
       _ ≤ ((k:ℝ)*t)*c := mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg _)
       _ = t*((k:ℝ)*c) := by ring
       _ ≤ t*(r:ℝ)^2 := mul_le_mul_of_nonneg_left h₂.le ht.le

variable {Ω I : Type*} {N : Ω → Type*} {d : ℕ}

theorem model_mixed [Infinite K] (σ : K →+* ℝ) (C : SpatialPath15.Model Ω K I N d) (ω : Ω)
    (B : MixedScene1.Web K V A (C.Live ω))
    (hcat : ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ F : Finset A, B.CapOn F ∧ F.card ≤ c*r ∧
      k*((patch (C.hot ω) r).filter (fun e => ¬ B.Hit F e)).card ≤ r^2)
    (M : V →ₗ[K] (Fin d → K)) (role : C.Live ω → I → Fin 4)
    (hray : ∀ e i, ∃ t : K, t ≠ 0 ∧ C.q ω (C.row ω e.val i) = t • M (B.q (B.row (role e i) e)))
    (t : ℝ) (ht : 0 < t) : ∀ᶠ r : ℕ in atTop, ∀ S : Submodule K (Fin d → K),
      (((C.web ω).mixedSet (C.q ω) S (C.patch ω r)).card : ℝ) ≤ t*(r:ℝ)^2 := by
  filter_upwards [uniform_real σ B (patch (C.hot ω)) hcat t ht] with r hr S
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hr (S.comap M))
  intro e he
  obtain ⟨h,⟨⟨i,h₁⟩,j,h₂⟩⟩ := Finset.mem_filter.mp he
  have test (i : I) : C.q ω (C.row ω e.val i) ∈ S ↔ B.q (B.row (role e i) e) ∈ S.comap M := by
    obtain ⟨a,ha,hq⟩ := hray e i
    rw [hq,S.smul_mem_iff ha]; rfl
  refine Finset.mem_filter.mpr ⟨mem_patch.mpr (Finset.mem_subtype.mp h), ?_⟩
  exact ⟨⟨role e i,(test i).mp h₁⟩,role e j,fun hh => h₂ ((test j).mpr hh)⟩

theorem true_mixed [Infinite K] (σ : K →+* ℝ) (C : SpatialPath15.Model Ω K (Fin 4) N d) (ω : Ω)
    (B : MixedScene1.Web K (Fin d → K) A (C.Live ω))
    (hcat : ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ F : Finset A, B.CapOn F ∧ F.card ≤ c*r ∧
      k*((patch (C.hot ω) r).filter (fun e => ¬ B.Hit F e)).card ≤ r^2)
    (hq : ∀ e i, B.q (B.row i e) = C.q ω (C.row ω e.val i)) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ r : ℕ in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      (((C.web ω).mixedSet (C.q ω) S (C.patch ω r)).card : ℝ) ≤ t*(r:ℝ)^2 := by
  have h := model_mixed σ C ω B hcat LinearMap.id (fun _ i => i) (fun e i =>
    ⟨1,one_ne_zero,by simpa using (hq e i).symm⟩) t ht
  exact h.mono fun _ hr S _ => hr S

theorem position {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Infinite K] (σ : K →+* ℝ) {N : Ω → Type*} (C : SpatialPath15.Model Ω K (Fin 4) N d)
    (Z : SquareErgodic15.ZAction μ) (hm : C.MeasTests)
    (hc : ∀ g, ∀ᵐ ω ∂μ, C.Covariant g ω (Z.run g ω))
    (hg : ∀ᵐ ω ∂μ, ∀ x y, Relation.ReflTransGen (C.web ω).linked x y)
    (hs : ∀ᵐ ω ∂μ, Submodule.span K {v | ∃ y : C.Live ω, ∃ j, C.q ω ((C.web ω).row y j) = v} = ⊤)
    (hweb : ∀ᵐ ω ∂μ, ∃ (L : Type*) (B : MixedScene1.Web K (Fin d → K) L (C.Live ω)),
      (∀ e i, B.q (B.row i e) = C.q ω (C.row ω e.val i)) ∧
      ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ F : Finset L, B.CapOn F ∧ F.card ≤ c*r ∧
        k*((patch (C.hot ω) r).filter (fun e => ¬ B.Hit F e)).card ≤ r^2) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω R):ℝ) ≤ ε*(R:ℝ)^2 := by
  apply C.position Z hm hc hg hs
  filter_upwards [hweb] with ω hw
  obtain ⟨_,B,hq,hcat⟩ := hw
  exact true_mixed σ C ω B hcat hq

end
end Erdos101.PatchMixed1
