import Submission.D.Patch

/-! Small nonconstant configurations on an implicit patch have additive labels. -/
noncomputable section
namespace Erdos104.D
namespace Linear

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : System} {L : Triple V →L[ℝ] V × Triple ℝ}

/-- If there is no split then all three partial linear images of a kernel
configuration are constant. At a zero base edge they must all vanish. -/
lemma kernel_zero (hs : ¬ splits E) (hL : Sees L) (e₀ : E) (a b c : ℕ → V)
    (h0 : paint a b c e₀ = 0) (hk : ∀ e : E, L (paint a b c e) = 0)
    (e : E) : paint a b c e = 0 := by
  let X := fun i => L (a i, 0, 0)
  let Y := fun i => L (0, b i, 0)
  let Z := fun i => L (0, 0, c i)
  have ht : ∀ g : StrongDual ℝ (V × Triple ℝ),
      g (X e.val.1) = 0 ∧ g (Y e.val.2.1) = 0 ∧ g (Z e.val.2.2) = 0 := by
    intro g
    let A := fun i => g (X i)
    let B := fun i => g (Y i)
    let C := fun i => -g (Z i)
    have hl : labels A B C E := by
      intro f hf
      change g (X f.1) + g (Y f.2.1) = -g (Z f.2.2)
      rw [← add_eq_zero_iff_eq_neg, ← map_add, ← map_add]
      have heq : X f.1 + Y f.2.1 + Z f.2.2 = L (paint a b c f) := by
        simp [X, Y, Z, ← map_add, paint]
      rw [heq, hk ⟨f, hf⟩, map_zero]
    have hcard : (E.image (tag A B C)).card ≤ 1 :=
      le_of_not_gt fun h => hs ⟨A, B, C, hl, h⟩
    have heq := Finset.card_le_one.mp hcard _ (Finset.mem_image_of_mem _ e.property)
      _ (Finset.mem_image_of_mem _ e₀.property)
    have hx : a e₀.val.1 = 0 := congrArg Prod.fst h0
    have hy : b e₀.val.2.1 = 0 := congrArg (fun u => u.2.1) h0
    have hz : c e₀.val.2.2 = 0 := congrArg (fun u => u.2.2) h0
    simpa [tag, A, B, C, X, Y, Z, fst, mid, lst, hx, hy, hz, Prod.mk_zero_zero] using heq
  refine Prod.ext ((hL _).1 ?_) (Prod.ext ((hL _).2.1 ?_) ((hL _).2.2 ?_))
  · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g => (ht g).1
  · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g => (ht g).2.1
  · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g => (ht g).2.2

/-- The finite-dimensional space of edge differences based at `e₀`. -/
def based (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (e₀ : E) :
    Submodule ℝ (E → Triple V) where
  carrier := {d | d e₀ = 0 ∧ ∃ a b c, ∀ e : E, d e = paint a b c e}
  zero_mem' := ⟨rfl, 0, 0, 0, fun _ => rfl⟩
  add_mem' := by
    rintro d u ⟨hd, a, b, c, hd'⟩ ⟨hu, x, y, z, hu'⟩
    refine ⟨by rw [Pi.add_apply, hd, hu, add_zero], a + x, b + y, c + z, fun e => ?_⟩
    rw [Pi.add_apply, hd', hu']
    rfl
  smul_mem' := by
    rintro k d ⟨hd, a, b, c, hd'⟩
    refine ⟨by rw [Pi.smul_apply, hd, smul_zero], k • a, k • b, k • c, fun e => ?_⟩
    rw [Pi.smul_apply, hd']
    rfl

variable [FiniteDimensional ℝ V]

/-- On this space `L` applied edgewise is injective, hence bounded below. -/
lemma separation (hs : ¬ splits E) (hL : Sees L) (e₀ : E) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ based V e₀, (∀ e : E, ‖L (d e)‖ ≤ t * ‖d e‖) → d = 0 := by
  let A : based V e₀ →ₗ[ℝ] (E → V × Triple ℝ) :=
    { toFun := fun d e => L (d.val e)
      map_add' := fun _ _ => funext fun _ => map_add L _ _
      map_smul' := fun _ _ => funext fun _ => map_smul L _ _ }
  have hinj : LinearMap.ker A = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun d hd => ?_
    obtain ⟨h0, a, b, c, he⟩ := d.property
    have hk : ∀ e : E, L (paint a b c e) = 0 := by
      intro e
      rw [← he]
      exact congrFun hd e
    apply Subtype.ext
    funext e
    exact (he e).trans (kernel_zero hs hL e₀ a b c ((he e₀).symm.trans h0) hk e)
  obtain ⟨K, hK, hA⟩ := A.exists_antilipschitzWith hinj
  have hK' : 0 < (K : ℝ) := hK
  let t := (1 / 2 : ℝ) / K
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, fun d hd hb => ?_⟩
  have hbound : ‖A ⟨d, hd⟩‖ ≤ t * ‖d‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    exact (hb e).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm d e) ht.le)
  have hh : ‖d‖ ≤ 1 / 2 * ‖d‖ := calc
    ‖d‖ ≤ (K : ℝ) * ‖A ⟨d, hd⟩‖ := hA.le_mul_norm (map_zero A) ⟨d, hd⟩
    _ ≤ (K : ℝ) * (t * ‖d‖) := mul_le_mul_of_nonneg_left hbound hK'.le
    _ = 1 / 2 * ‖d‖ := by rw [← mul_assoc, show (K : ℝ) * t = 1 / 2 from mul_div_cancel₀ _ hK'.ne']
  exact norm_le_zero_iff.mp (by linarith)

variable {S : Set (Triple V)}
open Metric

/-- Strict differentiability makes each linearized difference small compared
with the difference itself. Separation then forces all differences to vanish. -/
lemma local_rigidity (h : Patch S) (hs : ¬ splits E) (e₀ : E) (p : S) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b c : ℕ → V,
      (∀ e ∈ E, paint a b c e ∈ S) → (∀ e ∈ E, paint a b c e ∈ ball p.val r) →
      ∀ e ∈ E, ∀ f ∈ E, paint a b c e = paint a b c f := by
  obtain ⟨F, L, hF, hL, hzero⟩ := h.2 p p.property
  obtain ⟨t, ht, hsep⟩ := separation hs hL e₀
  obtain ⟨r, hr, hest⟩ := Metric.eventually_nhds_iff.mp (hF.isLittleO.def ht)
  refine ⟨r, hr, fun a b c hS hb => ?_⟩
  let q := paint a b c e₀
  let d : E → Triple V := fun e => paint a b c e - q
  have hd : d ∈ based V e₀ :=
    ⟨sub_self q, fun i => a i - q.1, fun i => b i - q.2.1, fun i => c i - q.2.2, fun _ => rfl⟩
  have hd0 : d = 0 := by
    apply hsep d hd
    intro e
    have hdist : dist (paint a b c e, q) (p.val, p.val) < r := by
      rw [Prod.dist_eq]
      exact max_lt (hb e e.property) (hb e₀ e₀.property)
    have hq : F q = 0 := hzero _ (hS e₀ e₀.property)
    simpa only [d, hzero _ (hS e e.property), hq, sub_zero, zero_sub, norm_neg]
      using hest hdist
  have hq : ∀ e ∈ E, paint a b c e = q :=
    fun e he => sub_eq_zero.mp (congrFun hd0 ⟨e, he⟩)
  exact fun e he f hf => (hq e he).trans (hq f hf).symm

/-- A Lebesgue number gives one scale for all configurations on a fixed system. -/
lemma fixed_scale (h : Patch S) (E : System) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b c : ℕ → V,
      (∀ e ∈ E, paint a b c e ∈ S) →
      (∀ e ∈ E, ∀ f ∈ E, dist (paint a b c e) (paint a b c f) < ε) →
      ¬ (∀ e ∈ E, ∀ f ∈ E, paint a b c e = paint a b c f) → splits E := by
  by_cases hs : splits E
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ => hs⟩
  by_cases hE : E.Nonempty
  · let e₀ : E := ⟨hE.choose, hE.choose_spec⟩
    choose r hr hrig using local_rigidity h hs e₀
    let U := fun p : S => ball p.val (r p)
    have hcover : S ⊆ ⋃ p, U p := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
    obtain ⟨ε, hε, hcov⟩ := lebesgue_number_lemma_of_metric h.1
      (show ∀ p, IsOpen (U p) from fun _ => isOpen_ball) hcover
    refine ⟨ε, hε, fun a b c hS hd hne => ?_⟩
    obtain ⟨p, hp⟩ := hcov _ (hS e₀ e₀.property)
    exact (hne (hrig p a b c hS fun e he => hp (hd e he e₀ e₀.property))).elim
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
    exact ⟨1, one_pos, fun _ _ _ _ _ hne => (hne (by simp)).elim⟩

/-- Renumber one set of vertices by positions in its sorted list. -/
lemma encode {M : ℕ} (s : Finset ℕ) (hs : s.card ≤ M) :
    ∃ r d : ℕ → ℕ, ∀ i ∈ s, r i ∈ Finset.range M ∧ d (r i) = i := by
  let r := fun i => s.sort.idxOf i
  have hi : Set.InjOn r ↑s := fun _ hx _ _ =>
    (List.idxOf_inj ((Finset.mem_sort _).mpr hx)).mp
  refine ⟨r, Function.invFunOn r ↑s, fun i h => ⟨Finset.mem_range.mpr ?_,
    hi.leftInvOn_invFunOn h⟩⟩
  exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr h))
    ((Finset.length_sort _).le.trans hs)

def box (M : ℕ) : System := Finset.range M ×ˢ Finset.range M ×ˢ Finset.range M

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma compress {M : ℕ} (hE : N E ≤ M) (a b c : ℕ → V) :
    ∃ p : Paint, E.image p.showAt ⊆ box M ∧
      ∃ x y z : ℕ → V, ∀ e ∈ E, paint x y z (p.showAt e) = paint a b c e := by
  obtain ⟨ha, hbc⟩ := max_le_iff.mp hE
  obtain ⟨hb, hc⟩ := max_le_iff.mp hbc
  obtain ⟨r, u, hr⟩ := encode _ ha
  obtain ⟨s, v, hs⟩ := encode _ hb
  obtain ⟨t, w, ht⟩ := encode _ hc
  let p : Paint := ⟨r, s, t⟩
  have hr' := fun e (he : e ∈ E) => hr _ (Finset.mem_image_of_mem fst he)
  have hs' := fun e (he : e ∈ E) => hs _ (Finset.mem_image_of_mem mid he)
  have ht' := fun e (he : e ∈ E) => ht _ (Finset.mem_image_of_mem lst he)
  refine ⟨p, ?_, a ∘ u, b ∘ v, c ∘ w, fun e he => ?_⟩
  · intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_product.mpr ⟨(hr' e he).1,
      Finset.mem_product.mpr ⟨(hs' e he).1, (ht' e he).1⟩⟩
  · exact Prod.ext (congrArg a (hr' e he).2)
      (Prod.ext (congrArg b (hs' e he).2) (congrArg c (ht' e he).2))

lemma pullback (p : Paint) (hs : splits (E.image p.showAt)) : splits E := by
  obtain ⟨a, b, c, hl, hc⟩ := hs
  rw [Finset.image_image] at hc
  exact ⟨a ∘ p.a, b ∘ p.b, c ∘ p.c,
    fun e he => hl (p.showAt e) (Finset.mem_image_of_mem _ he), hc⟩

end Linear

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem tiny_split {S : Set (Triple V)} (h : Patch S) (M : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {E : System} (a b c : ℕ → V),
      N E ≤ M → (∀ e ∈ E, paint a b c e ∈ S) →
      (∀ e ∈ E, ∀ f ∈ E, dist (paint a b c e) (paint a b c f) < ε) →
      ¬ (∀ e ∈ E, ∀ f ∈ E, paint a b c e = paint a b c f) → splits E := by
  choose ε hε hsplit using Linear.fixed_scale h
  obtain ⟨E₀, _, hmin⟩ := (Linear.box M).powerset.exists_min_image ε
    (Finset.powerset_nonempty _)
  refine ⟨ε E₀, hε E₀, ?_⟩
  intro E a b c hN hS hd hn
  obtain ⟨p, hp, x, y, z, hpaint⟩ := Linear.compress hN a b c
  have hle := hmin _ (Finset.mem_powerset.mpr hp)
  apply Linear.pullback p
  apply hsplit _ x y z
  · intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    rw [hpaint e he]
    exact hS e he
  · intro u hu v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
    rw [hpaint e he, hpaint f hf]
    exact (hd e he f hf).trans_le hle
  · intro hconst
    apply hn
    intro e he f hf
    rw [← hpaint e he, ← hpaint f hf]
    exact hconst _ (Finset.mem_image_of_mem _ he) _ (Finset.mem_image_of_mem _ hf)

end Erdos104.D
