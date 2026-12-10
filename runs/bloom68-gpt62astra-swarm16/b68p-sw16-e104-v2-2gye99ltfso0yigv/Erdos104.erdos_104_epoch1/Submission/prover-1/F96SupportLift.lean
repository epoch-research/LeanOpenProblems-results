import Submission.F96SupportGeometry

/-!
# Fixed-degree support induction `3 → 2 → 1`

`three_to_one` takes an ordinary three-support power law and real geometric inputs
at each fixed degree. It produces both lower-support power laws on arbitrary physical
centers. The cutoff `polynomial_cutoff` on certified named marks is imported from
`F96SupportCharge`. This file also pays for a free site on the old support and
chooses a different visible pair on diameters instead of discarding those marks.
-/

noncomputable section
namespace Erdos104.F96SupportLift
open F96Cleanup F96Cleanup.Stars F96BadLabels F96WallPower PinTable Finset
open Classical in
attribute [local instance] propDecidable

variable {P R S : RoleTest} {C h : ℕ}

theorem PointPower.mono_test (power : PointPower P C h)
    (sub : ∀ a b c q, Ordinary a b c q → R a b c q → P a b c q) : PointPower R C h :=
  fun Q a b c n j hj large ha hb hc hg ok => power Q a b c n j hj large ha hb hc hg
    (fun q => sub _ _ _ _ (hg q) (ok q))

theorem PointPower.weaken (power : PointPower P C h) {C' h' : ℕ} (hC : C ≤ C') (hh : h ≤ h') :
    PointPower P C' h' := fun Q a b c n j hj large => power Q a b c n j hj
  ((Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos j) hh)).trans large)

theorem PointPower.cases_of (p : PointPower P C h) (r : PointPower R C h)
    (cases : ∀ a b c q, Ordinary a b c q → S a b c q → P a b c q ∨ R a b c q) :
    PointPower S (C*2^h) h := by
  classical
  intro Q a b c n j hj large ha hb hc hg hs
  let U := (univ : Finset Q)
  let H := U.filter fun i => P (a i) (b i) (c i) i.val
  let T := U.filter fun i => ¬P (a i) (b i) (c i) i.val
  have scale : C*(2*j+1)^h ≤ n := calc
    _ ≤ C*(2*(j+1))^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C*2^h*(j+1)^h := by rw [mul_pow]; ring
    _ ≤ n := large
  have lim (Y : Finset Q) (f : Q → ℂ) : (Y.image f).card ≤ (univ.image f).card :=
    card_le_card (image_subset_image (subset_univ _))
  have bound (Y : Finset Q) {X : RoleTest} (pow : PointPower X C h) (ok : ∀ i ∈ Y, X (a i) (b i) (c i) i.val) :
      2*j*Y.card ≤ n^2 := pow.on_marks Y a b c Subtype.val Subtype.val_injective.injOn (by omega) scale
    ((lim _ _).trans ha) ((lim _ _).trans hb) ((lim _ _).trans hc) (fun i _ => hg i) ok
  have hH := bound H p fun _ he => (mem_filter.mp he).2
  have hT := bound T r fun i hi => (cases _ _ _ _ (hg i) (hs i)).resolve_left (mem_filter.mp hi).2
  have split : H.card+T.card = U.card := card_filter_add_card_filter_not _
  have nQ : U.card = Q.card := by simp [U]
  rw [← nQ,← split,Nat.mul_add]
  nlinarith only [hH,hT]

theorem PointPower.swapBC (p : PointPower P C h) : PointPower (fun a b c q => P a c b q) C h := by
  intro Q a b c n j hj large ha hb hc hg ok
  apply p Q a c b n j hj large ha hc hb _ ok
  intro q
  obtain ⟨⟨ab,ac,bc⟩,qa,qb,qc⟩ := hg q
  exact ⟨⟨ac,ab,bc.symm⟩,qa,qc,qb⟩

theorem PointPower.swapAC (p : PointPower P C h) : PointPower (fun a b c q => P c b a q) C h := by
  intro Q a b c n j hj large ha hb hc hg ok
  apply p Q c b a n j hj large hc hb ha _ ok
  intro q
  obtain ⟨⟨ab,ac,bc⟩,qa,qb,qc⟩ := hg q
  exact ⟨⟨bc.symm,ac.symm,ab.symm⟩,qc,qb,qa⟩

def Supports (U V W : Set ℂ) : RoleTest := fun a b c _ => a ∈ U ∧ b ∈ V ∧ c ∈ W

def Ready (Γ Δ : Set ℂ) : RoleTest := fun a b c q => b ∈ Γ ∧ c ∈ Δ ∧ q ≠ a+b-q

private theorem off_power (d h g : ℕ) : ∃ p : ℕ, ∀ A C : ℕ, ∃ B : ℕ,
    ∀ {ι : Type*} (K : ι → Set ℂ) (Γ Δ : Set ℂ), FiniteCover Γ K → CircleBound Γ d → WallAt Γ A g →
    (∀ i, PointPower (Supports (K i) Γ Δ) C h) →
    PointPower (fun a b c q => Ready Γ Δ a b c q ∧ a ∉ Γ) B p := by
  obtain ⟨p,hp⟩ := sparsity d h g
  refine ⟨p,fun A C => ?_⟩
  obtain ⟨B,hB⟩ := hp A C
  refine ⟨B,fun K Γ Δ cover circles walls more Q a b c n j hj large ha hb hc hg ok => ?_⟩
  let D : Stars Q := ⟨univ,a,b,c,Subtype.val,fun i => a i+b i-i.val⟩
  have actual : Actual D := Actual.of_dist (fun i _ => (hg i).1) (fun i _ => (hg i).2)
    (fun _ _ => rfl) Subtype.val_injective.injOn
  have cert : D.Certified := Certified.of_alternate actual.genuine (fun i _ => (ok i).1.2.2)
    (fun _ hi => actual.other hi) actual.true_inj
  have supp : ∀ i ∈ D.es, D.b i ∈ Γ := fun i _ => (ok i).1.1
  have menu := circles.menu cert supp (fun i _ => (ok i).2)
  have next := next_of_pointPower actual _ more (fun i e _ he => ⟨he,(ok e).1.1,(ok e).1.2.1⟩)
  have power := hB D K n j cert menu (cover.on_marks supp) next
    (walls D n j actual.genuine actual.true_inj supp ha hb hc) large
  simpa only [D,card_univ,Fintype.card_coe] using power

theorem oriented_power (d h g : ℕ) : ∃ p : ℕ, ∀ A C : ℕ, ∃ B : ℕ,
    ∀ {ι : Type*} (K : ι → Set ℂ) (Γ Δ : Set ℂ), (∃ i, Γ ⊆ K i) →
    FiniteCover Γ K → CircleBound Γ d → WallAt Γ A g →
    (∀ i, PointPower (Supports (K i) Γ Δ) C h) → PointPower (Ready Γ Δ) B p := by
  obtain ⟨e,he⟩ := off_power d h g
  refine ⟨max e h,fun A C => ?_⟩
  obtain ⟨T,hT⟩ := he A C
  refine ⟨max T C*2^(max e h),fun K Γ Δ old cover circles walls more => ?_⟩
  obtain ⟨i,hi⟩ := old
  have off := (hT K Γ Δ cover circles walls more).weaken (le_max_left T C) (le_max_left e h)
  apply off.cases_of ((more i).weaken (le_max_right T C) (le_max_right e h))
  intro a b c q _ ok
  by_cases ha : a ∈ Γ
  · exact Or.inr ⟨hi ha,ok.1,ok.2.1⟩
  · exact Or.inl ⟨ok,ha⟩

def FixedGeometry (m H d A g : ℕ) : Prop := ∀ F : EquationOf m,
  CartesianCover F.val H ∧ CircleBound (locus F.val) d ∧ WallAt (locus F.val) A g

def ThreePower (m C h : ℕ) : Prop := ∀ F G H : EquationOf m,
  PointPower (Supports (locus F.val) (locus G.val) (locus H.val)) C h

def TwoPower (m C h : ℕ) : Prop := ∀ F G : EquationOf m,
  PointPower (Supports Set.univ (locus F.val) (locus G.val)) C h

def OnePower (m C h : ℕ) : Prop := ∀ F : EquationOf m,
  PointPower (Supports Set.univ (locus F.val) Set.univ) C h

private def up {m M : ℕ} (h : m ≤ M) (F : EquationOf m) : EquationOf M := ⟨F.val,F.property.1,F.property.2.trans h⟩

private theorem lifted_cover {F : Equation} {m H : ℕ} (h : CartesianCover F H) :
    FiniteCover (locus F) (carriers (max m H)) := by
  intro z x ne S hS
  obtain ⟨Q,hQ⟩ := h.finite z x ne S hS
  exact ⟨up (le_max_right m H) Q,hQ⟩

theorem two_of_three {m H d A g C h : ℕ} (geom : FixedGeometry m H d A g)
    (three : ThreePower (max m H) C h) : ∃ B p : ℕ, TwoPower m B p := by
  obtain ⟨p,hp⟩ := oriented_power d h g
  obtain ⟨B,hB⟩ := hp A C
  let widen := up (le_max_left m H)
  have ready (F G : EquationOf m) : PointPower (Ready (locus F.val) (locus G.val)) B p := by
    obtain ⟨cov,circ,wall⟩ := geom F
    exact hB (carriers (max m H)) _ _ ⟨widen F,fun _ hz => hz⟩ (lifted_cover cov) circ wall
      (fun Q => three Q (widen F) (widen G))
  refine ⟨B*2^p,p,fun F G => ?_⟩
  apply (ready F G).cases_of (ready G F).swapBC
  intro a b c q star ok
  by_cases ne : q ≠ a+b-q
  · exact Or.inl ⟨ok.2.1,ok.2.2,ne⟩
  · refine Or.inr ⟨ok.2.2,ok.2.1,fun hc => star.1.2.2 ?_⟩
    have hb := not_not.mp ne
    linear_combination hc - hb

theorem one_of_two {m H d A g C h : ℕ} (geom : FixedGeometry m H d A g)
    (two : TwoPower (max m H) C h) : ∃ B p : ℕ, OnePower m B p := by
  obtain ⟨p,hp⟩ := oriented_power d h g
  obtain ⟨B,hB⟩ := hp A C
  let widen := up (le_max_left m H)
  refine ⟨B*2^p,p,fun F => ?_⟩
  obtain ⟨cov,circ,wall⟩ := geom F
  have ready : PointPower (Ready (locus F.val) Set.univ) B p := by
    apply hB (carriers (max m H)) _ _ ⟨widen F,fun _ hz => hz⟩ (lifted_cover cov) circ wall
    intro Q
    exact (two (widen F) Q).swapAC.mono_test fun _ _ _ _ _ ok => ⟨Set.mem_univ _,ok.2.1,ok.1⟩
  apply ready.cases_of ready.swapAC
  intro a b c q star ok
  by_cases ne : q ≠ a+b-q
  · exact Or.inl ⟨ok.2.1,Set.mem_univ _,ne⟩
  · refine Or.inr ⟨ok.2.1,Set.mem_univ _,fun hc => star.1.2.1 ?_⟩
    have hb := not_not.mp ne
    linear_combination hc - hb

theorem three_to_one (g : ℕ) (geometry : ∀ m, ∃ H d A, FixedGeometry m H d A g)
    (base : ∀ m, ∃ C h, ThreePower m C h) :
    (∀ m, ∃ B p, TwoPower m B p) ∧ (∀ m, ∃ B p, OnePower m B p) := by
  have two (m : ℕ) : ∃ B p, TwoPower m B p := by
    obtain ⟨H,d,A,geom⟩ := geometry m
    obtain ⟨C,h,three⟩ := base (max m H)
    exact two_of_three geom three
  refine ⟨two,fun m => ?_⟩
  obtain ⟨H,d,A,geom⟩ := geometry m
  obtain ⟨C,h,law⟩ := two (max m H)
  exact one_of_two geom law

end Erdos104.F96SupportLift
end
