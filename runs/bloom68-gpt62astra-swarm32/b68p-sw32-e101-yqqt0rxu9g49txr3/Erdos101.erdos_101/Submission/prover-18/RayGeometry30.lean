import Submission.ChartCocycle30

/-! # Real unit-section witnesses in an arithmetic ray chart
-/

noncomputable section
open Function Set Submodule E101FrameDescent

namespace E101RayGeometry30

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {I d E : Type*} [AddCommGroup E] [Module L E]

/-- A unit section is projectively separated already when it is injectively labelled. -/
lemma unit_pair {u v : E} (ℓ : E →ₗ[L] L) (hu : ℓ u = 1) (hv : ℓ v = 1) (huv : u ≠ v) :
    LinearIndependent L ![u,v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hs := congrArg ℓ hab
  simp only [map_add,map_smul,hu,hv,smul_eq_mul,mul_one,map_zero] at hs
  have hb : b = -a := eq_neg_of_add_eq_zero_right hs
  rw [hb,neg_smul,←sub_eq_add_neg,←smul_sub] at hab
  have ha := (smul_eq_zero.mp hab).resolve_right (sub_ne_zero.mpr huv)
  simp [ha,hb]

theorem collinear_of_unit_span_pair (ℓ : E →ₗ[L] L) (u v : E) (T : Set E)
    (h₁ : ∀ z ∈ T, ℓ z = 1) (h₂ : T ⊆ span L {u,v}) : Collinear L T := by
  have aux (a b : E) (ha : ℓ a ≠ 0) (h : T ⊆ span L {a,b}) : Collinear L T := by
    let w := (ℓ a)⁻¹ • a
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨w,b-(ℓ b) • w,?_⟩
    intro z hz
    obtain ⟨s,t,hst⟩ := mem_span_pair.mp (h hz)
    obtain he : s*(ℓ a)+t*(ℓ b)=1 := by simpa only [map_add,map_smul,smul_eq_mul,h₁ z hz] using congrArg ℓ hst
    refine ⟨t,?_⟩
    dsimp [w]; rw [←hst, smul_sub, smul_smul, sub_eq_add_neg]
    have hr : s = (ℓ a)⁻¹ - (t*(ℓ b))*(ℓ a)⁻¹ := by apply mul_right_cancel₀ ha; simpa [sub_mul, mul_assoc, ha] using eq_sub_of_add_eq he
    rw [hr,sub_smul, mul_smul]; abel
  by_cases hu : ℓ u ≠ 0
  · exact aux u v hu h₂
  by_cases hv : ℓ v ≠ 0
  · exact aux v u hv ((Set.pair_comm u v) ▸ h₂)
  have hT : T = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨s,t,e⟩ := mem_span_pair.mp (h₂ hz)
    have H := congrArg ℓ e
    simp [not_ne_iff.mp hu,not_ne_iff.mp hv,h₁ z hz] at H
  rw [hT]; exact collinear_empty L E

theorem up_mem_pair_iff {u v w : d → k} :
    up k L w ∈ span L {up k L u, up k L v} ↔ w ∈ span k {u,v} := by
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := mem_span_pair.mp h
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:L)≠0)
    apply mem_span_pair.mpr
    refine ⟨φ a,φ b,?_⟩
    have hh := congrArg (down (r:=d) φ) he
    rw [map_add,down_smul_up,down_smul_up] at hh
    have hx := down_smul_up φ (1:L) w
    simpa [hφ] using hh.trans (by simpa [hφ] using hx : down φ (up k L w) = w)
  · intro h
    obtain ⟨a,b,he⟩ := mem_span_pair.mp h
    refine mem_span_pair.mpr ⟨algebraMap k L a,algebraMap k L b,?_⟩
    simpa only [map_add,map_smul,IsScalarTower.algebraMap_smul] using congrArg (up k L) he

theorem up_mem_span_iff {q : I → d → k} {v : d → k} :
    up k L v ∈ span L (range (fun i => up k L (q i))) ↔ v ∈ span k (range q) := by
  constructor
  · intro hz
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:L) ≠ 0)
    have h {z : d → L} (hz : z ∈ span L (range (fun i => up k L (q i)))) :
        ∀ a : L, down φ (a • z) ∈ span k (range q) := by
      induction hz using span_induction with
      | mem z h =>
        obtain ⟨i,rfl⟩ := h
        intro a; rw [down_smul_up]; exact smul_mem _ _ (subset_span (mem_range_self i))
      | zero => simp
      | add _ _ _ _ hu hv => intro a; rw [smul_add,map_add]; exact add_mem (hu a) (hv a)
      | smul a _ _ hu => intro b; rw [smul_smul]; exact hu _
    have hv := h hz (1:L)
    rw [down_smul_up,hφ,one_smul] at hv
    exact hv
  · intro hz
    induction hz using span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact subset_span ⟨i,rfl⟩
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul a _ _ hu => rw [map_smul,←IsScalarTower.algebraMap_smul L a]; exact smul_mem _ _ hu

section Pencil
variable {M : Type*} [AddCommGroup M] [Module k M]

omit [AddCommGroup M] in
lemma range_two (a b : M) : range ![a,b] = {a,b} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl | hx)
    · exact ⟨0,rfl⟩
    · exact ⟨1, hx.symm⟩

/-- The natural-number dimension of a span of a possibly repeated pair. -/
lemma finrank_span_pair_le (a b : M) : Module.finrank k (span k {a,b}) ≤ 2 := by
  have h := finrank_range_le_card (R := k) ![a,b]
  rw [←range_two a b]; exact h

lemma independent_pair_finrank {a b : M} (h : LinearIndependent k ![a,b]) :
    Module.finrank k (span k {a,b}) = 2 := by
  rw [←range_two a b]; exact finrank_span_eq_card h

/-- In a space presented by any two generators, *any* independent pair is a basis. -/
lemma pair_eq_pencil {a b u v : M} (h : LinearIndependent k ![u,v])
    (hu : u ∈ span k {a,b}) (hv : v ∈ span k {a,b}) : span k {u,v} = span k {a,b} := by
  have : FiniteDimensional k (span k ({a,b} : Set M)) :=
    FiniteDimensional.span_of_finite k ((finite_singleton b).insert a)
  exact eq_of_le_of_finrank_le (span_le.mpr (by rintro w (rfl|hw); exact hu; exact hw.symm ▸ hv))
    ((finrank_span_pair_le a b).trans (independent_pair_finrank h).ge)

/-- Uniqueness of the two coefficients without choosing an ambient linear form. -/
lemma pair_unique {u v : M} (h : LinearIndependent k ![u,v]) {a b a' b' : k}
    (he : a • u + b • v = a' • u + b' • v) : a = a' ∧ b = b' := by
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp h (a-a') (b-b') (by
    calc
      _ = (a • u + b • v) - (a' • u + b' • v) := by rw [sub_smul,sub_smul]; abel
      _ = 0 := sub_eq_zero.mpr he)
  exact ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩

theorem pencil_coeffs {u v w : M} (h₁ : LinearIndependent k ![u,v])
    (h₂ : LinearIndependent k ![u,w]) (h₃ : LinearIndependent k ![v,w])
    (hw : w ∈ span k {u,v}) :
    ∃! c : k × k, c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ w = c.1 • u + c.2 • v := by
  obtain ⟨a,b,e⟩ := mem_span_pair.mp hw
  have hne {x : M} (hx : LinearIndependent k ![x,w]) (m : k) : m • x ≠ w := by
    intro h
    have he := LinearIndependent.pair_iff.mp hx m (-1) (by simp [h])
    exact neg_ne_zero.mpr one_ne_zero he.2
  refine ⟨(a,b), ⟨fun ha => hne h₃ b (by change a=0 at ha; simpa [ha] using e),
    fun hb => hne h₂ a (by change b=0 at hb; simpa [hb] using e), e.symm⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨_, _, hh⟩
  exact Prod.ext (pair_unique h₁ (hh.symm.trans e.symm)).1
    (pair_unique h₁ (hh.symm.trans e.symm)).2

def OnPencils {J : Type*} (edge : J → Fin 4 → I) (x : I → M) : Prop :=
  ∀ e, ∃ a b : M, ∀ s, x (edge e s) ∈ span k {a,b}

def Coedge {J : Type*} (edge : J → Fin 4 → I) (i j : I) : Prop :=
  ∃ e s t, s ≠ t ∧ edge e s = i ∧ edge e t = j

namespace OnPencils
variable {J : Type*} {edge : J → Fin 4 → I} {x : I → M} (H : OnPencils (k:=k) edge x)
include H

theorem all_mem (hi : ∀ e, Injective (edge e))
    (hx : ∀ i j, i ≠ j → LinearIndependent k ![x i,x j]) (e : J) {s t : Fin 4}
    (hst : s ≠ t) (a : Fin 4) : x (edge e a) ∈ span k {x (edge e s), x (edge e t)} := by
  obtain ⟨u,v,h⟩ := H e
  rw [pair_eq_pencil (hx _ _ ((hi e).ne hst)) (h s) (h t)]; exact h a



theorem coeffs (hi : ∀ e, Injective (edge e))
    (hx : ∀ i j, i ≠ j → LinearIndependent k ![x i,x j]) (e : J) {s t a : Fin 4}
    (hst : s ≠ t) (hsa : s ≠ a) (hta : t ≠ a) :
    ∃! c : k × k, c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ x (edge e a) = c.1 • x (edge e s) + c.2 • x (edge e t) :=
  pencil_coeffs (hx _ _ ((hi e).ne hst)) (hx _ _ ((hi e).ne hsa))
    (hx _ _ ((hi e).ne hta)) (H.all_mem hi hx e hst a)

theorem joined (hi : ∀ e, Injective (edge e))
    (hx : ∀ i j, i ≠ j → LinearIndependent k ![x i,x j]) :
    ∀ i j, Coedge edge i j → E101FrameDescent.Joined (k:=k) x i j := by
  rintro _ _ ⟨e,s,t,hst,rfl,rfl⟩
  have ⟨a,hsa,hta⟩ : ∃ a : Fin 4, s ≠ a ∧ t ≠ a := by decide +revert
  obtain ⟨⟨u,v⟩, ⟨hu,hv,hc⟩, _⟩ := H.coeffs hi hx e hst hsa hta
  exact ⟨hx _ _ ((hi e).ne hst),edge e a,u,v,hu,hv,hc⟩

end OnPencils
end Pencil

/-- Ruling out five distinct named points controls actual cardinality even for infinite
background rosters (where `ncard` alone would not distinguish an infinite pencil). -/
lemma finite_cap {S : Set I} (h : ∀ e : Fin 5 ↪ I, ¬ ∀ i, e i ∈ S) : S.Finite ∧ S.ncard ≤ 4 := by
  classical
  have bound (T : Finset I) (hs : (T : Set I) ⊆ S) : T.card ≤ 4 := by
    by_contra! hn
    obtain ⟨t,ht,he⟩ := T.exists_subset_card_eq (n:=5) hn
    let u := (t.equivFinOfCardEq he).symm
    let f := u.toEmbedding.trans (Embedding.subtype (· ∈ t))
    exact h f (fun i => hs (ht (u i).2))
  have hfin : S.Finite := by
    by_contra hn
    obtain ⟨t,ht,he⟩ := Set.Infinite.exists_subset_card_eq hn 5
    exact (by simpa [he] using bound t ht : False)
  exact ⟨hfin, by rw [S.ncard_eq_toFinset_card hfin]; exact bound _ (by rw [hfin.coe_toFinset])⟩

structure Chart (p : I → E) (q : I → d → k) where
  ℓ : E →ₗ[L] L
  unit : ∀ i, ℓ (p i) = 1
  A : E ≃ₗ[L] (d → L)
  c : I → L
  nz : ∀ i, c i ≠ 0
  eqn : ∀ i, up k L (q i) = c i • A (p i)

namespace Chart
variable {p : I → E} {q : I → d → k} (v : Chart (L:=L) p q)
include v

theorem nonzero (i : I) : q i ≠ 0 := by
  intro h
  have he := v.eqn i
  rw [h,map_zero, eq_comm,smul_eq_zero] at he
  have hp := (v.A.map_eq_zero_iff.mp (he.resolve_left (v.nz i)))
  have := v.unit i; simp [hp] at this

theorem independent_up (hp : Injective p) {i j : I} (hij : i ≠ j) :
    LinearIndependent L ![up k L (q i),up k L (q j)] := by
  have h := unit_pair v.ℓ (v.unit i) (v.unit j) (hp.ne hij)
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b he
  rw [v.eqn,v.eqn,smul_smul,smul_smul,←map_smul,←map_smul,←map_add] at he
  obtain ⟨ha,hb⟩ := h _ _ (v.A.map_eq_zero_iff.mp he)
  exact ⟨(mul_eq_zero.mp ha).resolve_right (v.nz _),(mul_eq_zero.mp hb).resolve_right (v.nz _)⟩

theorem independent (hp : Injective p) {i j : I} (hij : i ≠ j) : LinearIndependent k ![q i,q j] := by
  rw [LinearIndependent.pair_iff]
  intro a b he
  have hh := congrArg (up k L) he
  simp only [map_add,map_smul,map_zero] at hh
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp (v.independent_up hp hij) (algebraMap k L a) (algebraMap k L b)
    (by simpa only [IsScalarTower.algebraMap_smul] using hh)
  exact ⟨(map_eq_zero (algebraMap k L)).mp ha,(map_eq_zero (algebraMap k L)).mp hb⟩



theorem collinear_of_span_up {J : Type*} (e : J → I) (a b : d → L)
    (hh : ∀ j, up k L (q (e j)) ∈ span L {a,b}) : Collinear L (range (p ∘ e)) := by
  refine collinear_of_unit_span_pair v.ℓ (v.A.symm a) (v.A.symm b) _
    (by rintro _ ⟨j,rfl⟩; exact v.unit _) ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨x,y,hxy⟩ := mem_span_pair.mp (hh j)
  rw [v.eqn] at hxy
  refine mem_span_pair.mpr ⟨(v.c (e j))⁻¹*x,(v.c (e j))⁻¹*y,?_⟩
  apply v.A.injective
  rw [map_add,map_smul,map_smul,v.A.apply_symm_apply,v.A.apply_symm_apply,mul_smul,mul_smul,
    ←smul_add, hxy,inv_smul_smul₀ (v.nz _)]
  rfl

theorem collinear_of_span {J : Type*} (e : J → I) (a b : d → k)
    (hh : ∀ j, q (e j) ∈ span k {a,b}) : Collinear L (range (p ∘ e)) :=
  v.collinear_of_span_up e (up k L a) (up k L b) (fun j => (up_mem_pair_iff (L:=L)).2 (hh j))

theorem no_five (hc : ∀ e : Fin 5 ↪ I, ¬ Collinear L (range (p ∘ e)))
    (a b : d → k) (e : Fin 5 ↪ I) : ¬ ∀ j, q (e j) ∈ span k {a,b} :=
  fun hh ↦ hc e (v.collinear_of_span e a b hh)


theorem distinct_rays (hp : Injective p) : Injective (fun i => Projectivization.mk k (q i) (v.nonzero i)) := by
  intro i j h
  by_contra hne
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp h
  exact (LinearIndependent.pair_iff' (v.nonzero j)).mp (v.independent hp (Ne.symm hne)) _ ha

theorem spans_up (hs : span L (range p) = ⊤) : span L (range (fun i => up k L (q i))) = ⊤ := by
  have h {x : E} (hx : x ∈ span L (range p)) : v.A x ∈ span L (range (fun i => up k L (q i))) := by
    induction hx using span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      apply (Submodule.smul_mem_iff _ (v.nz i)).1
      rw [←v.eqn]; exact subset_span (mem_range_self i)
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul a _ _ hu => rw [map_smul]; exact smul_mem _ _ hu
  apply top_unique
  intro z _
  have hh : v.A.symm z ∈ span L (range p) := by rw [hs]; trivial
  simpa using h hh

theorem spans (hs : span L (range p) = ⊤) : span k (range q) = ⊤ := by
  apply top_unique
  intro z _
  apply (up_mem_span_iff (L:=L)).1
  rw [v.spans_up hs]; trivial

theorem onPencils_up {J : Type*} {edge : J → Fin 4 → I} (H : OnPencils (k:=L) edge p) :
    OnPencils (k:=L) edge (fun i => up k L (q i)) := by
  intro e
  obtain ⟨a,b,h⟩ := H e
  refine ⟨v.A a, v.A b, fun s => ?_⟩
  obtain ⟨u,w,huw⟩ := mem_span_pair.mp (h s)
  apply mem_span_pair.mpr
  use v.c (edge e s)*u,v.c (edge e s)*w
  dsimp only
  rw [v.eqn,←huw,map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul]

theorem onPencils {J : Type*} {edge : J → Fin 4 → I} (hi : ∀ e, Injective (edge e))
    (hp : Injective p) (H : OnPencils (k:=L) edge p) : OnPencils (k:=k) edge q := by
  intro e
  refine ⟨q (edge e 0),q (edge e 1),fun s => ?_⟩
  exact (up_mem_pair_iff (L:=L)).mp
    ((v.onPencils_up H).all_mem hi (fun _ _ => v.independent_up hp) e (show (0:Fin 4) ≠ 1 by decide) s)






end Chart
end E101RayGeometry30
