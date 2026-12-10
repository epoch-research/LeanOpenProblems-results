import Submission.Sweep4

/-! Component of the crossing bound. -/
open scoped Pointwise BigOperators
open Set Filter Finset
open scoped Classical
noncomputable section
namespace ST4
def bias (e : Ed) := e.1.2 - e.1.1 * sl e

theorem atX_affine (e : Ed) (t : ℝ) : atX e t = t * sl e + bias e := by unfold atX bias; ring

theorem two_touch {e f : Ed} {u v : ℝ} (hn : u ≠ v)
    (hu : atX e u = atX f u) (hv : atX e v = atX f v) : atX e = atX f := by
  simp only [atX_affine] at hu hv
  have hpr : (u - v) * (sl e - sl f) = 0 := by linear_combination hu - hv
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hpr).resolve_left (sub_ne_zero.mpr hn))
  have hb : bias e = bias f := by simpa only [hs, add_right_inj] using hu
  funext t
  simp only [atX_affine, hs, hb]

namespace Clean

theorem sub {V' E' V E} (hc : Clean V E) (hv : V' ⊆ V) (he : E' ⊆ E)
    (hb : ∀ e∈E', e.1 ∈ V' ∧ e.2 ∈ V') : Clean V' E' :=
  ⟨fun e h ↦ ⟨(hb _ h).1, (hb _ h).2, (hc.edges _ (he h)).2.2⟩, hc.xinj.mono hv,
    fun e h p h' ↦ hc.clear _ (he h) _ (hv h')⟩

theorem eq_of_same {V E} (hc : Clean V E) {e f : Ed} (he : e ∈ E) (hf : f ∈ E)
    (hs : atX e = atX f) {t : ℝ} (ha : active e t) (hb : active f t) : e = f := by
  have hL : e.1.1 = f.1.1 := by
    apply le_antisymm <;> by_contra! h
    · exact hc.clear f hf e.1 (hc.edges e he).1 ⟨h,ha.1.trans hb.2⟩ (hs ▸ atX_left e)
    · exact hc.clear e he f.1 (hc.edges f hf).1 ⟨h,hb.1.trans ha.2⟩ (hs ▸ atX_left f)
  have hR : e.2.1 = f.2.1 := by
    apply le_antisymm <;> by_contra! h
    · exact hc.clear e he f.2 (hc.edges f hf).2.1 ⟨ha.1.trans hb.2,h⟩ (hs ▸ atX_right (hc.edges f hf).2.2)
    · exact hc.clear f hf e.2 (hc.edges e he).2.1 ⟨hb.1.trans ha.2,h⟩ (hs ▸ atX_right (hc.edges e he).2.2)
  exact Prod.ext (hc.xinj (hc.edges _ he).1 (hc.edges _ hf).1 hL)
    (hc.xinj (hc.edges _ he).2.1 (hc.edges _ hf).2.1 hR)

end Clean

noncomputable def crossings (E : Finset Ed) : Finset (Ed × Ed) := by
  classical
  exact (E ×ˢ E).filter (fun ef ↦ ef.1 ≠ ef.2 ∧ ¬ apart ef.1 ef.2)

theorem mem_crossings {E} {ef : Ed × Ed} : ef ∈ crossings E ↔
    ef.1 ∈ E ∧ ef.2 ∈ E ∧ ef.1 ≠ ef.2 ∧ ¬ apart ef.1 ef.2 := by
  classical
  simp only [crossings, mem_filter, mem_product, and_assoc]

theorem crosses_iff {e f : Ed} : ¬ apart e f ↔ ∃ t, active e t ∧ active f t ∧ atX e t = atX f t := by
  simp [apart]

private theorem cross_endpoints {V E} (hc : Clean V E) {e f : Ed} (hef : (e,f) ∈ crossings E) :
    Disjoint ({e.1,e.2} : Finset Pt) {f.1,f.2} := by
  classical
  rcases mem_crossings.mp hef with ⟨he,hf,hn,h⟩
  obtain ⟨t,ha,hb,hy⟩ := crosses_iff.mp h
  have hl (p : Pt) (hpe : p=e.1 ∨ p=e.2) (hpf : p=f.1 ∨ p=f.2) : False := by
    have hp1 : atX e p.1 = p.2 := hpe.elim (fun hp ↦ hp ▸ atX_left e) (fun hp ↦ hp ▸ atX_right (hc.edges e he).2.2)
    have hp2 : atX f p.1 = p.2 := hpf.elim (fun hp ↦ hp ▸ atX_left f) (fun hp ↦ hp ▸ atX_right (hc.edges f hf).2.2)
    have hp3 : p.1 ≠ t := hpe.elim (fun hp ↦ hp ▸ ha.1.ne) (fun hp ↦ hp ▸ ha.2.ne')
    exact hn (hc.eq_of_same he hf (two_touch hp3 (hp1.trans hp2.symm) hy) ha hb)
  refine Finset.disjoint_left.mpr ?_
  intro p h1 h2
  exact hl p (by simpa using h1) (by simpa using h2)

/-- Deleting every crossing's first edge suffices to remove all crossings. -/
theorem sweep_cross {V E} (hc : Clean V E) : E.card ≤ 3 * V.card + (crossings E).card := by
  classical
  let bad := (crossings E).image Prod.fst
  let D := E \ bad
  have hb : bad ⊆ E := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨ef,hef,rfl⟩
    exact (mem_crossings.mp hef).1
  have hD := hc.sub (subset_rfl (a:=V)) (show D ⊆ E from sdiff_subset)
    (fun e h ↦ ⟨(hc.edges _ (mem_sdiff.mp h).1).1, (hc.edges _ (mem_sdiff.mp h).1).2.1⟩)
  have hplanar : ∀ e∈D, ∀ f∈D, e ≠ f → apart e f := by
    intro e he f hf h
    by_contra! hap
    exact (mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨(e,f),
      mem_crossings.mpr ⟨(mem_sdiff.mp he).1, (mem_sdiff.mp hf).1, h, hap⟩, rfl⟩)
  have h₁ := sweep hD hplanar
  have h₂ := Finset.card_sdiff_add_card_eq_card hb
  have h₃ : bad.card ≤ (crossings E).card := Finset.card_image_le
  dsimp only [D] at h₁
  omega


/-- A sample contains a vertex iff its random color is zero. -/
def survives {V : Finset Pt} {k : ℕ} (f : V → Fin (k+1)) (T : Finset Pt) : Prop :=
  ∀ p : V, ↑p ∈ T → f p = 0

private theorem survivalCount (V : Finset Pt) (k : ℕ) (T : Finset Pt) (hT : T ⊆ V) :
    ({f : V → Fin (k+1) | survives f T} : Finset _).card = (k+1)^(V.card-T.card) := by
  classical
  let options (p : V) : Finset (Fin (k+1)) := if p.val ∈ T then {0} else univ
  have heq : ({f : V → Fin (k+1) | survives f T} : Finset _) = Fintype.piFinset options := by
    ext f
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    unfold survives
    apply forall_congr' (fun p ↦ ?_)
    by_cases hp : p.val ∈ T <;> simp [options,hp]
  have ht : (univ.filter (fun p : V ↦ p.val ∈ T)).card = T.card := by
    change (V.attach.filter _).card = T.card
    rw [Finset.filter_attach (fun a ↦ a∈T) V, Finset.card_map, Finset.card_attach]
    congr 1; ext p; simp [and_iff_right_of_imp (fun h ↦ hT h)]
  have hcomp := Finset.card_filter_add_card_filter_not (s := univ) (fun p : V ↦ p.val ∈ T)
  rw [ht, Finset.card_univ, Fintype.card_coe] at hcomp
  rw [heq, Fintype.card_piFinset]
  calc
    _ = ∏ p : V, if p.val ∈ T then 1 else (k+1) := by
      apply Finset.prod_congr rfl; intro p _; by_cases h : p.val ∈ T <;> simp [options,h]
    _ = _ := by rw [Finset.prod_ite]; simp only [Finset.prod_const_one, Finset.prod_const, one_mul]; congr 1 <;> omega

private theorem survivalSum {β : Type*} [DecidableEq β] (V : Finset Pt) (k : ℕ)
    (I : Finset β) (s : β → Finset Pt) (r : ℕ) (hs : ∀ i∈I, s i ⊆ V ∧ (s i).card = r) :
    ∑ f : V → Fin (k+1), (I.filter fun i ↦ survives f (s i)).card = I.card * (k+1)^(V.card-r) := by
  classical
  calc
    _ = ∑ f : V → Fin (k+1), ∑ i∈I, if survives f (s i) then 1 else (0:ℕ) := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ i∈I, ∑ f : V → Fin (k+1), if survives f (s i) then 1 else (0:ℕ) := Finset.sum_comm
    _ = ∑ i∈I, (k+1)^(V.card-r) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.sum_boole, Nat.cast_id, survivalCount V k (s i) (hs i hi).1, (hs i hi).2]
    _ = _ := by simp

private def ends (e : Ed) : Finset Pt := {e.1,e.2}

private theorem ends_good {V E} (hc : Clean V E) {e : Ed} (he : e ∈ E) :
    ends e ⊆ V ∧ (ends e).card = 2 := by
  have hne : e.1 ≠ e.2 := fun h ↦ (hc.edges _ he).2.2.ne (congrArg Prod.fst h)
  constructor
  · intro p hp; simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hp
    exact hp.elim (fun h ↦ h ▸ (hc.edges _ he).1) (fun h ↦ h ▸ (hc.edges _ he).2.1)
  · simp [ends,hne]

/-- General crossing inequality in integer-scaled form (taking a 1/s sample of vertices). -/
theorem sample_cross {V E} (hc : Clean V E) (hv : 4 ≤ V.card) (s : ℕ) :
    E.card * (s+1)^2 ≤ 3 * V.card * (s+1)^3 + (crossings E).card := by
  classical
  let A (f : V → Fin (s+1)) := V.filter (fun p ↦ survives f {p})
  let D (f : V → Fin (s+1)) := E.filter (fun e ↦ survives f (ends e))
  let C (f : V → Fin (s+1)) := (crossings E).filter (fun ef ↦ survives f (ends ef.1 ∪ ends ef.2))
  have hD f : Clean (A f) (D f) := by
    refine hc.sub (filter_subset ..) (filter_subset ..) ?_
    rintro e he
    rcases Finset.mem_filter.mp he with ⟨he, hvv⟩
    constructor
    · refine mem_filter.mpr ⟨(hc.edges _ he).1, fun p hp ↦ hvv p ?_⟩
      simp only [Finset.mem_singleton] at hp; simp [ends,hp]
    · refine mem_filter.mpr ⟨(hc.edges _ he).2.1, fun p hp ↦ hvv p ?_⟩
      simp only [Finset.mem_singleton] at hp; simp [ends,hp]
  have hC f : crossings (D f) = C f := by
    ext ef
    change ef ∈ crossings (D f) ↔ ef ∈ (crossings E).filter _
    rw [mem_crossings, Finset.mem_filter (s := crossings E), mem_crossings]
    simp only [D, Finset.mem_filter]
    simp only [survives, Finset.mem_union]
    constructor
    · rintro ⟨⟨he,ha⟩,⟨hg,hb⟩,hn,hh⟩
      exact ⟨⟨he,hg,hn,hh⟩, fun p hp ↦ hp.elim (ha p) (hb p)⟩
    · rintro ⟨⟨he,hg,hn,hh⟩,hab⟩
      exact ⟨⟨he,fun p hp ↦ hab p (Or.inl hp)⟩, ⟨hg,fun p hp ↦ hab p (Or.inr hp)⟩, hn, hh⟩
  have hx f := sweep_cross (hD f)
  simp only [hC] at hx
  have hx' := Finset.sum_le_sum (s:=univ) (fun f _ ↦ hx f)
  rw [Finset.sum_add_distrib, ←Finset.mul_sum] at hx'
  have hVsum : (∑ f, (A f).card) = V.card * (s+1)^(V.card-1) := survivalSum V s V (fun p ↦ {p}) 1
    (fun p hp ↦ by simp [hp])
  have hEsum := survivalSum V s E ends 2 (fun _ he ↦ ends_good hc he)
  have hCsum : (∑ f, (C f).card) = (crossings E).card * (s+1)^(V.card-4) := by
    apply survivalSum
    intro ef h
    rcases ef with ⟨e,g⟩
    have ⟨he,hg,_⟩ := mem_crossings.mp h
    exact ⟨Finset.union_subset (ends_good hc he).1 (ends_good hc hg).1,
      (Finset.card_union_of_disjoint (show Disjoint (ends e) (ends g) from cross_endpoints hc h)).trans <| by rw [(ends_good hc he).2,(ends_good hc hg).2]⟩
  change (∑ f, (D f).card) ≤ _ at hx'
  change (∑ f, (D f).card) = _ at hEsum
  rw [hEsum,hVsum,hCsum] at hx'
  have e₁ : V.card - 2 = 2 + (V.card - 4) := by omega
  have e₂ : V.card - 1 = 3 + (V.card - 4) := by omega
  rw [e₁, e₂, pow_add, pow_add,←mul_assoc,←mul_assoc, ←mul_assoc,←add_mul] at hx'
  exact Nat.le_of_mul_le_mul_right hx' (by positivity)


end ST4
