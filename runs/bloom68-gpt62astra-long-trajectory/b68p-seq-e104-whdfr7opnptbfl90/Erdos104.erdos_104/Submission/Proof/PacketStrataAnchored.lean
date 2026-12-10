import Submission.Proof.PacketStrataSample
import Submission.Proof.PacketStrataPower

/-! # Geometry of one state seeing two different opposite anchors
The two outside decorations may AGREE. At each slot it is the two selected
sites, not the decorations, that must be different. -/
namespace PacketStrata.Physical
noncomputable section
open Finset Audit104 PairRoots MesoPack IntermediateField Set
open scoped Classical
variable {k : ℕ}

def anchored (d : Fin 2 → ℂ) (b : Fin 2 → Fin k → ℂ) (x : Fin k → ℂ) :=
  ∀ j, x j ∈ witnesses d (fun l ↦ b l j)

/-- Turn the two marked stars into this precise finite correspondence. -/
theorem anchored_of_marks (d : Fin 2 → ℂ) (b h : Fin 2 → Fin k → ℂ) (x : Fin k → ℂ)
    (distinct : ∀ j, h 0 j ≠ h 1 j)
    (bars : ∀ l j, dist (d l) (h l j)=1 ∧ dist (b l j) (h l j)=1 ∧ dist (x j) (h l j)=1) : anchored d b x := by
  intro j; refine ⟨⟨⟨fun l ↦ h l j,?_⟩,fun l ↦ ?_,fun l ↦ ?_,fun l ↦ ?_⟩⟩
  · intro a b he; fin_cases a <;> fin_cases b <;> first | rfl | exact (distinct j he).elim | exact (distinct j he.symm).elim
  · change ‖d l - h l j‖=1; rw [← dist_eq_norm]; exact (bars l j).1
  · change ‖b l j - h l j‖=1; rw [← dist_eq_norm]; exact (bars l j).2.1
  · change ‖x j - h l j‖=1; rw [← dist_eq_norm]; exact (bars l j).2.2

theorem anchored_list (d : Fin 2 → ℂ) (b : Fin 2 → Fin k → ℂ) (proper : ∀ l j, d l ≠ b l j) :
    ∃ V : Finset (Fin k → ℂ), V.card ≤ 8^k ∧ ∀ x, x ∈ V ↔ anchored d b x := by
  have eight j := witnesses_finite_eight (fun l ↦ proper l j) (le_refl 2)
  let S j := (eight j).1.toFinset
  refine ⟨Fintype.piFinset S,?_,fun x ↦ ?_⟩
  · rw [Fintype.card_piFinset]; apply le_trans (Finset.prod_le_prod' (g := fun _ ↦ 8) (fun j _ ↦ ?_)) (by simp)
    simpa [S,← Set.ncard_eq_toFinset_card] using (eight j).2
  · simp [Fintype.mem_piFinset,S,anchored]

/-- Read the actual decorations at the two neighboring edges. Distinctness
is supplied by the global *site* injection, not a disjoint-label rule. -/
private theorem two_legs {I : Type} (w : I → Row k) (g : Fin 2 → I) (dg : g 0 ≠ g 1)
    (proper : ∀ i, Proper (w i)) (inj : Function.Injective fun z : I × Fin k ↦ hub (w z.1) z.2)
    (src dst : Role) (nd : dst ≠ 2) (x : Fin k → ℂ) (b : Fin 2 → Fin k → ℂ) (d : Fin 2 → ℂ)
    (hs : ∀ l j, pin (w (g l)) src j = x j) (ht : ∀ l j, pin (w (g l)) dst j = b l j)
    (hc : ∀ l j, pin (w (g l)) 2 j = d l) : (∀ l j, d l ≠ b l j) ∧ anchored d b x := by
  constructor
  · intro l j; rw [← hc l j,← ht l j]; exact ((proper _).2.1 j).ne nd.symm
  · apply anchored_of_marks d b (fun l ↦ hub (w (g l))) x
    · intro j he; exact dg (congrArg Prod.fst (inj (a₁ := (g 0,j)) (a₂ := (g 1,j)) he))
    · intro l j; rw [← hs l j,← ht l j,← hc l j]; exact ⟨(proper _).1 _ _,(proper _).1 _ _,(proper _).1 _ _⟩

/-- Simultaneous extraction *on original marked edges*. There is one
outside-decoration pair per retained vertex in each role, not a new state
per neighbor. These decorations come from the original pool. -/
theorem anchored_packets (E : Finset ((Fin k → ℂ) × (Fin k → ℂ))) {n : ℕ} (hn : 0 < n)
    (hx : (E.image Prod.fst).card ≤ n) (hy : (E.image Prod.snd).card ≤ n) (heavy : 8*n ≤ E.card)
    (c : E → ℂ) (h : E → Fin k → ℂ) (ok : ∀ i : E, Proper (pack i.val.1 i.val.2 (c i) (h i)))
    (inj : Function.Injective fun z : E × Fin k ↦ h z.1 z.2) :
    ∃ a ∈ (E.image Prod.fst).offDiag, ∃ b ∈ (E.image Prod.snd).offDiag, ∃ T ⊆ E,
      E.card^5 ≤ 2048*n^8*T.card ∧
      (∀ x ∈ T.image Prod.fst, ∃ g : Fin 2 → E, (∀ l, (g l).val = (x,![b.1,b.2] l)) ∧
        (∀ l j, c (g l) ≠ ![b.1,b.2] l j) ∧ anchored (c ∘ g) ![b.1,b.2] x) ∧
      (∀ y ∈ T.image Prod.snd, ∃ g : Fin 2 → E, (∀ l, (g l).val = (![a.1,a.2] l,y)) ∧
        (∀ l j, c (g l) ≠ ![a.1,a.2] l j) ∧ anchored (c ∘ g) ![a.1,a.2] y) := by
  obtain ⟨a,ha,b,hb,T,sub,large,adj⟩ := four_anchors E hn hx hy heavy
  let w (i : E) := pack i.val.1 i.val.2 (c i) (h i)
  refine ⟨a,ha,b,hb,T,sub,large,?_,?_⟩
  · intro x m; obtain ⟨e,he,rfl⟩ := mem_image.mp m; obtain ⟨_,_,eb,eb'⟩ := adj e he
    let g : Fin 2 → E := ![⟨_,eb⟩,⟨_,eb'⟩]
    refine ⟨g,fun l ↦ by fin_cases l <;> rfl,two_legs w g (fun eq ↦ (mem_offDiag.mp hb).2.2 (congrArg (fun i : E ↦ i.val.2) eq)) ok inj 0 1 (by decide) _ _ _ ?_ ?_ (fun _ _ ↦ rfl)⟩
    · intro l j; fin_cases l <;> rfl
    · intro l j; fin_cases l <;> rfl
  · intro y m; obtain ⟨e,he,rfl⟩ := mem_image.mp m; obtain ⟨ea,ea',_,_⟩ := adj e he
    let g : Fin 2 → E := ![⟨_,ea⟩,⟨_,ea'⟩]
    refine ⟨g,fun l ↦ by fin_cases l <;> rfl,two_legs w g (fun eq ↦ (mem_offDiag.mp ha).2.2 (congrArg (fun i : E ↦ i.val.1) eq)) ok inj 1 0 (by decide) _ _ _ ?_ ?_ (fun _ _ ↦ rfl)⟩
    · intro l j; fin_cases l <;> rfl
    · intro l j; fin_cases l <;> rfl

variable {K : Type} [Field K] [Algebra K ℝ]

abbrev SmallPoint (K : Type) [Field K] [Algebra K ℝ] (z : ℂ) := z.re ∈ algebraicClosure K ℝ ∧ z.im ∈ algebraicClosure K ℝ

private theorem sqrt_mem {a : ℝ} (ha : a ∈ algebraicClosure K ℝ) : Real.sqrt a ∈ algebraicClosure K ℝ := by
  by_cases non : 0 ≤ a
  · apply mem_algebraicClosure_iff.mpr <| IsAlgebraic.of_pow (n := 2) (by decide) ?_; rw [Real.sq_sqrt non]; exact mem_algebraicClosure_iff.mp ha
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; exact zero_mem _

private theorem small_center {a b : ℂ} (ha : SmallPoint K a) (hb : SmallPoint K b) : SmallPoint K (center a b) := by
  let L := algebraicClosure K ℝ; let v := b-a; let d := ‖v‖
  have vr : v.re ∈ L := sub_mem hb.1 ha.1; have vi : v.im ∈ L := sub_mem hb.2 ha.2
  have hd : d ∈ L := by
    apply mem_algebraicClosure_iff.mpr <| IsAlgebraic.of_pow (n := 2) (by decide) ?_
    apply mem_algebraicClosure_iff.mp; change ‖v‖^2 ∈ L; rw [Complex.sq_norm,Complex.normSq_apply]; exact add_mem (mul_mem vr vr) (mul_mem vi vi)
  have hhalf : d/2 ∈ L := div_mem hd (by norm_num)
  have hs : Real.sqrt (1-(d/2)^2) ∈ L := sqrt_mem (sub_mem (one_mem _) (pow_mem hhalf _))
  let w : ℂ := ⟨d/2,Real.sqrt (1-(d/2)^2)⟩
  change (a+v/(d:ℂ)*w).re ∈ L ∧ (a+v/(d:ℂ)*w).im ∈ L
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im]
  exact ⟨add_mem ha.1 (sub_mem (mul_mem (div_mem vr hd) hhalf) (mul_mem (div_mem vi hd) hs)),
    add_mem ha.2 (add_mem (mul_mem (div_mem vr hd) hs) (mul_mem (div_mem vi hd) hhalf))⟩

/-- All real unit-circle intersection choices are algebraic over the four
endpoint scalars; there is no generic chord denominator hypothesis. -/
theorem small_intersection {a b z : ℂ} (ha : SmallPoint K a) (hb : SmallPoint K b) (ne : a ≠ b)
    (p : ‖a-z‖=1) (q : ‖b-z‖=1) : SmallPoint K z := by
  rcases mem_choices.mp (mem_choices_of_unit ne p q) with rfl|rfl
  · exact small_center ha hb
  · exact small_center hb ha

/-- Over fixed anchor coefficients only the FOUR real decoration scalars
are adjoined. The whole marginal, not merely a preferred coordinate, is
algebraic there. -/
theorem four_scalar_span (K : IntermediateField ℚ ℝ) (d : Fin 2 → ℂ) (b : Fin 2 → Fin k → ℂ)
    (fixed : ∀ l j, (b l j).re ∈ K ∧ (b l j).im ∈ K) (ne : ∀ l j, d l ≠ b l j)
    (x : Fin k → ℂ) (ok : anchored d b x) :
    let u (i : Fin 2 × Fin 2) := coord (d i.1) i.2
    ∀ j, SmallPoint (adjoin K (range u)) (x j) := by
  intro u j; let F := adjoin K (range u)
  have lift {a : ℝ} (h : a ∈ F) : a ∈ algebraicClosure F ℝ := mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨a,h⟩ : F))
  obtain ⟨m⟩ := ok j
  have sites (l : Fin 2) : SmallPoint F (m.site l) := by
    apply small_intersection _ _ (ne l j) (m.left_unit l) (m.right_unit l)
    · exact ⟨lift (subset_adjoin _ _ ⟨(l,0),rfl⟩),lift (subset_adjoin _ _ ⟨(l,1),rfl⟩)⟩
    · exact ⟨lift (F.algebraMap_mem (⟨_,(fixed l j).1⟩ : K)),lift (F.algebraMap_mem (⟨_,(fixed l j).2⟩ : K))⟩
  exact small_intersection (sites 0) (sites 1) (m.site.injective.ne (by decide)) ((norm_sub_rev ..).trans (m.common_unit 0)) ((norm_sub_rev ..).trans (m.common_unit 1))

end
end PacketStrata.Physical
