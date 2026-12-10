import Submission.Clean
import Submission.HeavyCore
import Submission.BrushRule
import Submission.BrushExtract

/-!
# The heavy step from the brush rule

If the heavy-path estimate fails, the heavy core supplies two anchor rows in
addition to the rows needed by the brush rule. A large fiber serves both for
extracting brushes at the anchors and for routing from the remaining rows.
-/

namespace E571.Pat

/-- A rich fiber contains a route past any `W` forbidden vertices. Each pair
of an internal position and a forbidden vertex rules out at most `A²` paths. -/
private theorem canRoute_of_rich {X : Type} [Fintype X] {G : SimpleGraph X}
    {l A W : ℕ} {T : Finset (Seq X l)} (hT : T ⊆ Seq.paths G l)
    (hthin : Seq.ThinCuts T (l - 1) A) {x y : X}
    (hrich : (l + 1) * W * A ^ 2 < (Seq.fiber T x y).card) : CanRoute G l W x y := by
  classical
  intro Z hZ
  let I := Finset.univ.filter fun j : Fin (l + 1) => 0 < j.val ∧ j.val < l
  let hits (a : Fin (l + 1) × X) := (Seq.fiber T x y).filter fun p => p a.1 = a.2
  let bad := (I ×ˢ Z).biUnion hits
  have hI : I.card ≤ l + 1 := by simpa using I.card_le_univ
  have hbad : bad.card ≤ (l + 1) * W * A ^ 2 := calc
    bad.card ≤ (I ×ˢ Z).card * A ^ 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      obtain ⟨hj₀, hj₁⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
      exact Seq.card_filter_fiber_apply_le_sq hthin a.1 hj₀ hj₁ x y a.2
    _ ≤ _ := by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hI hZ)
  obtain ⟨p, hp, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbad.trans_lt hrich)
  obtain ⟨hpT, hx, hy⟩ := Seq.mem_fiber.mp hp
  refine ⟨p, Seq.mem_paths.mp (hT hpT), hx, hy, fun j hj₀ hj₁ hz => hgood ?_⟩
  exact Finset.mem_biUnion.mpr ⟨(j, p j), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀, hj₁⟩, hz⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩

/-- A brush rule for each tested length yields the uniform heavy-path estimate. -/
theorem heavyStep_of_brush_rule (P : Pat) (k K : ℕ) (hK : 1 ≤ K)
    (rule : ∀ l, 2 ≤ l → l ≤ k + 1 → P.BrushRule k l) : P.HeavyStep k K := by
  classical
  intro l hl hlk A L
  obtain ⟨M, W, _, fit⟩ := rule l hl hlk
  obtain ⟨J, d₀, core⟩ := heavy_core K l A L (M + 2) hl hK
  let i := (k + 1) % l
  have hi : i < l := Nat.mod_lt _ (by omega)
  let zmax := M + 3 + Fintype.card (BrushV M i)
  obtain ⟨B₁, pickF⟩ := extract_brush l i M J K zmax hi hK
  obtain ⟨B₂, pickH⟩ := extract_brush l 0 M J K zmax (by omega) hK
  let B := max (max B₁ B₂) ((l + 1) * W * A ^ 2)
  have hB₁ : B₁ ≤ B := (le_max_left B₁ B₂).trans (le_max_left ..)
  have hB₂ : B₂ ≤ B := (le_max_right B₁ B₂).trans (le_max_left ..)
  refine ⟨B, max 1 d₀, ?_⟩
  intro X _ G s d hs hdeg hd T hT hthin
  rcases le_or_gt ((Seq.heavy T B).card * L) (Fintype.card X * d ^ l) with hsmall | hmany
  · exact Or.inr hsmall
  left
  have hdpos : 0 < d := (le_max_left 1 d₀).trans hd
  obtain ⟨v, S, Y, hS, hv, hY, rich⟩ := core X G d B T hdeg ((le_max_right 1 d₀).trans hd)
    hT hthin hmany
  -- Set aside two rich rows as anchors. Only the other `M` rows are needed for routing.
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hS₁ := Finset.card_erase_add_one hx₁
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (show 0 < (S.erase x₁).card by omega)
  have hx₂S := Finset.mem_of_mem_erase hx₂
  let R := (S.erase x₁).erase x₂
  have hR : R.card = M := by
    dsimp only [R]
    have := Finset.card_erase_add_one hx₂
    omega
  have hRS : R ⊆ S := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  let Z := R ∪ {v}
  have hZ : Z.card ≤ M + 1 := by
    simpa only [Z, hR, Finset.card_singleton] using Finset.card_union_le R {v}
  -- Protect the second anchor while extracting the first brush.
  obtain ⟨F, hF⟩ := pickF X G d T x₁ Y (insert x₂ Z) hdpos hdeg hT hY
    (fun y hy => hB₁.trans_lt (rich x₁ hx₁ y hy))
    ((Finset.card_insert_le x₂ Z).trans (by dsimp only [zmax]; omega))
    (by simp [Z, R, (Finset.ne_of_mem_erase hx₂).symm, (hv _ hx₁).ne.symm])
  simp only [Z, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hF
  -- For the second brush, protect the entire image of the first one instead.
  let used := Finset.univ.map F.f
  have hused : used.card = Fintype.card (BrushV M i) := by simp [used]
  have hx₂used : x₂ ∉ used := by
    intro hx
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
    exact (hF a).1 ha
  obtain ⟨H, hH⟩ := pickH X G d T x₂ Y (Z ∪ used) hdpos hdeg hT hY
    (fun y hy => hB₂.trans_lt (rich x₂ hx₂S y hy))
    ((Finset.card_union_le Z used).trans (by dsimp only [zmax]; omega))
    (by simp [Z, R, (hv _ hx₂S).ne.symm, hx₂used])
  simp only [Z, Finset.mem_union, Finset.mem_singleton, not_or] at hH
  apply fit X G s v R Y F H hs hR.ge (fun x hx => hv x (hRS hx))
    (fun a => (hF a).2) (fun b => (hH b).1)
  · intro a b he
    exact (hH b).2 (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, he⟩)
  · intro x hx y hy
    exact canRoute_of_rich hT hthin ((le_max_right ..).trans_lt (rich x (hRS hx) y hy))

end E571.Pat
