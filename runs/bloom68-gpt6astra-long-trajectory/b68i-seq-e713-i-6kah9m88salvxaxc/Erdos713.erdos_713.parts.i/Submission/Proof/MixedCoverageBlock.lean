import Submission.Proof.SingleWeakSource

/-! Mixed heavy fallback: only the two private centre-to-outer spokes must
be active. The fallback uses a third outer as free middle; agreement of
centre vectors proves BOTH active spokes, without an active incoming edge. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector WeakSector.SourcePlan SingleWeak
open scoped Classical
namespace MixedCoverage
variable {V : Type*}

def ActiveBlock (T : SimpleGraph V) (v : Fin 5 → V) : Prop :=
  T.Adj (v 3) (v 0) ∧ T.Adj (v 4) (v 2)

/-- An injective literal seed, carrying the exact sixteen active grid spokes. -/
structure ActiveSeed (T G : SimpleGraph V) where
  copy : seedGraph.Copy G
  active : ∀ i, T.Adj (copy (centerIndex i)) (copy (outerIndex i))

lemma seedTag_outer : ∀ i, seedTag (outerIndex i) = .inl (.inr i) := by decide +kernel

/-- This is Lemma 3.1 itself, not an assumed heavy-case interface. -/
theorem fresh_two_port_block (T K : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4)
    (p q r : V) (f t : ℕ) (ht : 3*f+2 ≤ t) (U V' W : Finset V)
    (hW : W.card ≤ f) (hU : f+2+t.choose 2 ≤ U.card) (hV : f+2+t.choose 2 ≤ V'.card)
    (B : Fin t → V) (g : V → Fin t → V) (hB : Function.Injective B)
    (hBdata : ∀ i, role (B i) = 3 ∧ K.Adj p (B i))
    (hdata : ∀ A ∈ U ∪ V', role A = 2 ∧ K.Adj p A ∧ Function.Injective (g A) ∧
      ∀ i, role (g A i) = 1 ∧ g A i ∈ Set.univ ∧ T.Adj (g A i) A ∧ K.Adj (g A i) (B i))
    (hq : ∀ A ∈ U, K.Adj q A) (hr : ∀ C ∈ V', K.Adj r C) :
    ∃ v : Fin 5 → V, Function.Injective v ∧ (∀ i, v i ∉ W) ∧ (BlockCertificate K Set.univ p q r v ∧ ActiveBlock T v) := by
  obtain ⟨A,hAU,hAW,hcase⟩ := redundant_middle_dichotomy f t ht U V' W hW hU hV B g hB
    (fun A hA => (hdata A hA).2.2.1)
  have hA := hdata A (mem_union_left _ hAU)
  rcases hcase with ⟨C,hCV,hCW,hCA,i,hBi,hAi,hCi,hACi⟩ |
    ⟨C₀,h₀,C₁,h₁,h₀W,h₁W,h₀A,h₁A,h₀₁,i,j,hij,hiW,hjW,he₀i,he₀j,he₁i,he₁j⟩
  · have hC := hdata C (mem_union_right _ hCV)
    have ha := hA.2.2.2 i
    have hc := hC.2.2.2 i
    have hAB : A ≠ B i := by intro h; have hh := congrArg role h; rw [hA.1,(hBdata i).1] at hh; cases hh
    have hBC : B i ≠ C := by intro h; have hh := congrArg role h; rw [(hBdata i).1,hC.1] at hh; cases hh
    refine ⟨![A,B i,C,g A i,g C i],
      five_injective role A (B i) C (g A i) (g C i) hAB hCA.symm hBC hACi hA.1
        (Or.inr (hBdata i).1) hC.1 ha.1 hc.1,?_,?_⟩
    · intro k; fin_cases k <;> simp_all
    · exact ⟨⟨hA.2.1,hq A hAU,(hBdata i).2,hC.2.1,hr C hCV,
        hTK ha.2.2.1,ha.2.2.2,hc.2.2.2,hTK hc.2.2.1,ha.2.1,hc.2.1⟩,
        ha.2.2.1,hc.2.2.1⟩
  · have hC₀ := hdata C₀ (mem_union_right _ h₀)
    have hC₁ := hdata C₁ (mem_union_right _ h₁)
    have ha := hA.2.2.2 i
    have ha' := hA.2.2.2 j
    have hxy : g A i ≠ g A j := hA.2.2.1.ne hij
    refine ⟨![A,C₁,C₀,g A i,g A j],
      five_injective role A C₁ C₀ (g A i) (g A j) h₁A.symm h₀A.symm h₀₁.symm hxy
        hA.1 (Or.inl hC₁.1) hC₀.1 ha.1 ha'.1,?_,?_⟩
    · intro k; fin_cases k <;> simp_all
    · have hactiveC : T.Adj (g A j) C₀ := by
        simpa only [he₀j] using (hC₀.2.2.2 j).2.2.1
      refine ⟨⟨hA.2.1,hq A hAU,hC₁.2.1,hC₀.2.1,hr C₀ h₀,hTK ha.2.2.1,?_,?_,?_,ha.2.1,ha'.2.1⟩,
        ha.2.2.1,hactiveC⟩
      · change K.Adj (g A i) C₁
        exact hTK (by simpa only [he₁i] using (hC₁.2.2.2 i).2.2.1)
      · change K.Adj (g A j) C₁
        exact hTK (by simpa only [he₁j] using (hC₁.2.2.2 j).2.2.1)
      · change K.Adj (g A j) C₀
        exact hTK hactiveC
/-- Eight fresh five-vertex blocks, not a marked subdivision assumption. -/
theorem seed_from_active_blocks (T K : SimpleGraph V) (p : Fin 8 → V)
    (hp : Function.Injective p) (f : Fin 8 → Fin 5 → V)
    (hf : Function.Injective (fun j : Fin 8 × Fin 5 => f j.1 j.2))
    (hfresh : ∀ j k, f j k ∉ univ.image p)
    (hblock : ∀ j, BlockCertificate K Set.univ (p (anchorBlock j))
      (p (otherSlot (slot j 0))) (p (otherSlot (slot j 1))) (f j))
    (hactive : ∀ j, ActiveBlock T (f j)) :
    Nonempty (ActiveSeed T K) := by
  let value : SeedTag → V := (Sum.elim p (fun j : Fin 8 × Fin 5 => f j.1 j.2)) ∘ blockTag
  have hinj : Function.Injective value := (seed_batches_injective p hp f hf hfresh).comp blockTag_injective
  have hpm (j : Fin 8) : K.Adj (p (anchorBlock j)) (f j 1) := (hblock j).2.2.1
  have hpa (i : Fin 16) : K.Adj (p (anchorSlot i)) (f (blockSlot i) (blockPort i)) := by
    unfold blockPort
    split_ifs
    · exact (hblock (blockSlot i)).1
    · exact (hblock (blockSlot i)).2.2.2.1
  have hqa (i : Fin 16) : K.Adj (p (otherSlot i)) (f (blockSlot i) (blockPort i)) := by
    have he := slot_parity i
    unfold blockPort
    split_ifs with hi
    · simp only [hi,if_true] at he
      simpa only [he] using (hblock (blockSlot i)).2.1
    · simp only [hi,if_false] at he
      simpa only [he] using (hblock (blockSlot i)).2.2.2.2.1
  have hab (i : Fin 16) : K.Adj (f (blockSlot i) (blockPort i)) (f (blockSlot i) (blockCenter i)) := by
    unfold blockPort blockCenter
    split_ifs
    · exact (hblock (blockSlot i)).2.2.2.2.2.1.symm
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.2.2.1.symm
  have hbm (i : Fin 16) : K.Adj (f (blockSlot i) (blockCenter i)) (f (blockSlot i) 1) := by
    unfold blockCenter
    split_ifs
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.1
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.2.1
  have he : ∀ x y, SeedRequired x y → K.Adj (value x) (value y) := by
    intro x y h
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp only [SeedRequired] at h <;> simp only [value,Function.comp_apply,blockTag,Sum.elim_inl,Sum.elim_inr] <;> try contradiction
    · rcases h with rfl | rfl
      · exact hpa y
      · exact hqa y
    · subst x; exact hpm _
    · rcases h with rfl | rfl
      · exact (hpa x).symm
      · exact (hqa x).symm
    · subst y; exact hab x
    · subst y; exact (hpm _).symm
    · subst x; exact (hbm y).symm
    · subst y; exact (hab x).symm
    · subst y; exact hbm x
  let cp : seedGraph.Copy K := {
    toHom := { toFun := fun i => value (seedTag i)
               map_rel' := Finite713.edgeGraph_hom
                 (f := fun i => value (seedTag i)) (es := seedEdges)
                 (fun e he' => he _ _ (seed_edges_checked e he')) }
    injective' := hinj.comp seedTag_injective }
  refine ⟨⟨cp,?_⟩⟩
  intro i
  change T.Adj (value (seedTag (centerIndex i))) (value (seedTag (outerIndex i)))
  rw [seedTag_center,seedTag_outer]
  change T.Adj (f (blockSlot i) (blockCenter i)) (f (blockSlot i) (blockPort i))
  unfold blockCenter blockPort
  split_ifs
  · exact (hactive (blockSlot i)).1
  · exact (hactive (blockSlot i)).2


end MixedCoverage
