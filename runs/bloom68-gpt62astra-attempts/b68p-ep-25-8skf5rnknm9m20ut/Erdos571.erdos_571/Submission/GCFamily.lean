import Submission.GCPaths

/-! Build good path sets in increasing order of length. The uniform constants in the
induction are chosen before the host graph, but the sets themselves depend on the host. -/
namespace E571.GC
open SimpleGraph Finset Function
variable {V : Type}

/-- The newly excluded words at level `j`: all proper positive windows were good. -/
noncomputable def cuts [Fintype V] (G : SimpleGraph V) (good : ∀ i, Finset (Seq V i)) (j : ℕ) :=
  open Classical in admissible G good j \ good j

@[simp] theorem mem_cuts [Fintype V] {G : SimpleGraph V} {good : ∀ i, Finset (Seq V i)}
    {j : ℕ} {p : Seq V j} : p ∈ cuts G good j ↔ p ∈ admissible G good j ∧ p ∉ good j := by
  classical
  exact mem_sdiff

private theorem adm_congr [Fintype V] (G : SimpleGraph V) {g g' : ∀ i, Finset (Seq V i)} {j : ℕ}
    (he : ∀ l, 0 < l → l < j → g l = g' l) : admissible G g j = admissible G g' j := by
  ext p
  simp only [HE.mem_adm]
  constructor <;> rintro ⟨hp, hw⟩ <;> refine ⟨hp, ?_⟩ <;> intro i l h hl hlj
  · rw [← he l hl hlj]; exact hw i l h hl hlj
  · rw [he l hl hlj]; exact hw i l h hl hlj

private noncomputable def trim {j : ℕ} (S : Finset (Seq V j)) (L : ℕ) :=
  open Classical in S \ rich S L

private theorem mem_trim {j L : ℕ} {S : Finset (Seq V j)} {p : Seq V j} :
    p ∈ trim S L ↔ p ∈ S ∧ p ∉ rich S L := by classical exact mem_sdiff

/-- Keeping only the non-rich fibers enforces the extraction threshold. -/
private theorem trim_bound {j : ℕ} (S : Finset (Seq V j)) (L : ℕ) (x y : V) :
    (fiber (trim S L) x y).card ≤ L := by
  classical
  by_cases hn : (fiber (trim S L) x y).Nonempty
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨hp, hx, hy⟩ := HE.mem_fib.mp hp
    obtain ⟨hp, hnr⟩ := mem_trim.mp hp
    have small : (fiber S x y).card ≤ L := le_of_not_gt fun h ↦
      hnr (HE.mem_rch.mpr ⟨hp, by rwa [hx, hy]⟩)
    apply le_trans (card_le_card ?_) small
    intro q hq
    obtain ⟨hq, hx, hy⟩ := HE.mem_fib.mp hq
    exact HE.mem_fib.mpr ⟨(mem_trim.mp hq).1, hx, hy⟩
  · simp [not_nonempty_iff_eq_empty.mp hn]

private theorem base_fiber (S : Finset (Seq V 1)) (x y : V) : (fiber S x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, h0, h1⟩ := HE.mem_fib.mp hp
  obtain ⟨_, h0', h1'⟩ := HE.mem_fib.mp hq
  funext i
  fin_cases i
  · exact h0.trans h0'.symm
  · exact h1.trans h1'.symm

/-- For any preassigned penalty `B`, non-routing bounds the mass of all cuts
at each level through `t+1`. At level one every path is good. -/
theorem build_family (ex : HighExtraction) (rt : HighRouting) (P : Pat) (m K B : ℕ)
    (hK : 0 < K) (hB : 0 < B) (t : ℕ) (ht : t ≤ m) :
    ∃ F D : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (col : V → Bool), Proper G col → ∀ d ≥ D, 0 < d → (∀ v, G.degree v ≤ K*d) →
      ¬ Route P m G → ∃ g : ∀ i, Finset (Seq V i),
        (∀ i, 0 < i → i ≤ t+1 → ∀ x y, (fiber (g i) x y).card ≤ F) ∧
        ∀ i, 0 < i → i ≤ t+1 → B*(cuts G g i).card ≤ Fintype.card V * d^i := by
  classical
  induction t with
  | zero =>
    refine ⟨1, 0, ?_⟩
    intro V _ _ G _ col hc d _ _ hdeg hnr
    refine ⟨paths G, ?_, ?_⟩
    · intro i hi hil x y
      obtain rfl : i = 1 := by omega
      exact base_fiber _ _ _
    · intro i _ _
      have empty : cuts G (paths G) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨ha, hng⟩ := mem_cuts.mp hp
        exact hng (mem_paths.mpr (HE.mem_adm.mp ha).1)
      simp [empty]
  | succ t ih =>
    obtain ⟨F, D, prev⟩ := ih (by omega)
    let j := t+1+1
    have hj : 2 ≤ j := by dsimp [j]; omega
    obtain ⟨h, M, hh, hM, route⟩ := rt P m j hj (by dsimp [j]; omega)
    obtain ⟨L, D', extract⟩ := ex h j M K B F hh hj hM hK hB
    refine ⟨max F L, max D D', ?_⟩
    intro V _ _ G _ col hc d hd hpos hdeg hnr
    obtain ⟨g, hg, hcuts⟩ := prev G col hc d ((le_max_left ..).trans hd) hpos hdeg hnr
    let S := admissible G g j
    have mass : B*(rich S L).card < Fintype.card V * d^j := by
      apply lt_of_not_ge
      intro hmany
      obtain ⟨r⟩ := extract G col hc d ((le_max_right ..).trans hd) hpos hdeg g
        (fun i hi hij ↦ hg i hi (by dsimp [j] at hij; omega)) hmany
      exact hnr (route r)
    let g' : ∀ i, Finset (Seq V i) := update g j (trim S L)
    have old {i : ℕ} (hi : i < j) : g' i = g i := update_of_ne hi.ne ..
    have new_eq : g' j = trim S L := update_self ..
    have agree {i : ℕ} (hi : i ≤ j) : admissible G g' i = admissible G g i :=
      adm_congr G (fun _ _ hl ↦ old (hl.trans_le hi))
    refine ⟨g', ?_, ?_⟩
    · intro i hi hil x y
      change i ≤ j at hil
      rcases hil.lt_or_eq with hlt | rfl
      · rw [old hlt]; exact (hg i hi (by dsimp [j] at hlt; omega) x y).trans (le_max_left ..)
      · rw [new_eq]; exact (trim_bound S L x y).trans (le_max_right ..)
    · intro i hi hil
      change i ≤ j at hil
      rcases hil.lt_or_eq with hlt | rfl
      · have eq : cuts G g' i = cuts G g i := by unfold cuts; rw [agree hlt.le, old hlt]
        rw [eq]; exact hcuts i hi (by dsimp [j] at hlt; omega)
      · have sub : cuts G g' j ⊆ rich S L := by
          intro p hp
          obtain ⟨ha, hng⟩ := mem_cuts.mp hp
          rw [new_eq] at hng
          have ha' : p ∈ S := by rwa [agree (i := j) le_rfl] at ha
          exact by_contra fun hnot ↦ hng (mem_trim.mpr ⟨ha', hnot⟩)
        exact (Nat.mul_le_mul_left B (card_le_card sub)).trans mass.le

end E571.GC
