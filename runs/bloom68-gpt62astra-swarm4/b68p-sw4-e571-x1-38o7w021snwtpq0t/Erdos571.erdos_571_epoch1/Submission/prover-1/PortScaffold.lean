import Submission.PortTopo
import Submission.PortCount
import Submission.PortGlue

/-!
# Dense rows on a fixed scaffold

We discard ample kernel placements hitting a forbidden set at a stem, then
restrict the survivors to the scaffold. In one restriction fiber, port tuples
are lossless: together with the fixed scaffold they determine the placement.
All counting is on finite pieces, not on the ambient template type.
-/

namespace Erdos571.Port.Join

open Finset SimpleGraph

variable {X V : Type*} {T : SimpleGraph X} {G : SimpleGraph V} {B K : Part X}
  {s : X → Bool} {c : V → Bool} {a d Q A : ℕ} (D : Join T s B K a)

/-- The stem label as a kernel vertex. -/
def coreStem (i : Fin a) : K.verts := ⟨D.stem i, D.stem_mem i⟩

theorem stem_not_port (i : Fin a) : D.stem i ∉ Set.range D.port :=
  fun h ↦ D.stem_unpinned i ((D.k_root _ (D.stem_mem i)).mpr (.inr h))

@[simp] theorem mem_scaffold_verts {x : X} :
    x ∈ D.scaffold.verts ↔ x ∈ K.verts ∧ x ∉ Set.range D.port := by
  classical
  simp only [scaffold, mem_sdiff, mem_map, mem_univ, true_and, Set.mem_range]

theorem scaffold_verts_subset : D.scaffold.verts ⊆ K.verts :=
  fun _ hx ↦ (D.mem_scaffold_verts.mp hx).1

theorem card_scaffold_add : D.scaffold.verts.card + a = K.verts.card := by
  classical
  have hsub : univ.map D.port ⊆ K.verts := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (D.corePort i).prop
  simpa only [scaffold, card_map, card_univ, Fintype.card_fin] using
    card_sdiff_add_card_eq_card hsub

/-- Each realized row entry is adjacent to the seed stem, since stems belong
 to the fixed part of the kernel. -/
theorem row_adj {f₀ g : Placement T K G s c} {r : Fin a → V}
    (hagrees : ∀ x : K.verts, x.val ∉ Set.range D.port → g.val x = f₀.val x)
    (hport : ∀ i, g.val (D.corePort i) = r i) (i : Fin a) :
    G.Adj (f₀.val (D.coreStem i)) (r i) := by
  rw [← hagrees (D.coreStem i) (D.stem_not_port i), ← hport i]
  exact g.val.toHom.map_adj (v := D.coreStem i) (w := D.corePort i) (D.stem_edge i)

variable [Fintype V] [DecidableRel G.Adj]

/-- Take a largest fiber of the restriction to the scaffold in a given nonempty
family `U`. Reading the ports gives exactly as many distinct rows as there are
placements in that fiber. -/
theorem exists_scaffold_fiber (hfixed : (Shape D.scaffold T).Connected)
    (hdeg : ∀ v, G.degree v ≤ d) (U : Finset (Placement T K G s c)) (hne : U.Nonempty) :
    ∃ f₀ ∈ U, ∃ R : Finset (Fin a → V),
      U.card ≤ R.card * (Fintype.card V * d ^ (D.scaffold.verts.card - 1)) ∧
      ∀ r ∈ R, ∃ g ∈ U,
        (∀ x : K.verts, x.val ∉ Set.range D.port → g.val x = f₀.val x) ∧
        ∀ i, g.val (D.corePort i) = r i := by
  classical
  let tag (f : Placement T K G s c) : Placement T D.scaffold G s c :=
    cut D.scaffold_verts_subset f
  let fiber (p : Placement T D.scaffold G s c) := U.filter fun f ↦ tag f = p
  obtain ⟨p, hp, hmax⟩ := (U.image tag).exists_max_image (fun p ↦ (fiber p).card) (hne.image tag)
  have hcount := U.card_le_mul_card_image (f := tag) (fiber p).card hmax
  obtain ⟨f₀, hf₀, rfl⟩ := mem_image.mp hp
  let F := fiber (tag f₀)
  have agrees (g : Placement T K G s c) (hg : g ∈ F) (x : K.verts)
      (hx : x.val ∉ Set.range D.port) : g.val x = f₀.val x := by
    let z : D.scaffold.verts := ⟨x.val, D.mem_scaffold_verts.mpr ⟨x.prop, hx⟩⟩
    exact congrArg (fun p : Placement T D.scaffold G s c ↦ p.val z)
      (show tag g = tag f₀ from (mem_filter.mp hg).2)
  let row (g : Placement T K G s c) (i : Fin a) := g.val (D.corePort i)
  have hrows : (F.image row).card = F.card := by
    apply card_image_of_injOn
    intro g hg g' hg' he
    apply Subtype.ext
    apply Copy.ext
    intro x
    by_cases hx : x.val ∈ Set.range D.port
    · obtain ⟨i, hi⟩ := hx
      rw [show x = D.corePort i from Subtype.ext hi.symm]
      exact congrFun he i
    · exact (agrees g hg x hx).trans (agrees g' hg' x hx).symm
  refine ⟨f₀, hf₀, F.image row, ?_, ?_⟩
  · rw [hrows]
    exact hcount.trans (Nat.mul_le_mul_left F.card <| (U.image tag).card_le_univ.trans
      (card_placements_le (s := s) (c := c) hfixed hdeg))
  · intro r hr
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hr
    exact ⟨g, (mem_filter.mp hg).1, agrees g hg, fun _ ↦ rfl⟩

/-- Discard placements whose stem falls in any forbidden set. We bound the
union of all bad placements, without needing them to be ample or disjoint. -/
private theorem exists_survivors (hK : (Shape K T).Connected) (hdeg : ∀ v, G.degree v ≤ d)
    (S : Fin a → Finset V) (hbudget : 2 * Q * (∑ i, (S i).card) ≤ Fintype.card V)
    (habund : open Classical in Fintype.card V * d ^ (K.verts.card - 1) ≤
      Q * #{f : Placement T K G s c | Ample A f}) :
    ∃ U : Finset (Placement T K G s c),
      Fintype.card V * d ^ (K.verts.card - 1) ≤ 2 * Q * U.card ∧
      ∀ f ∈ U, Ample A f ∧ ∀ i, f.val (D.coreStem i) ∉ S i := by
  classical
  let ample := univ.filter fun f : Placement T K G s c ↦ Ample A f
  let hit (i : Fin a) := univ.filter fun f : Placement T K G s c ↦ f.val (D.coreStem i) ∈ S i
  let bad := univ.biUnion hit
  let U := ample \ bad
  have hbad : bad.card ≤ (∑ i, (S i).card) * d ^ (K.verts.card - 1) := calc
    _ ≤ ∑ i, (hit i).card := card_biUnion_le
    _ ≤ ∑ i, (S i).card * d ^ (K.verts.card - 1) := sum_le_sum fun i _ ↦
      card_placements_at_mem_le (s := s) (c := c) hK (D.coreStem i) (S i) hdeg
    _ = _ := (sum_mul ..).symm
  have hloss : 2 * Q * bad.card ≤ Fintype.card V * d ^ (K.verts.card - 1) := calc
    _ ≤ 2 * Q * ((∑ i, (S i).card) * d ^ (K.verts.card - 1)) := Nat.mul_le_mul_left _ hbad
    _ = (2 * Q * (∑ i, (S i).card)) * d ^ (K.verts.card - 1) := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hbudget
  refine ⟨U, ?_, ?_⟩
  · have split : ample.card ≤ U.card + bad.card := card_le_card_sdiff_add_card
    have h := habund.trans (Nat.mul_le_mul_left Q split)
    rw [Nat.mul_add] at h
    rw [Nat.mul_assoc] at hloss ⊢
    omega
  · intro f hf
    obtain ⟨hf₁, hf₂⟩ := mem_sdiff.mp hf
    refine ⟨(mem_filter.mp hf₁).2, fun i hi ↦ hf₂ ?_⟩
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

variable [Nonempty V]

/-- Integer-cutoff version: each stem may forbid up to `⌊n / (2Q(a+1))⌋`
vertices. No strict inequality or divisibility assumption is needed. -/
theorem scaffold_rows_of_card_le_div (hK : (Shape K T).Connected)
    (hfixed : (Shape D.scaffold T).Connected) (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d)
    (hQ : 1 ≤ Q) (S : Fin a → Finset V)
    (hsmall : ∀ i, (S i).card ≤ Fintype.card V / (2 * Q * (a + 1)))
    (habund : open Classical in Fintype.card V * d ^ (K.verts.card - 1) ≤
      Q * #{f : Placement T K G s c | Ample A f}) :
    ∃ (f₀ : Placement T K G s c) (R : Finset (Fin a → V)),
      (∀ i, f₀.val (D.coreStem i) ∉ S i) ∧
      d ^ a ≤ (2 * Q) * R.card ∧
      ∀ r ∈ R, ∃ g : Placement T K G s c, Ample A g ∧
        (∀ x : K.verts, x.val ∉ Set.range D.port → g.val x = f₀.val x) ∧
        ∀ i, g.val (D.corePort i) = r i := by
  classical
  have hbudget : 2 * Q * (∑ i, (S i).card) ≤ Fintype.card V := by
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hQ)]
    calc
      _ ≤ ∑ _ : Fin a, Fintype.card V / (2 * Q * (a + 1)) := sum_le_sum fun i _ ↦ hsmall i
      _ = a * (Fintype.card V / (2 * Q) / (a + 1)) := by simp [Nat.div_div_eq_div_mul]
      _ ≤ (a + 1) * (Fintype.card V / (2 * Q) / (a + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ a)
      _ ≤ _ := Nat.mul_div_le _ _
  obtain ⟨U, hU, hclean⟩ := D.exists_survivors hK hdeg S hbudget habund
  have hpos : 0 < Fintype.card V * d ^ (K.verts.card - 1) := Nat.mul_pos Fintype.card_pos (pow_pos hd _)
  obtain ⟨f₀, hf₀, R, hR, hreal⟩ := D.exists_scaffold_fiber hfixed hdeg U
    (card_pos.mp <| Nat.pos_of_mul_pos_left <| hpos.trans_le hU)
  refine ⟨f₀, R, (hclean f₀ hf₀).2, ?_, ?_⟩
  · -- Connectedness makes the scaffold nonempty, so the truncated exponents split exactly.
    have hsc : 0 < D.scaffold.verts.card :=
      card_pos.mpr ⟨hfixed.nonempty.some.val, hfixed.nonempty.some.prop⟩
    have hexp : K.verts.card - 1 = D.scaffold.verts.card - 1 + a := by
      have := D.card_scaffold_add
      omega
    let b := Fintype.card V * d ^ (D.scaffold.verts.card - 1)
    apply Nat.le_of_mul_le_mul_left (c := b) _ (Nat.mul_pos Fintype.card_pos (pow_pos hd _))
    calc
      b * d ^ a = Fintype.card V * d ^ (K.verts.card - 1) := by rw [hexp, pow_add]; exact Nat.mul_assoc ..
      _ ≤ 2 * Q * U.card := hU
      _ ≤ (2 * Q) * (R.card * b) := Nat.mul_le_mul_left _ hR
      _ = b * ((2 * Q) * R.card) := by ac_rfl
  · intro r hr
    obtain ⟨g, hg, hagrees, hport⟩ := hreal r hr
    exact ⟨g, (hclean g hg).1, hagrees, hport⟩

/-- Abundant ample placements contain a dense relation of port rows over a
single scaffold, with every seed stem outside its prescribed forbidden set.
`row_adj` turns each row realization into adjacency to the seed stems. -/
theorem scaffold_rows (hK : (Shape K T).Connected) (hfixed : (Shape D.scaffold T).Connected)
    (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d) (hQ : 1 ≤ Q) (S : Fin a → Finset V)
    (hsmall : ∀ i, (2 * Q * (a + 1)) * (S i).card < Fintype.card V)
    (habund : open Classical in Fintype.card V * d ^ (K.verts.card - 1) ≤
      Q * #{f : Placement T K G s c | Ample A f}) :
    ∃ (f₀ : Placement T K G s c) (R : Finset (Fin a → V)),
      (∀ i, f₀.val (D.coreStem i) ∉ S i) ∧
      d ^ a ≤ (2 * Q) * R.card ∧
      ∀ r ∈ R, ∃ g : Placement T K G s c, Ample A g ∧
        (∀ x : K.verts, x.val ∉ Set.range D.port → g.val x = f₀.val x) ∧
        ∀ i, g.val (D.corePort i) = r i := by
  apply D.scaffold_rows_of_card_le_div hK hfixed hd hdeg hQ S _ habund
  intro i
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [Nat.mul_comm]
  exact (hsmall i).le

end Erdos571.Port.Join
