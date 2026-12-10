import Submission.Upper.Length.Assembly
import Submission.Upper.Length.Chains

/-!
# Uniform rich-tree length completion

For every `2 ≤ j ≤ ell`, sufficiently many rows of integral density and
sufficiently large internally disjoint length-`j` bundles force the actual
universal two-apex length-`ell` subdivided biclique. All constants precede the
finite host graph. This is the full length-completion conclusion, not an
assumption or an abstract completion interface.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Erdos571.Upper
open Finset Function SimpleGraph CompleteTree Length

/-- **Uniform length completion for every `2 ≤ j ≤ ell`.**

The relation is used only on `X × Y`. Restricting the row set never changes
its original terminal neighbours. Three disjoint trees are selected first;
row branch vertices are selected only afterward. The relation bundles are
then used with a fixed avoidance budget to realize every edge path. -/
theorem uniform_length_completion (K A j ell m : ℕ)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hj : 2 ≤ j) (hje : j ≤ ell) (hm : 1 ≤ m) :
    ∃ Q d₀ X₀ : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ) (v : V) (X Y : Finset V) (R : V → V → Prop) [DecidableRel R],
        d₀ ≤ d → (∀ w, G.degree w ≤ K * d) →
        (∀ x ∈ X, G.Adj v x) → X₀ ≤ X.card →
        Y.card ≤ (K * d) ^ (j - 1) →
        (∀ x ∈ X, d ^ (j - 1) ≤ A * (Y.filter (R x)).card) →
        (∀ x ∈ X, ∀ y ∈ Y, R x y → PathBundle G j Q x y) →
        universalGraph ell m ⊑ G := by
  classical
  let r := ell % j
  let q := ell / j
  let k := q * j
  have hjpos : 0 < j := by omega
  have hr : r < j := Nat.mod_lt ell hjpos
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hjpos).mpr (by simpa using hje)
  have hlen : k + r = ell := by
    have hh := Nat.mod_add_div ell j
    simpa [k, q, r, Nat.mul_comm, Nat.add_comm] using hh
  have hk : k ≤ ell := by omega
  have hell : 1 ≤ ell := by omega
  let B := size m (r + 1) + m + 1 + (m * m) * ell + ell + 2
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hmB : m ≤ B := by dsimp [B]; omega
  let bs : Fin 3 → ℕ := ![m, m, B]
  let hs : Fin 3 → ℕ := ![r + 1, 1, 1]
  have hbs : ∀ i, 1 ≤ bs i := by intro i; fin_cases i <;> simp [bs, hm, hB]
  have hhs : ∀ i, 1 ≤ hs i := by intro i; fin_cases i <;> simp [hs]
  have hhsj : ∀ i, hs i ≤ j := by
    intro i
    fin_cases i <;> dsimp [hs] <;> omega
  obtain ⟨Q₁, d₁, N₁, C, hC, extract⟩ :=
    uniform_forest K A j 3 1 bs hs hK hA hj hbs hhs hhsj
  refine ⟨max Q₁ B, max d₁ 1, N₁ + C * B, ?_⟩
  intro V _ _ G _ d v X Y R _ hd hΔ hXv hX hY hrow hbundles
  have hXZ : ∀ x ∈ X, x ∉ ({v} : Finset V) := by
    intro x hx
    simpa only [mem_singleton] using (G.ne_of_adj (hXv x hx)).symm
  obtain ⟨X', hX', ⟨F⟩, hfrac⟩ := extract G d X Y {v} R
    ((le_max_left _ _).trans hd) (by omega) (by simp) hΔ hXZ hY hrow
    (fun x hx y hy hR => (le_max_left _ _).trans (hbundles x hx y hy hR).count_le)
  have hX'B : B ≤ X'.card := by nlinarith
  let f : (CompleteTree.graph m (r + 1)).Copy G := F.tree 0
  let g : (CompleteTree.graph m 1).Copy G := F.tree 1
  let reservoir : (CompleteTree.graph B 1).Copy G := F.tree 2
  let P : Finset V := Y.filter (fun y => ∀ x ∈ X', R x y)
  have hleafP (i : Fin 3) (w : Fin (hs i) → Fin (bs i)) :
      F.tree i (leaf (bs i) (hs i) w) ∈ P := by
    exact mem_filter.mpr ⟨F.leaves i w, fun x hx => F.common x hx i w⟩
  have hPB : B ≤ P.card := by
    let leaves : Fin B → V := fun a => reservoir (leaf B 1 (fun _ => a))
    have hinj : Injective leaves := by
      intro a b hab
      have hh := leaf_injective B 1 (reservoir.injective hab)
      exact congrFun hh 0
    have hmem : ∀ a, leaves a ∈ P := fun a => hleafP 2 (fun _ => a)
    calc
      B = (univ.image leaves).card := by rw [card_image_of_injective _ hinj]; simp
      _ ≤ P.card := card_le_card (by intro w hw; obtain ⟨a, _, rfl⟩ := mem_image.mp hw; exact hmem a)
  let S : Bool → Finset V := fun c => if c then P else X'
  have hS : ∀ c, B ≤ (S c).card := by intro c; cases c <;> assumption
  have step : ∀ c, ∀ x ∈ S c, ∀ y ∈ S (!c), ∀ Z : Finset V,
      Z.card < B → ∃ p : FPath G j,
        p.val.start = x ∧ p.val.finish = y ∧ Disjoint p.interior Z := by
    intro c x hx y hy Z hZ
    cases c
    · change x ∈ X' at hx
      change y ∈ P at hy
      obtain ⟨hyY, hxy⟩ := mem_filter.mp hy
      exact (hbundles x (hX' hx) y hyY (hxy x hx)).avoids Z (hZ.trans_le (le_max_right _ _))
    · change x ∈ P at hx
      change y ∈ X' at hy
      obtain ⟨hxY, hyx⟩ := mem_filter.mp hx
      obtain ⟨p, hpy, hpx, hpZ⟩ :=
        (hbundles y (hX' hy) x hxY (hyx y hy)).avoids Z (hZ.trans_le (le_max_right _ _))
      exact ⟨p.reverse, by simpa using hpx, by simpa using hpy, by simpa using hpZ⟩
  have left_data : ∃ (left : Fin m ↪ V) (s : V),
      (∀ a, left a ∈ S (startSide q)) ∧
      (∀ a, left a ∉ copyVertices f) ∧ s ∉ copyVertices f ∧
      (∀ a, left a ≠ s) ∧ (∀ a, G.Adj s (left a)) := by
    cases hc : startSide q with
    | false =>
      have hcard : Fintype.card (Fin m) ≤ Fintype.card X' := by simpa using hmB.trans hX'B
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      let left : Fin m ↪ V := e.trans (Function.Embedding.subtype _)
      have hlX (a) : left a ∈ X' := (e a).property
      refine ⟨left, v, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; simpa [hc, S] using hlX a
      · intro a ha
        obtain ⟨t, ht⟩ := (mem_copyVertices _ _).mp ha
        exact F.rows (left a) (hlX a) 0 t ht.symm
      · intro hv
        obtain ⟨t, ht⟩ := (mem_copyVertices _ _).mp hv
        exact F.avoid 0 t (by simpa [f, ht])
      · intro a; exact (G.ne_of_adj (hXv (left a) (hX' (hlX a)))).symm
      · intro a; exact hXv (left a) (hX' (hlX a))
    | true =>
      let left : Fin m ↪ V := {
        toFun := fun a => g (leaf m 1 (fun _ => a))
        inj' := by
          intro a b hab
          exact congrFun (leaf_injective m 1 (g.injective hab)) 0 }
      let s := g (root m 1)
      refine ⟨left, s, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; simpa [hc, S, left, g, bs, hs] using hleafP 1 (fun _ => a)
      · intro a ha
        obtain ⟨t, ht⟩ := (mem_copyVertices _ _).mp ha
        exact F.disjoint 1 0 (by decide) _ _ ht.symm
      · intro hv
        obtain ⟨t, ht⟩ := (mem_copyVertices _ _).mp hv
        exact F.disjoint 1 0 (by decide) _ _ ht.symm
      · intro a heq
        have he := g.injective heq
        cases he
      · intro a
        exact g.toHom.map_rel (root_child_adj m 0 a)
  obtain ⟨left, s, hleftS, hleft, hsout, hls, hleftadj⟩ := left_data
  let dst (e : Fin m × Fin m) := f (leaf m (r + 1) (Fin.cons e.2 (fun _ => e.1)))
  let Z := copyVertices f ∪ univ.image left ∪ {s}
  have hZcard : Z.card ≤ size m (r + 1) + m + 1 := by
    have h₁ := card_union_le (copyVertices f ∪ univ.image left) ({s} : Finset V)
    have h₂ := card_union_le (copyVertices f) (univ.image left)
    have him : (univ.image left).card = m := by rw [card_image_of_injective _ left.injective]; simp
    simp only [card_copyVertices, card_node, him, card_singleton] at h₁ h₂
    change (copyVertices f ∪ univ.image left ∪ {s}).card ≤ _
    omega
  have hchoose (e : Fin m × Fin m) (W : Finset V)
      (hW : W.card ≤ Z.card + Fintype.card (Fin m × Fin m) * k) :
      ∃ p : FPath G k, p.val.start = left e.1 ∧ p.val.finish = dst e ∧ Disjoint p.interior W := by
    have hne : left e.1 ≠ dst e := by
      intro heq
      exact hleft e.1 ((mem_copyVertices _ _).mpr ⟨_, heq.symm⟩)
    have hdst : dst e ∈ S true := hleafP 0 (Fin.cons e.2 (fun _ => e.1))
    have hbudget : W.card + q * j + 2 ≤ B := by
      have hmulk : (m * m) * k ≤ (m * m) * ell := Nat.mul_le_mul_left _ hk
      simp only [Fintype.card_prod, Fintype.card_fin] at hW
      dsimp [B]
      change W.card + k + 2 ≤ _
      omega
    exact chain G S j B (by omega) hS step q hq (left e.1) (dst e) (hleftS e.1) hdst hne W hbudget
  obtain ⟨paths, hpaths, hpairwise⟩ := path_family G k (fun e : Fin m × Fin m => left e.1) dst Z hchoose
  exact complete_from_chains G ell m k r hell hlen f left s hleft hsout hls hleftadj paths
    (fun e => (hpaths e).1) (fun e => (hpaths e).2.1) (fun e => (hpaths e).2.2) hpairwise

end Erdos571.Upper
