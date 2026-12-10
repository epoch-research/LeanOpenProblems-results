import Submission.BranchInterfaces
import Submission.BranchFanCount

/-! # The terminal fan

After filtering paths and pinning a prefix, build disjoint branches at its
last vertex. At each new child, pack tails disjoint off that child. The same
construction for length-zero tails puts the children themselves in `U`. -/

noncomputable section
namespace Erdos571.Branch

open Finset FanAux

variable {V : Type} {G : SimpleGraph V}

/-- Greedy packing with an indexed result: the entire image already chosen
fits in the blocking budget passed to `fresh`. -/
private theorem pack {α : Type} [Fintype α] (n : ℕ) (P : (α → V) → Prop)
    (fresh : ∀ W : Finset V, W.card ≤ n * Fintype.card α →
      ∃ f : α ↪ V, (∀ a, f a ∉ W) ∧ P f) :
    ∃ e : Fin n × α ↪ V, ∀ i, P (fun a => e (i,a)) := by
  classical
  induction n with
  | zero => exact ⟨⟨fun t => t.1.elim0, fun {t} => t.1.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    have hcap := Nat.mul_le_mul_right (Fintype.card α) (Nat.le_succ n)
    obtain ⟨old, hold⟩ := ih (fun W hW => fresh W (hW.trans hcap))
    let W := univ.image old
    have hW : W.card ≤ n * Fintype.card α := by simpa [W] using (card_image_le (s := univ) (f := old))
    obtain ⟨f, hf, hP⟩ := fresh W (hW.trans hcap)
    have hne (a : α) (t : Fin n × α) : f a ≠ old t := by
      exact fun he => hf a (he ▸ mem_image_of_mem old (mem_univ t))
    let rows : Fin (n+1) → α → V := Fin.cons (f : α → V) (fun i a => old (i,a))
    have hinj : Function.Injective (fun t : Fin (n+1) × α => rows t.1 t.2) := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => Prod.ext rfl (f.injective h)
      · exact fun h => (hne _ _ h).elim
      · exact fun h => (hne _ _ h.symm).elim
      · exact fun h => congrArg (Prod.map Fin.succ id) (old.injective h)
    exact ⟨⟨_, hinj⟩, Fin.cases hP hold⟩

/-- A block consists of one child and `n` rows of `h` off-child vertices. -/
private abbrev Block (n h : ℕ) := Option (Fin n × Fin h)

private def row {n h : ℕ} (f : Block n h → V) (b : Fin n) : Word V h :=
  Fin.cons (f none) (fun z => f (some (b,z)))

private def TailOK {h : ℕ} (G : SimpleGraph V) (U : Finset V) (w : Word V h) : Prop :=
  IsPath G w ∧ w (Fin.last h) ∈ U

open scoped Classical in
private def BranchOK {n h : ℕ} (G : SimpleGraph V) (r : V) (U F : Finset V)
    (f : Block n h → V) : Prop :=
  (∀ a, f a ∉ insert r F) ∧ G.Adj r (f none) ∧ ∀ b, TailOK G U (row f b)

/-- Units of suffix supply: first pay for all vertices of earlier blocks,
then for the off-child vertices of earlier tails at the new child. -/
private def budget (n h : ℕ) := n*h*h + n*(n*h+1)*(h+1)

private lemma child_scale (n h D : ℕ) : D^1 * (n*h*h * D^(h-1)) = n*h*h * D^h := by
  cases h <;> simp [pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

variable [Fintype V] {D : ℕ}

open scoped Classical in
/-- Clean away the partial gadget `W`, then pin the first edge. The new
child has many *different* continuations avoiding the root, `F`, and `W`. -/
private theorem next_child (ct : Counts) (hD : Bounded G D) {n h : ℕ} {r : V} {U F : Finset V}
    (hmany : budget n h * D^h < (pool G (h+1) r U F).card)
    (W : Finset V) (hW : W.card ≤ n*(n*h+1)) :
    ∃ c : V, G.Adj r c ∧ n*h*h * D^(h-1) < (pool G h c U (insert r (F ∪ W))).card := by
  let A := pool G (h+1) r U F
  have hA (w) (hw : w ∈ A) := mem_pool.mp hw
  have hclean := retain ct hD (K := n*h*h) A (fun w hw => ⟨(hA w hw).1, (hA w hw).2.1⟩)
    W hW (by simpa [budget] using hmany)
  let B := A.filter (fun w => Off w W)
  have hB : ∀ w ∈ B, IsPath G w ∧ w 0 = r ∧ w (Fin.last (h+1)) ∈ U ∧ Off w (F ∪ W) := by
    intro w hw
    obtain ⟨hw, hoff⟩ := mem_filter.mp hw
    obtain ⟨hp, hx, hu, hf⟩ := hA w hw
    exact ⟨hp, hx, hu, fun i => notMem_union.mpr ⟨hf _, hoff i⟩⟩
  obtain ⟨q, hq, hroot, hpool⟩ := pin ct hD (s := 1) (l := h) (Nat.add_comm 1 h)
    r U (F ∪ W) B hB (by omega) (by rw [child_scale]; simpa using hclean)
  exact ⟨q (Fin.last 1), hroot ▸ hq.2 0, by simpa using hpool⟩

open scoped Classical in
/-- Pack the `n` rows at one child. Each step blocks every off-child vertex
in the earlier rows; simplicity keeps the new row away from its own start. -/
private theorem pack_arms (ct : Counts) (hD : Bounded G D) {n h : ℕ} {c : V} {U Q : Finset V}
    (hmany : n*h*h * D^(h-1) < (pool G h c U Q).card) :
    ∃ e : Fin n × Fin h ↪ V, (∀ t, e t ∉ insert c Q) ∧
      ∀ b, TailOK G U (Fin.cons c (fun z => e (b,z))) := by
  let P (f : Fin h → V) := (∀ z, f z ∉ insert c Q) ∧ TailOK G U (Fin.cons c f)
  let A := pool G h c U Q
  have fresh (W : Finset V) (hW : W.card ≤ n * Fintype.card (Fin h)) :
      ∃ f : Fin h ↪ V, (∀ z, f z ∉ W) ∧ P f := by
    have hA (w) (hw : w ∈ A) := mem_pool.mp hw
    have hclean := retain ct hD (K := 0) (B := n*h) A (fun w hw => ⟨(hA w hw).1, (hA w hw).2.1⟩)
      W (by simpa using hW) (by simpa using hmany)
    obtain ⟨w, hw⟩ := card_pos.mp (by simpa only [Nat.zero_mul] using hclean)
    obtain ⟨hw, hoff⟩ := mem_filter.mp hw
    obtain ⟨hp, hx, hu, hQ⟩ := hA w hw
    let f : Fin h ↪ V := ⟨Fin.tail w, hp.1.comp (Fin.succ_injective _)⟩
    have heq : Fin.cons c (f : Fin h → V) = w := hx ▸ Fin.cons_self_tail w
    refine ⟨f, hoff, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with he | hz
      · exact Fin.succ_ne_zero i (hp.1 (he.trans hx.symm))
      · exact hQ i.succ hz
    · rw [heq]
      exact ⟨hp, hu⟩
  obtain ⟨e, he⟩ := pack n P fresh
  exact ⟨e, fun t => (he t.1).1 t.2, fun b => (he b).2⟩

private theorem fresh_block (ct : Counts) (hD : Bounded G D) {n h : ℕ} {r : V} {U F : Finset V}
    (hmany : budget n h * D^h < (pool G (h+1) r U F).card)
    (W : Finset V) (hW : W.card ≤ n * Fintype.card (Block n h)) :
    ∃ f : Block n h ↪ V, (∀ a, f a ∉ W) ∧ BranchOK G r U F f := by
  classical
  obtain ⟨c, ha, hc⟩ := next_child ct hD hmany W (by simpa [Block] using hW)
  let Q := insert r (F ∪ W)
  have hcQ : c ∉ Q := start_clear (card_pos.mp (Nat.zero_lt_of_lt hc))
  obtain ⟨arms, hclear, hrows⟩ := pack_arms ct hD hc
  have hcnew : c ∉ Set.range arms := by
    rintro ⟨t, ht⟩
    exact hclear t (mem_insert.mpr (Or.inl ht))
  let f := arms.optionElim c hcnew
  have hf : ∀ a, f a ∉ Q := by
    rintro (_ | t)
    · exact hcQ
    · exact fun hm => hclear t (mem_insert_of_mem hm)
  refine ⟨f, fun a hw => hf a (mem_insert_of_mem (mem_union_right F hw)), ?_, ha, hrows⟩
  intro a hm
  rcases mem_insert.mp hm with he | hF
  · exact hf a (mem_insert.mpr (Or.inl he))
  · exact hf a (mem_insert_of_mem (mem_union_left W hF))

/-- Nested block coordinates for the model's fan vertices. -/
private def fanKey (n h : ℕ) : FV n h ↪ Option (Fin n × Block n h) where
  toFun
    | .apex => none
    | .child i => some (i, none)
    | .arm i b z => some (i, some (b,z))
  inj' := by intro a b; cases a <;> cases b <;> simp

private theorem realize (ct : Counts) (hD : Bounded G D) {n h : ℕ} {r : V} {U F : Finset V}
    (hmany : budget n h * D^h < (pool G (h+1) r U F).card) : HasFan G n h U F := by
  classical
  obtain ⟨e, he⟩ := pack n (BranchOK (n := n) (h := h) G r U F) (fresh_block ct hD hmany)
  have hr : r ∉ F := start_clear (card_pos.mp (Nat.zero_lt_of_lt hmany))
  have hrnew : r ∉ Set.range e := by
    rintro ⟨⟨i,a⟩, ha⟩
    exact (he i).1 a (mem_insert.mpr (Or.inl ha))
  let f := (fanKey n h).trans (e.optionElim r hrnew)
  have hroute (i b : Fin n) (k : Fin (h+1)) :
      f (tailRoute i b k) = row (fun a => e (i,a)) b k := by
    cases k using Fin.cases <;> rfl
  have hf (i a) : e (i,a) ∉ F := fun hm => (he i).1 a (mem_insert_of_mem hm)
  refine ⟨f, ?_, fun i => (he i).2.1, ?_, ?_⟩
  · intro v
    cases v with
    | apex => exact hr
    | child i => exact hf i none
    | arm i b z => exact hf i (some (b,z))
  · intro i b z
    rw [hroute, hroute]
    exact ((he i).2.2 b).1.2 z
  · intro i b
    rw [hroute]
    exact ((he i).2.2 b).2

/-- Many ordered paths from one seed to `U` supply an injectively embedded
terminal fan, avoiding the seed as well if its common prefix is nonempty. -/
theorem fanLaw (ct : Counts) : FanLaw := by
  classical
  intro j h n b hj
  refine ⟨budget n h + b*j, ?_⟩
  intro V _ G D _ hD p U Z hp hZ hmany
  let A := (paths G j).filter (fun w => w 0 = p ∧ w (Fin.last j) ∈ U)
  have hA (w) (hw : w ∈ A) : IsPath G w ∧ w 0 = p ∧ w (Fin.last j) ∈ U := by
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact ⟨by simpa [paths] using hw, he⟩
  have hclean := retain ct hD A (fun w hw => ⟨(hA w hw).1, (hA w hw).2.1⟩) Z hZ hmany
  let B := A.filter (fun w => Off w Z)
  have hB : ∀ w ∈ B, IsPath G w ∧ w 0 = p ∧ w (Fin.last j) ∈ U ∧ Off w Z := by
    intro w hw
    obtain ⟨hw, hoff⟩ := mem_filter.mp hw
    exact ⟨(hA w hw).1, (hA w hw).2.1, (hA w hw).2.2, hoff⟩
  let s := j-(h+1)
  have hlen : s+(h+1) = j := by dsimp [s]; omega
  have hpin : D^s * (budget n h * D^h) < B.card := by
    rw [Nat.mul_left_comm, ← pow_add, show s+h = j-1 by omega]
    exact hclean
  obtain ⟨q, _, _, hq⟩ := pin ct hD hlen p U Z B hB (fun _ => hp) hpin
  simpa only [s, Nat.sub_pos_iff_lt] using realize ct hD hq

end Erdos571.Branch
