import Submission.WireExpand.Base

/-! # Finite expansion of a decorated skeleton

Before expanding a dart we reserve the old blockers, every remaining boundary label,
and every remaining footprint. For the recursive call we permanently add the labels
of the consumed prefix (excluding the new start) and the consumed dart's footprint.
Only strict interiors must avoid blockers; neither final endpoint is required to do so.
-/

namespace Erdos713.WireExpand

variable {P V D U : Type*}

/-- A uniform upper bound on the number of labels a local supplier is asked to block.
`k` counts darts, `ℓ` counts local steps, and `s`, `f` bound state and footprint sizes. -/
def expansionBudget (k ℓ s f avoidCard : ℕ) : ℕ :=
  avoidCard + (k + 2) * ((ℓ + 2) * s + 2 * f + 2)

private theorem request_le_budget (k ℓ s f old : ℕ) :
    old + ((k + 1) * s + k * f) ≤ expansionBudget k ℓ s f old := by
  have h : s + f ≤ (ℓ + 2) * s + 2 * f + 2 := by rw [Nat.add_mul]; omega
  calc
    _ ≤ old + (k + 2) * (s + f) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

private theorem advance_le_budget {k ℓ s f old used : ℕ}
    (h : used ≤ old + (ℓ * s + f)) :
    expansionBudget k ℓ s f used ≤ expansionBudget (k + 1) ℓ s f old := by
  let c := (ℓ + 2) * s + 2 * f + 2
  have hc : ℓ * s + f ≤ c := by dsimp [c]; rw [Nat.add_mul]; omega
  change used + (k + 2) * c ≤ old + ((k + 2) + 1) * c
  rw [Nat.add_one_mul (k + 2) c]
  omega

private def labels [DecidableEq P] (g : U → Finset P) : List U → Finset P
  | [] => ∅
  | x :: xs => g x ∪ labels g xs

private theorem subset_labels [DecidableEq P] (g : U → Finset P) {xs : List U} {x : U}
    (hx : x ∈ xs) : g x ⊆ labels g xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Finset.subset_union_left
    · exact (ih hy).trans Finset.subset_union_right

private theorem labels_disjoint [DecidableEq P] (g : U → Finset P) {xs : List U} {C : Finset P}
    (h : ∀ x ∈ xs, Disjoint (g x) C) : Disjoint (labels g xs) C := by
  induction xs with
  | nil => simp [labels]
  | cons x xs ih =>
    exact Finset.disjoint_union_left.mpr ⟨h x (.head _), ih fun y hy => h y (.tail _ hy)⟩

private theorem labels_card [DecidableEq P] (g : U → Finset P) {xs : List U} {s : ℕ}
    (h : ∀ x ∈ xs, (g x).card ≤ s) : (labels g xs).card ≤ xs.length * s := by
  induction xs with
  | nil => simp [labels]
  | cons x xs ih =>
    calc
      _ ≤ (g x).card + (labels g xs).card := Finset.card_union_le ..
      _ ≤ s + xs.length * s := Nat.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))
      _ = _ := by simp [Nat.add_one_mul, Nat.add_comm]

private def reserve [DecidableEq P] (old states feet : Finset P) : Finset P :=
  old ∪ (states ∪ feet)

private theorem old_subset [DecidableEq P] (old states feet : Finset P) :
    old ⊆ reserve old states feet := Finset.subset_union_left

private theorem states_subset [DecidableEq P] (old states feet : Finset P) :
    states ⊆ reserve old states feet := Finset.subset_union_left.trans Finset.subset_union_right

private theorem feet_subset [DecidableEq P] (old states feet : Finset P) :
    feet ⊆ reserve old states feet := Finset.subset_union_right.trans Finset.subset_union_right

private theorem disjoint_reserve [DecidableEq P] {C old states feet : Finset P}
    (ho : Disjoint C old) (hs : Disjoint C states) (hf : Disjoint C feet) :
    Disjoint C (reserve old states feet) :=
  Finset.disjoint_union_right.mpr ⟨ho, Finset.disjoint_union_right.mpr ⟨hs, hf⟩⟩

private theorem reserve_card [DecidableEq P] (old states feet : Finset P) :
    (reserve old states feet).card ≤ old.card + (states.card + feet.card) :=
  (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_union_le ..) _)

/-- The footprint exception does not interfere with any reserved set disjoint from it. -/
private theorem safe_of_sdiff [DecidableEq P] {X B F C : Finset P}
    (safe : Disjoint X (B \ F)) (hc : C ⊆ B) (hf : Disjoint F C) : Disjoint X C :=
  safe.mono_right (Finset.subset_sdiff.mpr ⟨hc, hf.symm⟩)

/-- Glue at `b`, which appears just once and is now a strict interior state. The second
route's blockers `B` protect the prefix against its interiors, but not against `z`:
that last disjointness is supplied separately. -/
private def splice {lab : V → Finset P} {adj : V → V → Prop} {a b z : V} {m n : ℕ}
    {A B avoid : Finset P} (r : Route lab adj a b m A) (t : Route lab adj b z n B)
    (hr : ∀ x ∈ r.inside, Disjoint (lab x) avoid) (hb : Disjoint (lab b) avoid)
    (ho : avoid ⊆ B) (hp : ∀ x ∈ a :: r.inside, lab x ⊆ B)
    (hz : ∀ x ∈ a :: r.inside, Disjoint (lab x) (lab z)) :
    Route lab adj a z (m + n) avoid where
  inside := r.inside ++ b :: t.inside
  length_eq := by simp [← r.length_eq, ← t.length_eq]; omega
  chain := by
    simpa only [List.append_assoc, List.cons_append] using
      (List.isChain_cons_split.mpr ⟨r.chain, t.chain⟩ :
        (a :: (r.inside ++ b :: (t.inside ++ [z]))).IsChain adj)
  apart := by
    have hl : ((a :: r.inside) ++ [b]).Pairwise (fun x y => Disjoint (lab x) (lab y)) := r.apart
    obtain ⟨left, _, toJoint⟩ := List.pairwise_append.mp hl
    have h : ((a :: r.inside) ++ (b :: (t.inside ++ [z]))).Pairwise
        (fun x y => Disjoint (lab x) (lab y)) := by
      refine List.pairwise_append.mpr ⟨left, t.apart, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact toJoint x hx _ (.head _)
      rcases List.mem_append.mp hy with hy | hy
      · exact ((t.safe _ hy).mono_right (hp _ hx)).symm
      · obtain rfl := List.mem_singleton.mp hy
        exact hz _ hx
    simpa only [List.cons_append, List.append_assoc] using h
  safe := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hr _ hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact (t.safe _ hx).mono_right ho

variable {src dst : D → V} {lab : V → Finset P} {foot : D → Finset P}
  {adj : V → V → Prop} {a z : V} {k ℓ s f : ℕ} {avoid : Finset P}

/-- Expand each dart of a nonempty skeleton by an `ℓ`-step route. A call to `supply`
may reuse its own mandatory footprint, but no other label in its request `B`.
The footprint bound and supplier are needed only for darts occurring in `sk.word`.
Adjacency need not be symmetric, and the original endpoints need not avoid `avoid`. -/
theorem Skeleton.expand [DecidableEq P] (sk : Skeleton src dst lab foot a z k avoid)
    (hk : 0 < k) (hlab : ∀ x, (lab x).card ≤ s) (hfoot : ∀ d ∈ sk.word, (foot d).card ≤ f)
    (supply : ∀ d ∈ sk.word, ∀ B : Finset P, B.card ≤ expansionBudget k ℓ s f avoid.card →
      Nonempty (Route lab adj (src d) (dst d) ℓ (B \ foot d))) :
    Nonempty (Route lab adj a z (k * ℓ) avoid) := by
  induction k generalizing a avoid with
  | zero => omega
  | succ n ih =>
    rcases sk with ⟨w, len, connect, apart, footApart, cross, safeFoot, safeState⟩
    cases w with
    | nil => simp at len
    | cons d w =>
      change a :: dst d :: w.map dst = src d :: (w.map src ++ [z]) at connect
      obtain ⟨rfl, links⟩ := List.cons.inj connect
      have nlen : w.length = n := Nat.succ.inj len
      let bounds := src d :: dst d :: w.map dst
      let B := reserve avoid (labels lab bounds) (labels foot (d :: w))
      have oldB : avoid ⊆ B := old_subset ..
      have stateB {x : V} (hx : x ∈ bounds) : lab x ⊆ B :=
        (subset_labels lab hx).trans (states_subset ..)
      have footB {e : D} (he : e ∈ d :: w) : foot e ⊆ B :=
        (subset_labels foot he).trans (feet_subset ..)
      have cost : B.card ≤ expansionBudget (n + 1) ℓ s f avoid.card := by
        have h₁ := labels_card (xs := bounds) lab (s := s) (fun x _ => hlab x)
        have h₂ := labels_card (xs := d :: w) foot hfoot
        have hc := (reserve_card avoid (labels lab bounds) (labels foot (d :: w))).trans
          (Nat.add_le_add_left (Nat.add_le_add h₁ h₂) _)
        exact (by simpa only [bounds, List.length_cons, List.length_map, nlen] using hc :
          B.card ≤ avoid.card + (((n + 1) + 1) * s + (n + 1) * f)).trans
            (request_le_budget ..)
      obtain ⟨r⟩ := supply d (.head _) B cost
      have firstSafe : ∀ x ∈ r.inside, Disjoint (lab x) avoid := fun x hx =>
        safe_of_sdiff (r.safe x hx) oldB (safeFoot d (.head _))
      by_cases hw : w = []
      · subst w
        have lastEq : dst d = z := (List.cons.inj links).1
        have one : n = 0 := nlen.symm
        let out : Route lab adj (src d) (dst d) ℓ avoid := { r with safe := firstSafe }
        simpa only [one, Nat.zero_add, Nat.one_mul, ← lastEq] using (show Nonempty _ from ⟨out⟩)
      · -- The consumed prefix includes the start, but not the join `dst d`.
        let preLabels := labels lab (src d :: r.inside)
        let next := reserve avoid preLabels (foot d)
        have prefixApart {C : Finset P} (hc : C ⊆ B) (hf : Disjoint (foot d) C)
            (hs : Disjoint (lab (src d)) C) : Disjoint preLabels C := by
          apply labels_disjoint
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hs
          · exact safe_of_sdiff (r.safe x hx) hc hf
        have laterState {x : V} (hx : x ∈ dst d :: w.map dst) : Disjoint preLabels (lab x) :=
          prefixApart (stateB (.tail _ hx)) (cross d (.head _) _ (.tail _ hx))
            ((List.pairwise_cons.mp apart).1 x hx)
        have laterFoot {e : D} (he : e ∈ w) : Disjoint (foot d) (foot e) :=
          (List.pairwise_cons.mp footApart).1 _ (List.mem_map_of_mem he)
        have laterPrefix {e : D} (he : e ∈ w) : Disjoint preLabels (foot e) :=
          prefixApart (footB (.tail _ he)) (laterFoot he) (cross e (.tail _ he) _ (.head _)).symm
        let tail : Skeleton src dst lab foot (dst d) z n next := {
          word := w
          length_eq := nlen
          connect := links
          apart := apart.of_cons
          foot_apart := footApart.of_cons
          cross := fun e he x hx => cross e (.tail _ he) x (.tail _ hx)
          safeFoot := fun e he => disjoint_reserve (safeFoot e (.tail _ he))
            (laterPrefix he).symm (laterFoot he).symm
          safeState := by
            intro x hx
            have hs := List.mem_of_mem_tail hx
            have hb : x ∈ dst d :: w.map dst := links ▸ List.mem_append_left _ hs
            exact disjoint_reserve (safeState x hs) (laterState hb).symm
              (cross d (.head _) x (.tail _ hb)).symm }
        -- The new blockers grow by at most `ℓ*s + f`, paid for by one fewer dart.
        have preCard : preLabels.card ≤ ℓ * s := by
          simpa only [preLabels, List.length_cons, r.length_eq] using
            (labels_card (xs := src d :: r.inside) lab (fun x _ => hlab x))
        have tailCost : expansionBudget n ℓ s f next.card ≤
            expansionBudget (n + 1) ℓ s f avoid.card :=
          advance_le_budget ((reserve_card ..).trans
            (Nat.add_le_add_left (Nat.add_le_add preCard (hfoot d (.head _))) _))
        have positive : 0 < n := nlen ▸ List.length_pos_iff.mpr hw
        obtain ⟨t⟩ := ih tail positive (fun e he => hfoot e (.tail _ he))
          (fun e he C hC => supply e (.tail _ he) C (hC.trans tailCost))
        have safeJoint : Disjoint (lab (dst d)) avoid := by
          apply safeState
          cases w with
          | nil => contradiction
          | cons e es =>
            have eq : dst d = src e := (List.cons.inj links).1
            exact eq ▸ List.mem_cons_self
        have endMem : z ∈ dst d :: w.map dst := by rw [links]; simp
        have joined := splice r t firstSafe safeJoint (old_subset ..)
          (fun _ hx => (subset_labels lab hx).trans (states_subset ..))
          (fun _ hx => (laterState endMem).mono_left (subset_labels lab hx))
        exact ⟨by simpa only [Nat.succ_mul, Nat.add_comm ℓ] using joined⟩

/-- Pointwise supplier interface for `Skeleton.expand`. No decidable equality instances
are needed in this statement. The route indexed by `∅` supplies length, chain and
apartness; the separate condition describes precisely which blocker labels may occur. -/
theorem Skeleton.expand_of_pointwise (sk : Skeleton src dst lab foot a z k avoid)
    (hk : 0 < k) (hlab : ∀ x, (lab x).card ≤ s) (hfoot : ∀ d ∈ sk.word, (foot d).card ≤ f)
    (supply : ∀ d ∈ sk.word, ∀ B : Finset P, B.card ≤ expansionBudget k ℓ s f avoid.card →
      ∃ r : Route lab adj (src d) (dst d) ℓ ∅,
        ∀ x ∈ r.inside, ∀ p ∈ lab x, p ∈ foot d ∨ p ∉ B) :
    Nonempty (Route lab adj a z (k * ℓ) avoid) := by
  classical
  apply sk.expand hk hlab hfoot
  intro d hd B hB
  obtain ⟨r, safe⟩ := supply d hd B hB
  refine ⟨{ r with safe := ?_ }⟩
  intro x hx
  apply Finset.disjoint_left.mpr
  intro p hp hblocked
  obtain ⟨inB, notFoot⟩ := Finset.mem_sdiff.mp hblocked
  exact (safe x hx p hp).elim notFoot (fun notB => notB inB)

end Erdos713.WireExpand
