import Submission.SortedPairs
import Submission.TwoPairs

/-! # A successor permutation for oriented bipartite edges

Sort and pair the edges incident to each vertex by their opposite endpoints. A common
alternating coloring of the two pairings orients the edges. At each vertex match the
incoming edges to the outgoing ones, with at most one descent in opposite endpoints.
-/

namespace Erdos184.Turns

variable {E V : Type*}

private abbrev Fiber (A : E → V) (v : V) := {e // A e = v}

/-- At a fixed vertex, retain just the incidences with a specified color. -/
private abbrev Flag (A : E → V) (c : E → Bool) (b : Bool) (v : V) :=
  {x : Fiber A v // c x.val = b}

/-- Local cost measured in the order of the *opposite* endpoint `B`. -/
private def localCost [LinearOrder V] {A : E → V} {c : E → Bool} {v : V} (B : E → V)
    (m : Flag A c true v ≃ Flag A c false v) (i : Flag A c true v) : ℕ :=
  if B (m i).val.val < B i.val.val then 1 else 0

/-- Sort on each fiber of `A`, and assemble the local swaps into an involution of `E`.
Any coloring toggled by this involution then admits a cheap matching on every fiber. -/
private theorem exists_side_pairing [Fintype E] [LinearOrder V] (A B : E → V)
    (hinj : Function.Injective (fun e => (A e, B e)))
    (heven : ∀ v, Even (Fintype.card (Fiber A v))) :
    ∃ p : Equiv.Perm E, Function.Involutive p ∧ (∀ e, p e ≠ e) ∧
      ∀ c : E → Bool, (∀ e, c (p e) = !(c e)) → ∀ v,
        ∃ m : Flag A c true v ≃ Flag A c false v, (∑ i, localCost B m i) ≤ 1 := by
  have pairs (v : V) : ∃ q : Equiv.Perm (Fiber A v), Function.Involutive q ∧
      (∀ i, q i ≠ i) ∧ ∀ c : E → Bool, (∀ i, c (q i).val = !(c i.val)) →
        ∃ m : Flag A c true v ≃ Flag A c false v, (∑ i, localCost B m i) ≤ 1 := by
    let : LinearOrder (Fiber A v) := LinearOrder.lift' (fun i => B i.val) fun {i j} hij =>
      Subtype.ext (hinj (Prod.ext (i.property.trans j.property.symm) hij))
    obtain ⟨k, hk⟩ := heven v
    obtain ⟨q, hq, hn, hm⟩ := exists_sorted_pairs (E := Fiber A v) (hk.trans (two_mul k).symm)
    refine ⟨q, hq, hn, fun c hc => ?_⟩
    obtain ⟨m, hm⟩ := hm (fun i => c i.val) hc
    rw [Finset.card_filter] at hm
    exact ⟨m, hm⟩
  choose q hq hn hm using pairs
  let p : Equiv.Perm E := Equiv.ofFiberEquiv q
  have apply_p (v : V) (i : Fiber A v) : p i.val = (q v i).val := by
    obtain ⟨e, rfl⟩ := i
    rfl
  refine ⟨p, fun e => ?_, fun e he => ?_, fun c hc v => ?_⟩
  · let i : Fiber A (A e) := ⟨e, rfl⟩
    change p (q (A e) i).val = e
    rw [apply_p _ (q (A e) i), hq (A e) i]
  · exact hn (A e) ⟨e, rfl⟩ (Subtype.ext he)
  · exact hm v c fun i => (congrArg c (apply_p v i)).symm.trans (hc i.val)

/-- The two side pairings have a common alternating coloring. On the lower side
use the complementary coloring, since an edge points *into* its lower endpoint
exactly when its color is false. -/
private theorem exists_colored_matchings [Fintype E] [LinearOrder V] (U D : E → V)
    (hUD : Function.Injective (fun e => (U e, D e)))
    (hU : ∀ v, Even (Fintype.card (Fiber U v))) (hD : ∀ v, Even (Fintype.card (Fiber D v))) :
    ∃ c : E → Bool,
      (∀ v, ∃ m : Flag U c true v ≃ Flag U c false v, (∑ i, localCost D m i) ≤ 1) ∧
      (∀ v, ∃ m : Flag D (fun e => !(c e)) true v ≃ Flag D (fun e => !(c e)) false v,
        (∑ i, localCost U m i) ≤ 1) := by
  obtain ⟨p, hp, hpn, upper⟩ := exists_side_pairing U D hUD hU
  have hDU : Function.Injective (fun e => (D e, U e)) :=
    fun _ _ h => hUD (congrArg Prod.swap h)
  obtain ⟨q, hq, hqn, lower⟩ := exists_side_pairing D U hDU hD
  obtain ⟨c, hc⟩ := exists_toggle_coloring p q hp hq hpn hqn
  exact ⟨c, upper c (fun e => (hc e).1),
    lower (fun e => !(c e)) (fun e => congrArg Bool.not (hc e).2)⟩

/-- With color `c` at the upper side and `!c` at the lower side, each edge has
exactly one incidence of color `b`. For `b = true` this is its incoming incidence. -/
private abbrev Side (U D : E → V) (c : E → Bool) (b : Bool) :=
  (Σ v, Flag U c b v) ⊕ (Σ v, Flag D (fun e => !(c e)) b v)

private def incidenceEquiv (U D : E → V) (c : E → Bool) (b : Bool) : Side U D c b ≃ E where
  toFun := Sum.elim (fun x => x.2.val.val) (fun x => x.2.val.val)
  invFun e := if h : c e = b then .inl ⟨U e, ⟨⟨e, rfl⟩, h⟩⟩
    else .inr ⟨D e, ⟨⟨e, rfl⟩, Bool.not_eq_iff.mpr h⟩⟩
  left_inv := by
    rintro (⟨_, ⟨⟨e, rfl⟩, he⟩⟩ | ⟨_, ⟨⟨e, rfl⟩, he⟩⟩) <;> dsimp
    · rw [dif_pos he]
    · rw [dif_neg (Bool.not_eq_iff.mp he)]
  right_inv e := by dsimp; split <;> rfl

/-- The two families of local matchings biject all incoming incidences to all outgoing
incidences. Forgetting the incidences on both sides produces the successor on edges. -/
private theorem glue_matchings (U D : E → V) (c : E → Bool)
    (mU : ∀ v, Flag U c true v ≃ Flag U c false v)
    (mD : ∀ v, Flag D (fun e => !(c e)) true v ≃ Flag D (fun e => !(c e)) false v) :
    ∃ f : Equiv.Perm E,
      (∀ v (i : Flag U c true v), f i.val.val = (mU v i).val.val) ∧
      (∀ v (i : Flag D (fun e => !(c e)) true v), f i.val.val = (mD v i).val.val) := by
  let a := incidenceEquiv U D c true
  let z := incidenceEquiv U D c false
  let m : Side U D c true ≃ Side U D c false :=
    (Equiv.sigmaCongrRight mU).sumCongr (Equiv.sigmaCongrRight mD)
  let f := a.symm.trans (m.trans z)
  have follow (x : Side U D c true) : f (a x) = z (m x) := by simp [f]
  exact ⟨f, fun v i => follow (.inl ⟨v, i⟩), fun v i => follow (.inr ⟨v, i⟩)⟩

/-- Count by incoming incidence: a cost of at most one per vertex on each side
costs at most twice the number of vertex labels in total. -/
private theorem sum_le_by_incidence [Fintype E] [Fintype V] [DecidableEq V]
    (U D : E → V) (c : E → Bool) (g : E → ℕ)
    (hU : ∀ v, (∑ i : Flag U c true v, g i.val.val) ≤ 1)
    (hD : ∀ v, (∑ i : Flag D (fun e => !(c e)) true v, g i.val.val) ≤ 1) :
    (∑ e, g e) ≤ 2 * Fintype.card V := by
  have bound (A : E → V) (d : E → Bool)
      (h : ∀ v, (∑ i : Flag A d true v, g i.val.val) ≤ 1) :
      (∑ x : (Σ v, Flag A d true v), g x.2.val.val) ≤ Fintype.card V := by
    rw [Fintype.sum_sigma]
    calc _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => h v
         _ = _ := by simp
  rw [← (incidenceEquiv U D c true).sum_comp g, Fintype.sum_sum_type, two_mul]
  exact add_le_add (bound U c hU) (bound D _ hD)

/-- Orient the edges (`true` means `D → U`) and permute them so that successors meet
on the same side at the same vertex. There are at most two descents per vertex label
in total, one allowed for each of its two copies in the bipartition. -/
theorem exists_bip_perm_toggle [Fintype E] [DecidableEq E] [Fintype V] [LinearOrder V]
    (U D : E → V) (hUD : Function.Injective (fun e => (U e, D e)))
    (hU : ∀ v, Even (Fintype.card {e // U e = v})) (hD : ∀ v, Even (Fintype.card {e // D e = v})) :
    ∃ (c : E → Bool) (f : Equiv.Perm E), (∀ e, c (f e) = !(c e)) ∧
      (∀ e, (if c e then U e else D e) = (if c (f e) then D (f e) else U (f e))) ∧
      (∑ e : E, (if (if c (f e) then U (f e) else D (f e)) < (if c e then D e else U e)
        then 1 else 0 : ℕ)) ≤ 2 * Fintype.card V := by
  obtain ⟨c, matchesU, matchesD⟩ := exists_colored_matchings U D hUD hU hD
  choose mU hmU using matchesU
  choose mD hmD using matchesD
  obtain ⟨f, fU, fD⟩ := glue_matchings U D c mU mD
  let src (e : E) := if c e then D e else U e
  let dst (e : E) := if c e then U e else D e
  let good (e : E) := c (f e) = !(c e) ∧ dst e = src (f e)
  let cost (e : E) : ℕ := if dst (f e) < src e then 1 else 0
  have upper (v : V) (i : Flag U c true v) :
      good i.val.val ∧ cost i.val.val = localCost D (mU v) i := by
    simp [good, cost, src, dst, fU v i, localCost, i.property, (mU v i).property,
      i.val.property, (mU v i).val.property]
  have lower (v : V) (i : Flag D (fun e => !(c e)) true v) :
      good i.val.val ∧ cost i.val.val = localCost U (mD v) i := by
    have hi := Bool.eq_false_of_not_eq_true' i.property
    have hj := Bool.eq_true_of_not_eq_false' (mD v i).property
    simp [good, cost, src, dst, fD v i, localCost, hi, hj, i.val.property, (mD v i).val.property]
  have hg (e : E) : good e := by
    obtain ⟨x, rfl⟩ := (incidenceEquiv U D c true).surjective e
    rcases x with ⟨v, i⟩ | ⟨v, i⟩
    · exact (upper v i).1
    · exact (lower v i).1
  refine ⟨c, f, fun e => (hg e).1, fun e => (hg e).2, ?_⟩
  apply sum_le_by_incidence U D c cost
  · intro v
    simpa only [fun i => (upper v i).2] using hmU v
  · intro v
    simpa only [fun i => (lower v i).2] using hmD v

/-- Endpoint alignment and descent bound for the bipartite successor permutation. -/
theorem exists_bip_perm [Fintype E] [DecidableEq E] [Fintype V] [LinearOrder V]
    (U D : E → V) (hUD : Function.Injective (fun e => (U e, D e)))
    (hU : ∀ v, Even (Fintype.card {e // U e = v})) (hD : ∀ v, Even (Fintype.card {e // D e = v})) :
    ∃ (c : E → Bool) (f : Equiv.Perm E),
      (∀ e, (if c e then U e else D e) = (if c (f e) then D (f e) else U (f e))) ∧
      (∑ e : E, (if (if c (f e) then U (f e) else D (f e)) < (if c e then D e else U e)
        then 1 else 0 : ℕ)) ≤ 2 * Fintype.card V := by
  obtain ⟨c, f, _, halign, hcost⟩ := exists_bip_perm_toggle U D hUD hU hD
  exact ⟨c, f, halign, hcost⟩

end Erdos184.Turns
