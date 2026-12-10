import Submission.E571.HeavyRoute
import Submission.E571.HeavyPack

/-! The two pins, the old vertices in their neighborhoods, and the private
replacement paths. The two pins are chosen before any old vertices. -/

namespace E571.Heavy
open Finset SimpleGraph Function
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For odd quotient the false pin is the second vertex; for even quotient it
is the center of a fan with leaves in `Y`. The other pin is always a fan center. -/
private lemma apices {X Y : Finset V} {L i h r : ℕ} {v : V}
    (mx : L < X.card) (hL : 1 ≤ L) (hx : X ⊆ G.neighborFinset v) (hr : r < i)
    (seed : ∀ x ∈ X, Bush G Y L i x) : ∃ pin : Bool → V, Injective pin ∧
    (∀ Z : Finset V, Z.card ≤ L → ∃ w, G.Adj (pin false) w ∧ w ∈ bank X Y h ∧ w ∉ Z) ∧
    (∀ Z : Finset V, Z.card ≤ L → ∃ w, G.Adj (pin true) w ∧ Bush G Y L r w ∧ w ∉ Z) := by
  classical
  have sel (j : ℕ) (hj : j ≤ i) (Z : Finset V) (hZ : Z.card ≤ L) : ∃ u ∉ Z, Bush G Y L j u := by
    obtain ⟨s,hs,hs'⟩ := exists_mem_notMem_of_card_lt_card (hZ.trans_lt mx)
    exact bush_descend (seed s hs) hs' hj hZ
  have left : ∃ u : V, ∀ Z : Finset V, Z.card ≤ L → ∃ w, G.Adj u w ∧ w ∈ bank X Y h ∧ w ∉ Z := by
    by_cases hh : h%2 = 0
    · obtain ⟨u,_,hu⟩ := sel 1 (by omega) ∅ (by simp)
      refine ⟨u,fun Z hz => ?_⟩
      obtain ⟨w,hw,hw',hy⟩ := bush_child hu hz
      exact ⟨w,hw',by simpa [bank,hh] using (show w ∈ Y from hy),hw⟩
    · refine ⟨v,fun Z hz => ?_⟩
      obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card (hz.trans_lt mx)
      exact ⟨w,(G.mem_neighborFinset _ _).mp (hx hw),by simpa [bank,hh] using hw,hw'⟩
  obtain ⟨u,hu⟩ := left
  obtain ⟨t,ht,htb⟩ := sel (r+1) (by omega) {u} (by simpa using hL)
  have htu : t ≠ u := by simpa using ht
  let pin : Bool → V := fun s => if s then t else u
  refine ⟨pin,?_,hu,?_⟩
  · intro a b he; cases a <;> cases b <;> simp_all [pin]
  · intro Z hz; obtain ⟨w,hw,hg,hy⟩ := bush_child htb hz; exact ⟨w,hg,hy,hw⟩

/-- Size sufficient for every reservation: pins, old vertices, all interiors, and
scratch space for the tail and for the successive rich-link splices. -/
def capacity (P : Pattern) (k i h r : ℕ) :=
  2 + Fintype.card P.V + Fintype.card P.E*(k-1) + 2*r + (r+1) + h*(i+1)

lemma realize (P : Pattern) {k i h r L : ℕ} (hh : 0 < h) (hr : r < i) (hlen : r+h*i = k)
    (hL : capacity P k i h r ≤ L) {v : V} {X Y : Finset V}
    (mx : L < X.card) (my : L < Y.card) (hx : X ⊆ G.neighborFinset v)
    (seed : ∀ x ∈ X, Bush G Y L i x)
    (one : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ L → Link G i x y Z) :
    Nonempty (Layout P k G) := by
  classical
  unfold capacity at hL
  obtain ⟨pin,hpin,ha,hb⟩ := apices (h := h) mx (by omega) hx hr seed
  let pins := univ.image pin
  have cp : pins.card ≤ 2 := by
    simpa only [card_univ, Fintype.card_bool] using (card_image_le : pins.card ≤ (univ : Finset Bool).card)
  have pm (s : Bool) : pin s ∈ pins := mem_image_of_mem _ (mem_univ _)
  let ok (u : P.V) (z : V) := G.Adj (pin (P.side u)) z ∧
    (P.side u = false → z ∈ bank X Y h) ∧ (P.side u = true → Bush G Y L r z)
  have oldSupply (u : P.V) (Z : Finset V) (_ : pins ⊆ Z)
      (hz : Z.card ≤ pins.card + Fintype.card P.V * Fintype.card Unit) :
      ∃ z, ok u z ∧ Injective (fun _ : Unit => z) ∧ ∀ _ : Unit, z ∉ Z := by
    simp only [Fintype.card_unit, mul_one] at hz
    cases hs : P.side u with
    | false =>
      obtain ⟨w,hw,hb',hn⟩ := ha Z (by omega)
      exact ⟨w,by simpa [ok,hs] using And.intro hw hb',fun _ _ _ => Subsingleton.elim _ _,fun _ => hn⟩
    | true =>
      obtain ⟨w,hw,hb',hn⟩ := hb Z (by omega)
      exact ⟨w,by simpa [ok,hs] using And.intro hw hb',fun _ _ _ => Subsingleton.elim _ _,fun _ => hn⟩
  obtain ⟨old,hOld,hoi,hop⟩ := pack pins (fun v (_ : Unit) => v) ok oldSupply
  have oldInj : Injective old := by
    intro a b he
    have ht : (a, ()) = (b, ()) := hoi he
    exact congrArg Prod.fst ht
  let O := (univ : Finset P.V).image old
  let base := pins ∪ O
  have bc : base.card ≤ 2 + Fintype.card P.V := by
    have ho : O.card ≤ Fintype.card P.V := card_image_le.trans (le_of_eq card_univ)
    exact (card_union_le _ _).trans (Nat.add_le_add cp ho)
  have om (u : P.V) : old u ∈ base := mem_union_right _ (mem_image_of_mem old (mem_univ u))
  let good (e : P.E) (p : PathN G k) := p.Ends (old (P.a e)) (old (P.b e))
  have edges (e : P.E) (Z : Finset V) (hbase : base ⊆ Z)
      (hz : Z.card ≤ base.card + Fintype.card P.E * Fintype.card (Fin (k-1))) :
      ∃ p : PathN G k, good e p ∧ Injective p.middle ∧ ∀ j, p.middle j ∉ Z := by
    have hne : P.b e ≠ P.a e := by
      intro he; have ht := congrArg P.side he; simp [P.side_a,P.side_b] at ht
    simp only [Fintype.card_fin] at hz
    have link := connector mx my one hh (old (P.a e)) (old (P.b e)) ((hOld _).2.1 (P.side_a e))
      ((hOld _).2.2 (P.side_b e)) (oldInj.ne hne) Z (hbase (om _)) (by omega)
    rw [hlen] at link
    obtain ⟨p,he,hi⟩ := link
    refine ⟨p,he,?_,(inside_iff _ _).mp hi⟩
    intro a b eq
    have hv := congrArg Fin.val (p.inj eq); dsimp at hv; apply Fin.ext; omega
  obtain ⟨path,hPath,hPathInj,hPathOut⟩ := pack base PathN.middle good edges
  refine ⟨{old := old, pin := pin, path := path, src := fun e => (hPath e).1,
           dst := fun e => (hPath e).2, spoke := fun u => (hOld u).1, inj := ?_}⟩
  rintro (u | (s | t)) (w | (b | j)) he <;> simp only [layMap,Sum.elim_inl,Sum.elim_inr] at he
  · rw [oldInj he]
  · exact False.elim (hop u () (he ▸ pm b))
  · exact False.elim (hPathOut j.1 j.2 (he ▸ om u))
  · exact False.elim (hop w () (he ▸ pm s))
  · rw [hpin he]
  · exact False.elim (hPathOut j.1 j.2 (he ▸ mem_union_left O (pm s)))
  · exact False.elim (hPathOut t.1 t.2 (he ▸ om w))
  · exact False.elim (hPathOut t.1 t.2 (he ▸ mem_union_left O (pm b)))
  · rw [hPathInj (a₁ := t) (a₂ := j) he]

end E571.Heavy
