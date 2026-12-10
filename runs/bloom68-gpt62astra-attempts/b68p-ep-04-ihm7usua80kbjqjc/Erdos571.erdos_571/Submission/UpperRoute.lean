import Submission.PathJoin
import Submission.UpperModel
import Submission.UpperCore

/-! Alternating chains of rich links, with a short remainder in the large-neighborhood
layers of the common set. Only vertices used by a single final model are forbidden. -/
namespace E571
open Finset StringPath
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
open scoped Classical in
private theorem blocks {B j : ℕ} (hj : 0 < j) {X Y : Finset V} (hX : B < X.card) (hY : B < Y.card)
    (rich : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ B → Link G j x y Z)
    {q : ℕ} (hq : 0 < q) {x y : V} (hx : x ∈ (if q.bodd then X else Y)) (hy : y ∈ Y)
    (hne : x ≠ y) (Z : Finset V) (hz : Z.card + 3*(q*j) + 2 ≤ B) : Link G (q*j) x y Z := by
  induction q generalizing x Z with
  | zero => omega
  | succ q ih =>
    by_cases he : q = 0
    · subst q; simpa using rich x (by simpa using hx) y hy Z (by omega)
    let pool := if q.bodd then X else Y
    have hpool : B < pool.card := by dsimp [pool]; split <;> assumption
    let avoid := insert x (insert y Z)
    have h₁ : avoid.card ≤ Z.card + 2 := (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)
    obtain ⟨c,hc,hf⟩ := exists_mem_notMem_of_card_lt_card (h₁.trans_lt (by omega : Z.card+2 < pool.card))
    have hcy : c ≠ y := by intro e; apply hf; simp [avoid,e]
    have hcZ : c ∉ Z := fun h => hf (by simp [avoid,h])
    have hlim : (insert y Z).card ≤ B := (card_insert_le ..).trans (by omega)
    have edge : Link G j x c (insert y Z) := by
      cases hb : q.bodd
      · exact rich x (by simpa [Nat.bodd_succ,hb] using hx) c (by simpa [pool,hb] using hc) _ hlim
      · exact link_symm (rich c (by simpa [pool,hb] using hc) x (by simpa [Nat.bodd_succ,hb] using hx) _ hlim)
    have hz' : Z.card + 3*(q*j+j) + 2 ≤ B := by simpa only [Nat.succ_mul] using hz
    rw [Nat.succ_mul, Nat.add_comm]
    exact link_extend edge hne hcy hcZ (fun U hu => ih (by omega) hc hcy U (by omega))

open scoped Classical in
private theorem arms {B j q : ℕ} (hj : 0 < j) (hq : 0 < q) {X Y : Finset V} (hX : B < X.card) (hY : B < Y.card)
    (rich : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ B → Link G j x y Z)
    (r : ℕ) {a b : V} (ha : a ∈ (if q.bodd then X else Y)) (hb : b ∈ layers G Y B r) (hne : b ≠ a)
    (Z : Finset V) (hz : Z.card + 3*(q*j+r) + 2 ≤ B) : Link G (q*j+r) b a Z := by
  induction r generalizing b Z with
  | zero => exact link_symm (blocks hj hX hY rich hq ha hb hne.symm Z hz)
  | succ r ih =>
    obtain ⟨c,hc,hbc,hf⟩ := layer_step hb (Z := insert a Z) ((card_insert_le ..).trans (by omega))
    have hca : c ≠ a := fun e => hf (by simp [e])
    rw [show q*j+(r+1) = 1+(q*j+r) by omega]
    exact link_extend (link_edge hbc) hne hca (fun h => hf (mem_insert_of_mem h))
      (fun U hu => ih hc hca U (by omega))

omit [Fintype V] in
open scoped Classical in
/-- Choose actual branches on each side, avoiding the two apices as well as one another. -/
private theorem choose_anchors (S : Shape) (top : Bool ↪ V) (pool : Bool → Finset V)
    (hpool : ∀ b, 2 + Fintype.card S.V < (pool b).card)
    (ha : ∀ b, ∀ v ∈ pool b, G.Adj (top b) v) :
    ∃ A : Anchors S G, ∀ v, A.point (.inr v) ∈ pool (S.side v) := by
  let base := univ.image top
  have : Nonempty V := ⟨top false⟩
  obtain ⟨f,hf,hb,hin⟩ := fresh_witnesses (J := Unit) (fun x : V => fun _ => x)
    (fun i => fun x => x ∈ pool (S.side i)) base (by
      intro i Z hz
      have hb : base.card ≤ 2 := card_image_le.trans (by simp)
      obtain ⟨v,hv,hvZ⟩ := exists_mem_notMem_of_card_lt_card (hz.trans_lt (by simpa using (lt_of_le_of_lt (Nat.add_le_add_right hb _) (hpool (S.side i)))))
      exact ⟨v,hv,fun _ _ _ => Subsingleton.elim ..,fun _ => hvZ⟩)
  have hne (b) (v) : top b ≠ f v := fun h => hb v () (h ▸ mem_image_of_mem top (mem_univ b))
  refine ⟨⟨⟨Sum.elim top f,?_⟩,fun v => ha _ _ (hf v)⟩, hf⟩
  rintro (b|x) (c|y) h
  · exact congrArg Sum.inl (top.injective h)
  · exact (hne b y h).elim
  · exact (hne c x h.symm).elim
  · exact congrArg Sum.inr (congrArg Prod.fst (hin (a₁ := (x,())) (a₂ := (y,())) h))

open scoped Classical in
/-- Uniform vertex budget (not a path-multiplicity threshold). -/
def routeBudget (S : Shape) (l : ℕ) := 10 + Fintype.card S.V + Fintype.card S.E * l + 4*(l+2)

open scoped Classical in
/-- A tuple in one neighborhood, completely rich to a common set, with one generator
in its top layer, forces the full two-apex model for every larger desired length. -/
theorem model_of_rich_layers (S : Shape) (l j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ l+1)
    (X Y : Finset V) (v xstar : V) (hX : routeBudget S l < X.card) (hY : routeBudget S l < Y.card)
    (hN : ∀ x ∈ X, G.Adj v x) (hxstar : xstar ∈ X) (hg : xstar ∈ layers G Y (routeBudget S l) j)
    (rich : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ routeBudget S l → Link G j x y Z) : Model S l G := by
  let B := routeBudget S l
  let r := (l+1)%j
  let q := (l+1)/j
  have hq : 0 < q := Nat.div_pos hjk (by omega)
  have hr : r < j := Nat.mod_lt _ (by omega)
  have hlen : q*j+r = l+1 := by dsimp [r,q]; rw [Nat.mul_comm,Nat.add_comm]; exact Nat.mod_add_div ..
  have hbig : Fintype.card S.V + 2 < B := by dsimp [B,routeBudget]; omega
  obtain ⟨b,hb,hbv⟩ := layer_drop (m := r+1) (Z := {v}) hg (by omega) (by simp; omega) (fun _ => by simpa using (hN _ hxstar).ne.symm)
  let R := G.neighborFinset b ∩ layers G Y B r
  have hR : B < R.card := (mem_filter.1 hb).2
  suffices H : ∃ (a : V) (L : Finset V), a ≠ b ∧ B < L.card ∧ (∀ x ∈ L, G.Adj a x) ∧ L ⊆ (if q.bodd then X else Y) by
    obtain ⟨a,L,hab,hL,hLa,hLs⟩ := H
    let top : Bool ↪ V := ⟨fun s => if s then b else a, by rintro (_|_) (_|_) he <;> simp_all⟩
    let pool (s : Bool) := if s then R else L
    obtain ⟨A,hA⟩ := choose_anchors (G := G) S top pool (fun s => by cases s <;> dsimp [pool] <;> omega) (by
      rintro (_|_) x hx; exact hLa _ hx; exact (G.mem_neighborFinset _ _).1 (mem_inter.1 hx).1)
    apply A.model_flexible
    intro i Z hz
    have h₁ := hA (S.left i); have h₂ := hA (S.right i)
    simp only [S.left_side, S.right_side,pool,Bool.false_eq_true,if_false,if_true] at h₁ h₂
    have hne : A.point (.inr (S.right i)) ≠ A.point (.inr (S.left i)) := by
      intro e; have := congrArg S.side (Sum.inr.inj (A.point.injective e)); simp [S.left_side,S.right_side] at this
    rw [←hlen]; apply link_symm
    exact arms (by omega : 0 < j) hq hX hY rich r (hLs h₁) (mem_inter.1 h₂).2 hne Z (by rw [hlen]; dsimp [routeBudget]; omega)
  cases h : q.bodd
  · obtain ⟨a,ha,hab⟩ := layer_drop (m := 1) (Z := {b}) hg (by omega) (by simp; omega) (by omega)
    exact ⟨a, G.neighborFinset a ∩ Y, by simpa using hab, (mem_filter.1 ha).2,
      fun x hx => (G.mem_neighborFinset _ _).1 (mem_inter.1 hx).1,inter_subset_right⟩
  · exact ⟨v,X, by simpa [ne_comm] using hbv,hX,hN,Subset.rfl⟩

end E571
