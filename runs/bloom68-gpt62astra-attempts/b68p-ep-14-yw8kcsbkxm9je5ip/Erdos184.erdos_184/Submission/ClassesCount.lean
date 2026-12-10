import Submission.LocalDefs

/-! # Independence in the high-codegree graph

For an independent set `X`, count incidences and ordered pairs of distinct
terminals at each common neighbor. Cauchy–Schwarz bounds the second moment
from below; independence bounds its off-diagonal part from above. All the
counts and inequalities are over the natural numbers, with no divisions.
-/

namespace EG184.Local

/-- The high-codegree graph, before restriction to a set of terminals. -/
def codegreeGraph (t : ℕ) (A : Finset ℕ) (E : Edges) : SimpleGraph ℕ where
  Adj := AdjC t A E
  symm := ⟨by
    intro x y h
    have heq : common A E y x = common A E x y := by ext z; simp [common, and_comm]
    exact ⟨h.1.symm, heq ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma degree_le_neighbors {A : Finset ℕ} {E : Edges} (hs : Supported A E) (v : ℕ) :
    degree E v ≤ (Rotation.neighbors A E v).card := by
  refine (Finset.card_le_card (t := (Rotation.neighbors A E v).image (fun x ↦ s(v,x))) ?_).trans
    Finset.card_image_le
  intro e he
  obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hs _ heE _ (Sym2.mem_mk_right ..), heE⟩, rfl⟩

private def fiber (X : Finset ℕ) (E : Edges) (z : ℕ) := X.filter fun x => s(x,z) ∈ E

private lemma incidence_count (A X : Finset ℕ) (E : Edges) :
    ∑ z ∈ A, (fiber X E z).card = ∑ x ∈ X, (Rotation.neighbors A E x).card := by
  simp only [fiber, Rotation.neighbors, Rotation.Adj, Finset.card_filter]
  rw [Finset.sum_comm]

/-- Count triples `(z,x,y)` with `x ≠ y` first by `z`, then by `(x,y)`. -/
private lemma wedge_count (A X : Finset ℕ) (E : Edges) :
    ∑ z ∈ A, (fiber X E z).card * ((fiber X E z).card - 1) =
      ∑ b ∈ X.offDiag, (common A E b.1 b.2).card := by
  have hf (z : ℕ) : (fiber X E z).offDiag =
      X.offDiag.filter (fun b => s(b.1,z) ∈ E ∧ s(b.2,z) ∈ E) := by
    ext b
    simp only [fiber, Finset.mem_offDiag, Finset.mem_filter]
    tauto
  calc
    _ = ∑ z ∈ A, (fiber X E z).offDiag.card := Finset.sum_congr rfl fun z _ => by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    _ = _ := by simp only [hf, common, Finset.card_filter]; rw [Finset.sum_comm]

private lemma square_split (d : ℕ) : d^2 = d + d*(d-1) := by
  cases d with
  | zero => decide
  | succ n => simp [sq, Nat.mul_succ, Nat.add_comm]

/-- In the second-moment upper bound, the diagonal costs at most half of
`e²` if `2*N ≤ e`. The off-diagonal costs strictly less than the other half
if `(2*N)*c < D²`, since `e ≥ s*D`. -/
private lemma moment_contradiction {s N e c D : ℕ} (hs : 0 < s) (hdeg : s*D ≤ e)
    (hcs : e^2 ≤ N * (e + s*(s-1)*c)) (hdiag : 2*N ≤ e) (hgap : (2*N)*c < D^2) : False := by
  have h₁ : 2*(N*e) ≤ e^2 := by
    simpa only [sq, Nat.mul_assoc] using Nat.mul_le_mul_right e hdiag
  have h₂ : 2*(N*(s*(s-1)*c)) < e^2 := calc
    _ ≤ 2*(N*(s*s*c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
    _ = s^2*((2*N)*c) := by rw [sq]; ac_rfl
    _ < s^2*D^2 := Nat.mul_lt_mul_of_pos_left hgap (pow_pos hs _)
    _ = (s*D)^2 := (mul_pow ..).symm
    _ ≤ e^2 := Nat.pow_le_pow_left hdeg _
  rw [Nat.mul_add] at hcs
  omega

set_option exponentiation.threshold 2000 in
/-- Independent sets in the high-codegree graph on `S` have at most `t²`
vertices under the one-sided degree bound. No lower bound on `A.card` is needed. -/
theorem codegree_independent_card {t : ℕ} (ht : 4 ≤ t) {A S : Finset ℕ} {E : Edges}
    (hA : A.card ≤ 2*t^1000) (hs : Supported A E)
    (hd : ∀ v ∈ S, t^999 ≤ degree E v) (X : Finset ℕ) (hX : X ⊆ S)
    (hi : (X : Set ℕ).Pairwise (fun x y => ¬ (codegreeGraph t A E).Adj x y)) :
    X.card ≤ t^2 := by
  classical
  let d (z : ℕ) := (fiber X E z).card
  let e := ∑ z ∈ A, d z
  have he : X.card*t^999 ≤ e := calc
    _ = ∑ _x ∈ X, t^999 := by simp
    _ ≤ ∑ x ∈ X, (Rotation.neighbors A E x).card := Finset.sum_le_sum fun x hx =>
      (hd x (hX hx)).trans (degree_le_neighbors hs x)
    _ = e := (incidence_count A X E).symm
  have hw : ∑ z ∈ A, d z*(d z-1) ≤ X.card*(X.card-1)*t^994 := calc
    _ = ∑ b ∈ X.offDiag, (common A E b.1 b.2).card := wedge_count A X E
    _ ≤ ∑ _b ∈ X.offDiag, t^994 := Finset.sum_le_sum fun b hb => by
      obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hb
      exact (lt_of_not_ge (fun h => hi hx hy hxy ⟨hxy,h⟩)).le
    _ = _ := by simp [Nat.mul_sub_one]
  have hcs : e^2 ≤ A.card * ∑ z ∈ A, (d z)^2 := by
    simpa [e] using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => 1) d
  have hm : (∑ z ∈ A, (d z)^2) ≤ e + X.card*(X.card-1)*t^994 := by
    simp only [square_split, Finset.sum_add_distrib]
    exact Nat.add_le_add_left hw _
  by_contra! hlarge
  apply moment_contradiction (s := X.card) (by omega) he (hcs.trans (Nat.mul_le_mul_left _ hm))
  · calc
      2*A.card ≤ 4*t^1000 := by omega
      _ ≤ t*t^1000 := Nat.mul_le_mul_right _ ht
      _ = t^1001 := (pow_succ' t 1000).symm
      _ = t^2*t^999 := pow_add t 2 999
      _ ≤ X.card*t^999 := Nat.mul_le_mul_right _ hlarge.le
      _ ≤ e := he
  · calc
      2*A.card*t^994 ≤ (4*t^1000)*t^994 := Nat.mul_le_mul_right _ (by omega)
      _ = 4*t^1994 := by rw [Nat.mul_assoc, ← pow_add]
      _ < t^4*t^1994 := Nat.mul_lt_mul_of_pos_right
        ((show 4 < 4^4 by decide).trans_le (Nat.pow_le_pow_left ht 4)) (pow_pos (by omega) _)
      _ = (t^999)^2 := by rw [← pow_add, ← pow_mul]

end EG184.Local
