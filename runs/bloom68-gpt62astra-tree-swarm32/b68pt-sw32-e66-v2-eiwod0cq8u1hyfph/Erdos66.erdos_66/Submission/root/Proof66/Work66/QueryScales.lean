import Submission.Proof66.Work66.GuardRates
import Submission.Proof66.Work66.WeightTransfer
import Submission.Proof66.Work66.BadTagMass
import Submission.Proof66.Work66.StageSmooth

/-! Stagewise translation of the guard error and exceptional-tag factor. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset
open scoped Topology Classical
namespace E66.Layout
variable (L : Layout)

/-- The earliest archive common to the two words. -/
def pairBase (i j : ℕ) := min (L.bot i) (L.bot j)
/-- Sum of reciprocal guard alphabets across their union. -/
def pairGuard (i j : ℕ) : ℝ := ∑ s ∈ Ico (L.pairBase i j) (max i j), 1/((L.slot s).S:ℝ)
/-- Number of active slots of the larger stage. -/
def width (j : ℕ) := j - L.bot j

lemma query_guard (i j n J : ℕ) (E : Finset (Fin J)) :
    (L.query i j n J E).guardLoss L = L.pairGuard i j := by
  change (∑ k : Fin (max i j - L.pairBase i j), 1 / ((L.slot (L.pairBase i j + k.val)).S:ℝ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => 1/((L.slot (L.pairBase i j+k)).S:ℝ)), pairGuard, sum_Ico_eq_sum_range]

lemma query_shared_card_le (i j n J : ℕ) (E : Finset (Fin J)) :
    (L.query i j n J E).shared.card ≤ L.width j := by
  let q := L.query i j n J E
  let f : Fin q.depth ↪ ℕ := ⟨(fun k => q.base + k.val), fun k k' h => Fin.ext (by simpa using h : k.val=k'.val)⟩
  have h : q.shared.map f ⊆ L.active j := by
    intro a ha; obtain ⟨k,hk,rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp hk).2.2
  simpa only [card_map,active,Nat.card_Ico,width] using card_le_card h

lemma common_sum_le {i j : ℕ} {B : ℕ→ℕ} {R : ℕ}
    (hB : ∀ s ∈ L.active i ∩ L.active j, B s ≤ R) :
    (∑ s ∈ L.active i ∩ L.active j, B s) ≤ L.width j * R := by
  have h := sum_le_sum hB
  simpa only [sum_const,smul_eq_mul] using h.trans (by
    have hc := card_le_card (inter_subset_right (s₁:=L.active i) (s₂:=L.active j))
    simp only [active,Nat.card_Ico] at hc
    rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc)

/-- Uniform quadratic root count and an exceptional-tag count with a three-fold
    slack for passing from ordinary to modular complementary sums. -/
lemma query_bad_bound {i j n : ℕ} {R : ℕ}
    (ha : 2*(L.J j:ℝ)/L.M (L.pairBase i j) ≤ 1)
    (hg : L.pairGuard i j ≤ 1/2)
    (hroot : ∀ s ∈ L.active i ∩ L.active j, ∀ u < L.J i, ∀ v < L.J j,
      ∀ x < (L.slot s).p, ∀ y < (L.slot s).p, ((L.slot s).roots u v x y).card ≤ 2)
    (hbad : ∀ s ∈ L.active i ∩ L.active j, ∀ cx cy,
        (BadMass.badAt L i j n (L.J j) s cx cy).card ≤ 3*R) :
    (L.query i j n (L.J j) (BadMass.badTags L i j n (L.J j))).value L ≤
        96 * L.width j * (R:ℝ) * 2^(L.width j) / L.J j := by
  let E := BadMass.badTags L i j n (L.J j)
  let q := L.query i j n (L.J j) E
  have h2 : ∀ z : q.keep, ∀ k ∈ q.shared, ∀ ex ey, q.countCell L k z ex ey ≤ 2 := by
    intro z k hk ex ey
    have hh := (mem_filter.mp hk).2
    exact hroot (q.base+k) (mem_inter.mpr hh) _ (Nat.mod_lt _ (L.hJ i)) _ (Nat.mod_lt _ (L.hJ j)) _
      (Nat.mod_lt _ (Nat.zero_lt_one.trans (q.slotAt L k).hp)) _ (Nat.mod_lt _ (Nat.zero_lt_one.trans (q.slotAt L k).hp))
  have he := q.value_bad L (L.hJ j) ha ((L.query_guard i j n _ E).trans_le hg) h2
  have hE : E.card ≤ 12 * L.width j * R := by
    apply (BadMass.card_badTags_le L i j n _ (fun _ => 3*R) hbad).trans
    apply (Nat.mul_le_mul_left 4 (L.common_sum_le (B:=fun _=>3*R) (fun _ _=>le_refl _))).trans
    ring_nf; rfl
  have hE' : (E.card:ℝ) ≤ 12*L.width j*R := by exact_mod_cast hE
  have hpow : (2:ℝ)^q.shared.card ≤ 2^(L.width j) := pow_le_pow_right₀ (by norm_num) (L.query_shared_card_le i j n _ E)
  apply he.trans
  calc
    _ = 8*((E.card:ℝ)*2^q.shared.card/L.J j) := rfl
    _ ≤ 8*((12*L.width j*R)*2^(L.width j)/L.J j) := by gcongr
    _ = _ := by ring

end E66.Layout
