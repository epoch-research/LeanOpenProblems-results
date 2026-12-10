import Submission.GCWindows
import Submission.GCFamily

/-! A shortest failing window is a cut. Sum the resulting extension bounds over
all offsets and lengths; all estimates are in `ℕ` without rounded quotients. -/
namespace E571.GC
open SimpleGraph Finset Function
variable {V : Type} [Fintype V]

private theorem exists_cut {G : SimpleGraph V} {g : ∀ i, Finset (Seq V i)} {m : ℕ}
    {p : Seq V (m+3)} (hp : Path G p) (hnt : p ∉ tame G g m) :
    ∃ j, 0 < j ∧ j ≤ m+1 ∧ ∃ i, ∃ h : i+j ≤ m+3, win p i j h ∈ cuts G g j := by
  classical
  let fails (j : ℕ) := 0 < j ∧ j ≤ m+1 ∧ ∃ i, ∃ h : i+j ≤ m+3, win p i j h ∉ g j
  have hex : ∃ j, fails j := by
    by_contra hn
    apply hnt
    unfold tame
    refine mem_filter.mpr ⟨mem_univ _, hp, ?_⟩
    intro i l h hl hlm
    exact by_contra fun hng ↦ hn ⟨l, hl, hlm, i, h, hng⟩
  let j := Nat.find hex
  obtain ⟨hpos, hlen, i, h, hng⟩ : fails j := Nat.find_spec hex
  refine ⟨j, hpos, hlen, i, h, mem_cuts.mpr ⟨HE.mem_adm.mpr ⟨path_win hp .., ?_⟩, hng⟩⟩
  intro a l ha hl hlj
  by_contra hbad
  exact Nat.find_min hex hlj ⟨hl, hlj.le.trans hlen, i+a, by omega, by rwa [win_win] at hbad⟩

/-- If level-`j` cuts have mass at most `n*d^j / B`, the entire non-tame
family has mass at most `(L+1)^2 * K^L * n*d^L / B`, where `L=m+3`. -/
theorem bad_bound (G : SimpleGraph V) [DecidableRel G.Adj] (g : ∀ i, Finset (Seq V i))
    {m K B d : ℕ} (hK : 0 < K) (hdeg : ∀ v, G.degree v ≤ K*d)
    (hc : ∀ i, 0 < i → i ≤ m+1 → B*(cuts G g i).card ≤ Fintype.card V * d^i) :
    (open Classical in B*(paths G (m+3) \ tame G g m).card) ≤
      ((m+3+1)*(m+3+1)*K^(m+3)) * (Fintype.card V * d^(m+3)) := by
  classical
  let L := m+3
  let I := (univ : Finset (Fin (L+1) × Fin (L+1)))
  let A (u : Fin (L+1) × Fin (L+1)) : Finset (Seq V L) :=
    if ok : u.1.val+u.2.val ≤ L ∧ 0 < u.2.val ∧ u.2.val ≤ m+1
    then hits G u.1.val u.2.val ok.1 (cuts G g u.2.val) else ∅
  have cover : paths G L \ tame G g m ⊆ I.biUnion A := by
    intro p hp
    obtain ⟨hp, hnt⟩ := mem_sdiff.mp hp
    obtain ⟨j, hj, hjm, i, hij, hw⟩ := exists_cut (mem_paths.mp hp) hnt
    let u : Fin (L+1) × Fin (L+1) := (⟨i, by dsimp [L]; omega⟩, ⟨j, by dsimp [L]; omega⟩)
    have ok : u.1.val+u.2.val ≤ L ∧ 0 < u.2.val ∧ u.2.val ≤ m+1 := ⟨hij, hj, hjm⟩
    apply mem_biUnion.mpr ⟨u, mem_univ _, ?_⟩
    dsimp only [A]
    rw [dif_pos ok]
    exact (mem_hits G).mpr ⟨mem_paths.mp hp, hw⟩
  have point (u : Fin (L+1) × Fin (L+1)) : B*(A u).card ≤ K^L * (Fintype.card V * d^L) := by
    dsimp only [A]
    split
    next ok =>
      let j := u.2.val
      have hj : j ≤ L := by dsimp [j]; omega
      let W := cuts G g j
      have bh := hits_bound G hdeg W L u.1.val ok.1
      calc _ ≤ B*(W.card*(K*d)^(L-j)) := Nat.mul_le_mul_left _ bh
           _ = (B*W.card)*(K*d)^(L-j) := (mul_assoc ..).symm
           _ ≤ (Fintype.card V*d^j)*(K*d)^(L-j) := Nat.mul_le_mul_right _ (hc j ok.2.1 ok.2.2)
           _ = K^(L-j)*(Fintype.card V*(d^j*d^(L-j))) := by rw [mul_pow]; ring
           _ = K^(L-j)*(Fintype.card V*d^L) := by rw [← pow_add, Nat.add_sub_of_le hj]
           _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (Nat.sub_le ..))
    next _ => simp
  calc B*(paths G L \ tame G g m).card ≤ B*(I.biUnion A).card := Nat.mul_le_mul_left _ (card_le_card cover)
       _ ≤ B*∑ u ∈ I, (A u).card := Nat.mul_le_mul_left _ card_biUnion_le
       _ = ∑ u ∈ I, B*(A u).card := mul_sum ..
       _ ≤ ∑ _ ∈ I, K^L * (Fintype.card V * d^L) := sum_le_sum fun u _ ↦ point u
       _ = _ := by simp [I, L, mul_assoc]

end E571.GC
