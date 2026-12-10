import Submission.Proof.RightFace13
import Submission.Proof.Market20
import Submission.Proof.TinyKeys5
import Submission.Proof.SparseKeys18

/-! Empirical inverse on a genuine dense rectangle of original bad rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Right18
open Filter Finset Brun18.DelMeso Brun18.DelMeso.Keys
open Box21 ShelfFiscal17 Scheme20 RectRun17
noncomputable section

lemma small_nat (w : ℕ) : Row15.small (w:ℝ) = w.primesLE := by
  ext p
  rw [Row15.small, Mertens10.mem_primeBand le_rfl (Nat.cast_nonneg w), Nat.mem_primesLE]
  exact ⟨fun h ↦ ⟨by exact_mod_cast h.2.2,h.1⟩,
    fun h ↦ ⟨h.2, by exact_mod_cast h.2.pos, by exact_mod_cast h.1⟩⟩

lemma span_eq (w : ℕ) (S : Finset ℕ) : SparseKeys18.period (w:ℝ) S = Scheme20.span w S := by
  simp only [SparseKeys18.period, Scheme20.span, Nat.floor_natCast]

/-- The same mask and test are used in all three places: paying for the
probabilistic detector, checking its rarity at a hypothetical digit, and
checking the actual physical signed interval. -/
theorem sealed : Face13.Right := by
  intro K N δ c α _ hN hδ hc _ _ _
  have hN0 : 0 < N := by omega
  let g := 500*N
  have hg : 0 < g := Nat.mul_pos (by norm_num) hN0
  let J := 2*(K+6+2)+8
  let words := CostPoly15.words K K
  obtain ⟨ν,hν,available⟩ := SparseKeys18.rare K
  obtain ⟨ε,hε,η,_,hη,read⟩ := SparseKeys18.funded K δ c hδ hc
  filter_upwards [market hg K (K+1) hc words, (grid_tends hg).eventually (available J).natCast_atTop,
    (grid_tends hg).eventually (read ν hν).natCast_atTop,
    (grid_tends hg).eventually (TinyKeys5.rare hc hε (K+1) J),
    (mesh_tends hg).eventually_ge_atTop 2,(grid_tends hg).eventually_ge_atTop 1]
    with H trade sparseR orig tinyR hb hw a B t den origRows
  let w := gridW g H
  let b := meshBase g H
  let x := run a H g (K+6) (w^2) B t
  let P := Row15.medium (w:ℝ)
  let cost := SlotCost15.rate (w:ℝ) ∘ PrimeBank15.primeCost (w:ℝ)
  let tiny := TinyKeys5.test a w ε
  let sparse := SparseKeys18.test a w K ν η
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have sample (y : Pair) (hy : y ∈ x.B) :
      (w:ℝ)^c ≤ (length x.b H (CloudBook.stride x.g y) : ℝ) ∧
      length x.b H (CloudBook.stride x.g y) ≤ w^(K+1) ∧ Funded P cost words tiny sparse x w (K+2) y := by
    let v := Box21.lift t.1 y
    let l := v.1.lcm v.2
    have den' : Dense B H.sqrt (depth w (K+1)) (avoids (w^2).primesLE) α t := den
    have edge : l = CloudBook.stride x.g y := den'.true_lcm _ hy
    have seen := origRows v (den'.true_pair _ hy)
    obtain ⟨⟨h1,h1'⟩,⟨h2,h2'⟩,ht,_,hlen,hrough,hbad⟩ := seen
    have hpos : 0 < l := Nat.lcm_pos h1 h2
    obtain ⟨cap,pay⟩ := orig b N H v.1 v.2 a hb hN0 rfl h1 h2 h1' h2' ht hlen hrough hbad
    have hsize : Row15.size a H l = length x.b H (CloudBook.stride x.g y) := by
      exact (Physical18.size_eq_length a H hpos).trans (congrArg (length (-a) H) edge)
    refine ⟨hsize ▸ hlen,?_,?_⟩
    · rw [←hsize]; exact_mod_cast cap
    rcases pay with hF | ⟨r,hr,hM⟩
    · apply Or.inl
      change TinyKeys5.test a w ε (length (-a) H (CloudBook.stride x.g y)) (trueRow (-a) (primorial w) (CloudBook.stride x.g y))
      rw [←edge]
      apply (TinyKeys5.true_iff a w ε H hpos ?_).2
      · simpa only [small_nat] using hF
      · intro p hp; apply hrough p
        rw [← Nat.cast_pow,small_nat]; exact Nat.primesLE_mono (Nat.le_self_pow (by decide : 2 ≠ 0) w) hp
    · apply Or.inr
      refine ⟨r,hr,?_⟩
      change (w:ℝ)^(-((K+2:ℕ):ℝ)) ≤ CostMask.pr P cost (fun S ↦ S ⊆ P ∧
        (Scheme20.span w S:ℝ) ≤ Real.exp (4*(w:ℝ)) ∧ sparse S r (length (-a) H (CloudBook.stride x.g y))
          (trueRow (-a) (Scheme20.span w S) (CloudBook.stride x.g y)))
      rw [←edge]; simpa only [span_eq] using hM
  apply trade a B t (depth w (K+1)) α den (fun y hy ↦ ⟨(sample y hy).1,(sample y hy).2.1⟩) P cost tiny sparse
  · intro p hp; exact (mem_filter.mp hp).2.pos
  · intro p hp; exact (SlotCost15.atom (w:ℝ) hw' hp).1.le
  · intro p hp; exact (SlotCost15.atom (w:ℝ) hw' hp).2.1
  · intro y hy; exact (sample y hy).2.2
  · intro m q ok hq
    have hu (p : ℕ) (hp : p ∈ w.primesLE) :=
      ok.units p (Nat.primesLE_mono (Nat.le_self_pow (by decide : 2 ≠ 0) w) hp)
    exact tinyR a H m q ok.parent_pos (fun p hp ↦ ⟨(hu p hp).1,(hu p hp).2.1⟩) hq ok.window
  · intro S _ r _ m q ok hq
    have rough (p : ℕ) (hp : p ∈ Row15.small ((w:ℝ)^2)) : ¬p∣m ∧ ¬p∣q := by
      rw [←Nat.cast_pow,small_nat] at hp
      have prime := (Nat.mem_primesLE.mp hp).2
      exact ⟨prime.coprime_iff_not_dvd.mp (ok.units p hp).1.symm,
        prime.coprime_iff_not_dvd.mp (ok.units p hp).2.1.symm⟩
    have hh := sparseR η hη a (-a) H m q S r ok.prime.pos ((span_eq w S) ▸ hq) rough
    rw [span_eq] at hh
    exact_mod_cast hh

end
end Erdos970.Right18
#print axioms Erdos970.Right18.sealed
