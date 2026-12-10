import Submission.Proof.Grid15Combined
import Submission.Proof.Grid15Dyadic

/-! # One catalog for all the integer micro rows

Only the arity of the dyadic signature is needed by the word decoder. Its
weight reconstructs a full tuple from the trial prime and the sampled cell;
the numerical site's support and coefficient are determined by `M,w` alone.
The tags thus store five integers, one bit and an arity in `[0,H]`.
-/
namespace Grid20
open Finset Filter Grid15 Grid15.Box
noncomputable section

private abbrev Tag (U H : ℕ) := Fin (H+1) × Bool × (Fin 5 → Fin (2*(U^2+1)))
private abbrev Axes (U K H : ℕ) := Fin H → Fin K → Fin (U+1) × Fin (U+1)
private abbrev Code (U K H : ℕ) := Tag U H × Axes U K H
private abbrev tagCount (U H : ℕ) := ((H+1)*64) * (U^2+1)^5

private theorem card_code (U K H : ℕ) :
    Fintype.card (Code U K H) = Fintype.card (Grid15.Enc (U+1) K H (tagCount U H)) := by
  rw [card_enc]
  simp only [Code, Tag, Axes, tagCount, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, mul_pow, ← pow_two, ← pow_mul]
  ring

private def template (n : ℕ) : Tuple := ⟨n, fun _ => 0, 0⟩

private def wordFromCode
    (T : ℕ → ℕ → Finset (Tuple × ℕ)) (c : ℕ → ℕ → Tuple × ℕ → ℝ)
    {U K H : ℕ} (e : Code U K H) : (s : ℕ) → ZMod s :=
  let n := e.1.1
  let f := e.1.2.2
  let M := (f 0).val; let w := (f 1).val; let j := (f 2).val
  let u := (f 3).val; let rank := (f 4).val
  let D := fun i : Fin n => Grid15.readAxis (N := U+1) (K := K) (T := 1)
    (0,e.2) (i.castLE (Nat.le_of_lt_succ n.isLt))
  gridWord j M u rank (weight (T M w) (c M w) (template n) j e.1.2.1) D

/-- Integration API: fix a pair of numerical tables depending on the integer
micro-row length/window, and fix `L`. The one catalog works for every integer
shift `x`, even though the metadata and sample that succeed may depend on it.
Only integer boundedness, not primality, is necessary on positive axis values. -/
theorem eventually_catalog (B : ℝ) (H : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (T : ℕ → ℕ → Finset (Tuple × ℕ))
      (c : ℕ → ℕ → Tuple × ℕ → ℝ),
    ∃ cat : Finset ((s : ℕ) → ZMod s), (cat.card : ℝ) ≤ Real.exp (L^(0.6:ℝ)) ∧
      ∀ (M w j rank : ℕ) (g : Tuple) (b : Bool) (G : Fin g.n → Finset ℕ) (x : ℤ),
        (M:ℝ) ≤ 2*L^(1.1*B) → w ≤ M → 0 < j → j ≤ M^2 → rank ≤ 2*M → g.n ≤ H →
        (∀ i, (G i).card = ⌊Real.sqrt L⌋₊) → (∀ i p, p ∈ G i → 0 < p ∧ p ≤ M) →
        gridWord j M (x : ZMod j).val rank (weight (T M w) (c M w) g j b) (honestGraph G x) ∈ cat := by
  classical
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_card_enc_grid B H ((H+1)*64) 2 5 (s:=1/2) (t:=0.6) (by norm_num) (by norm_num)]
    with L hL hcard T c
  let U := ⌊2*L^(1.1*B)⌋₊
  let K := ⌊Real.sqrt L⌋₊
  let ct := univ.image (wordFromCode T c : Code U K H → ((s:ℕ) → ZMod s))
  refine ⟨ct, ?_, ?_⟩
  · have h := hcard U K (tagCount U H) (Nat.floor_le (by positivity)) (le_refl _) (by
      rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg _))
    apply le_trans _ h
    exact_mod_cast (card_image_le.trans_eq (card_univ.trans (card_code U K H)))
  · intro M w j rank g b G x hM hw hj hjM hRank hg hc hG
    have : NeZero j := ⟨hj.ne'⟩
    have hMU : M ≤ U := Nat.le_floor hM
    have hMsq : M ≤ M^2 := by cases M <;> simp; nlinarith
    have hu : (x : ZMod j).val < j := ZMod.val_lt _
    have hMsqU : M^2 ≤ U^2 := Nat.pow_le_pow_left hMU _
    let f : Fin 5 → Fin (2*(U^2+1)) := ![⟨M,by omega⟩,⟨w,by omega⟩,⟨j,by omega⟩,
      ⟨(x:ZMod j).val,by omega⟩,⟨rank,by omega⟩]
    let a := fun i (p : G i) ↦ (x : ZMod p.val).val
    have hp : ∀ i (p : G i), (p : ℕ) ≤ U := fun i p => (hG i p p.prop).2.trans hMU
    have ha : ∀ i (p : G i), a i p ≤ U := by
      intro i p
      have : NeZero p.val := ⟨(hG i p p.prop).1.ne'⟩
      exact (ZMod.val_lt _).le.trans (hp i p)
    let en := encodeSamples hg (0 : Fin 1) G hc a hp ha
    let e : Code U K H := ((⟨g.n, Nat.lt_succ_of_le hg⟩,b,f),en.2)
    apply mem_image.mpr ⟨e, mem_univ _, ?_⟩
    have hgraphs : (fun i : Fin g.n => readAxis en (i.castLE hg)) = honestGraph G x := by
      funext i
      exact readAxis_encodeSamples hg (0 : Fin 1) G hc a hp ha i
    change gridWord j M (x : ZMod j).val rank (weight (T M w) (c M w) g j b)
      (fun i : Fin g.n => readAxis en (i.castLE hg)) = _
    rw [hgraphs]

end
end Grid20
