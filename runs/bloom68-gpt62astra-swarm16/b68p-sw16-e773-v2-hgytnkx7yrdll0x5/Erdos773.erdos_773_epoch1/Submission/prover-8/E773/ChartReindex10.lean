import Submission.E773.Base
import Submission.E773.ChartData10

/-! Reindex the four parameter sums of `tradeForm` by clipped chart records. -/

noncomputable section
namespace E773.Clip10
open Erdos773.SignedChart Finset

-- The sigma pair keeps the second slope in the palette with the first erased.
private def pack : ((Σ _ : ℕ, ℕ) × ℤ × ℤ) ↪ Record where
  toFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
  inj' := by
    rintro ⟨⟨m,n⟩,u,v⟩ ⟨⟨m',n'⟩,u',v'⟩ h
    cases h
    rfl

private def domain (Y : ℕ) : Finset Record :=
  (((palette Y).sigma (fun m => (palette Y).erase m)) ×ˢ (paramBox Y ×ˢ paramBox Y)).map pack

private def Keep (Y : ℕ) (p : Record) : Prop :=
  Clean (out p 0) (out p 1) (out p 2) (out p 3) ∧ ∀ i, out p i ∈ rootBox Y

/-- Ordered chart records from the palette and parameter boxes with four clean,
nonzero roots in the signed root box. -/
noncomputable def records (Y : ℕ) : Finset Record := by
  classical
  exact (domain Y).filter (Keep Y)

theorem records_spec (Y : ℕ) (p : Record) (hp : p ∈ records Y) :
    Primitive p ∧ Star (rootN Y) p := by
  classical
  obtain ⟨hd, hc, hb⟩ := mem_filter.mp hp
  refine ⟨?_, fun i => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_map.mp hd
    obtain ⟨hm, hn⟩ := mem_sigma.mp (mem_product.mp hq).1
    obtain ⟨hne, hn'⟩ := mem_erase.mp hn
    have hmp : q.1.1.Prime := (mem_filter.mp hm).2.1
    have hnp : q.1.2.Prime := (mem_filter.mp hn').2.1
    exact ⟨hmp.pos, hnp.pos, (Nat.coprime_primes hmp hnp).mpr hne.symm⟩
  · obtain ⟨h0, hz⟩ := mem_erase.mp (hb i)
    refine mem_Icc.mpr ⟨Int.natAbs_pos.mpr h0, ?_⟩
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact abs_le.mpr (mem_Icc.mp hz)
  · rcases hc with ⟨_, _, _, _, h01, h02, h03, h12, h13, h23⟩
    intro i j hij
    have hji := hij.symm
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

-- A clean term with any slot outside the box already has a zero factor.
open scoped Classical in
private theorem masked (Y : ℕ) (w : Fin 4 → Wave) (hs : ∀ i, Supported Y (w i)) (p : Record) :
    starTerm (out p 0) (out p 1) (out p 2) (out p 3) (w 0) (w 1) (w 2) (w 3) =
      if Keep Y p then ∏ i : Fin 4, w i (out p i) else 0 := by
  rw [starTerm, ← Fin.prod_univ_four (fun i : Fin 4 => w i (out p i))]
  by_cases hc : Clean (out p 0) (out p 1) (out p 2) (out p 3)
  · rw [if_pos hc]
    by_cases hb : ∀ i, out p i ∈ rootBox Y
    · rw [if_pos (show Keep Y p from ⟨hc, hb⟩)]
    · rw [if_neg (show ¬ Keep Y p from fun h => hb h.2)]
      obtain ⟨i, hi⟩ := not_forall.mp hb
      exact prod_eq_zero (mem_univ i) (hs i _ hi)
  · rw [if_neg hc, if_neg (show ¬ Keep Y p from fun h => hc h.1)]

theorem records_sum (Y : ℕ) (w : Fin 4 → Wave) (hs : ∀ i, Supported Y (w i)) :
    tradeForm Y (w 0) (w 1) (w 2) (w 3) =
      (∑ p ∈ records Y, ∏ i : Fin 4, w i (out p i)) /
        (((palette Y).card : ℂ)^2 * (longU Y : ℂ)^2) := by
  classical
  rw [records, sum_filter]
  simp_rw [← masked Y w hs]
  simp only [domain, sum_map, sum_product, sum_sigma, tradeForm, axis, ← sum_div, div_div]
  rw [mul_comm ((longU Y : ℂ)^2)]
  rfl

end E773.Clip10
