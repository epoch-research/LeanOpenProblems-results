import Submission.HubPattern
import Submission.HubRegularExtract
import Submission.HubRichPlacePack

/-! # Linear extremal upper bound for powers of the two-edge seed -/

namespace PowerAlgebra.Pattern
open Finset SimpleGraph

/-- In a minimum-degree core, pack the arms two vertices at a time. The root and
all previously packed vertices together occupy at most `1 + 2*t` slots. -/
private theorem hubSeed_contained_of_core {t : ℕ} (ht : 0 < t) {V : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} (hU : U.Nonempty)
    (hmin : ∀ v ∈ U, 4 * t ≤ Hub.Regular.degIn G U v) : hubSeed.powerGraph t ⊑ G := by
  classical
  obtain ⟨r, hr⟩ := hU
  have : Nonempty V := ⟨r⟩
  obtain ⟨p, hadj, hinj, havoid⟩ := Hub.RichPlace.pack (K := Fin t)
    (fun (p : Fin 2 → V) a => p a) (fun _ p => G.Adj r (p 0) ∧ G.Adj (p 0) (p 1)) {r} (by
      intro _ S hS
      simp only [card_singleton, Fintype.card_fin] at hS
      have fresh (u : V) (hu : u ∈ U) : ∃ v, v ∈ U.filter (G.Adj u) ∧ v ∉ S :=
        exists_mem_notMem_of_card_lt_card ((show S.card < 4 * t by omega).trans_le (hmin u hu))
      obtain ⟨x, hx, hxS⟩ := fresh r hr
      obtain ⟨hxU, hrx⟩ := mem_filter.mp hx
      obtain ⟨y, hy, hyS⟩ := fresh x hxU
      have hxy := (mem_filter.mp hy).2
      refine ⟨![x, y], ⟨hrx, hxy⟩, injective_pair_iff_ne.mpr hxy.ne, ?_⟩
      intro a
      fin_cases a <;> assumption)
  let f : PowerLabel 1 2 t → V := Sum.elim (fun _ => r) (fun q => p q.1 q.2)
  have hf : Function.Injective f := (Function.injective_of_subsingleton _).sumElim hinj (by
    intro _ q heq
    exact havoid q (mem_singleton.mpr heq.symm))
  have edge (i : Fin t) (e : Fin 2) :
      G.Adj (f (liftLabel i (hubSeed.left e))) (f (liftLabel i (hubSeed.right e))) := by
    fin_cases e
    · exact (hadj i).1
    · exact (hadj i).2.symm
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro x y h
  rcases hubSeed.powerGraph_adj.mp h with ⟨i, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact edge i e
  · exact (edge i e).symm

/-- A graph with more than `4*t*n` edges has a core containing all `t` arms,
so the ordinary extremal number of the seed power is linear in `n`. -/
theorem hubSeed_upper (t : ℕ) (ht : 0 < t) :
    (fun n : ℕ => (extremalNumber n (hubSeed.powerGraph t) : ℝ)) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (1 + (0 : ℝ)) := by
  classical
  refine Asymptotics.IsBigO.of_bound (4 * (t : ℝ)) (Filter.Eventually.of_forall ?_)
  intro n
  simp only [add_zero, Real.rpow_one, Real.norm_natCast]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
  intro G _ hfree
  by_contra! hm
  have hR : 2 * (4 * (t : ℝ)) * (univ : Finset (Fin n)).card < Hub.Regular.arcs G univ univ := by
    rw [Hub.Regular.arcs_univ, card_univ, Fintype.card_fin]
    linarith only [hm]
  obtain ⟨U, _, hU, hdeg⟩ := Hub.Regular.peel G univ hR
  exact hfree (hubSeed_contained_of_core ht G hU (fun v hv => by exact_mod_cast hdeg v hv))

end PowerAlgebra.Pattern
