import Submission.HubRegularDensity
import Submission.DensifyCut

/-! # Almost-regular bipartite subgraph extraction

Apply the cut before maximizing density. In a maximizing set of order `N`
write `a = c N^y` for its average degree. Delete vertices of degree at least
`q a`; they have relative size at most `1/q`. For `q^y ≥ 64` the estimate in
`HubRegularDensity` shows that this loses at most a quarter of the edges.
A positive-surplus peel at `a/4` then gives a nonempty actual subgraph; we
need no lower bound on its order in terms of the original order.
-/

namespace Hub.Regular
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The minimum-degree peel, certified by maximizing the surplus. If a vertex
cost less than `r` to delete, erasing it would strictly increase that surplus. -/
lemma peel (R : Finset V) {r : ℝ} (hR : 2 * r * R.card < arcs G R R) :
    ∃ U ⊆ R, U.Nonempty ∧ ∀ v ∈ U, r ≤ (degIn G U v : ℝ) := by
  classical
  let surplus (T : Finset V) := arcs G T T - 2 * r * T.card
  obtain ⟨U,hUR,h⟩ := R.powerset.exists_max_image surplus R.powerset_nonempty
  have hpos : 0 < surplus U := (sub_pos.mpr hR).trans_le (h R (mem_powerset.mpr Subset.rfl))
  have hU : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [surplus,arcs] at hpos
    · exact hU
  refine ⟨U,mem_powerset.mp hUR,hU,?_⟩
  intro v hv
  have hm := h (U.erase v) (mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp hUR)))
  have hd := arcs_delete G U {v}
  rw [sdiff_singleton_eq_erase, arcs_eq_sum G {v} U, sum_singleton] at hd
  have hn : ((U.erase v).card : ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hv
  dsimp only [surplus] at hm
  rw [← hn] at hm
  linarith only [hm,hd]

/-- Regularize within a maximizing set. `d` is the ceiling of a real degree
threshold, so this also works when the average degree is small. -/
lemma regular_subset {S : Finset V} (hS : S.Nonempty) {c y : ℝ} (hc : 0 < c)
    (hy : 0 < y) (hy' : y ≤ 1) {q : ℕ} (hq : 64 ≤ (q : ℝ)^y)
    (hsat : arcs G S S = c * (S.card : ℝ)^(1+y))
    (hmax : ∀ T ⊆ S, arcs G T T ≤ c * (T.card : ℝ)^(1+y)) :
    ∃ U ⊆ S, U.Nonempty ∧ ∃ d : ℕ, 0 < d ∧
      (∀ v ∈ U, d ≤ degIn G U v ∧ degIn G U v ≤ (4*q)*d) ∧
      c * (U.card : ℝ)^y ≤ 4 * (d : ℝ) := by
  classical
  let a := c * (S.card : ℝ)^y
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos hN _)
  have mass : arcs G S S = a * S.card := by
    rw [hsat, Real.rpow_one_add' hN.le (by linarith)]
    dsimp only [a]; ring
  let H := S.filter fun v => (q : ℝ) * a ≤ degIn G S v
  have hHS : H ⊆ S := filter_subset ..
  have hcount : (q : ℝ) * H.card ≤ S.card := by
    apply (mul_le_mul_iff_left₀ ha).mp
    calc
      _ = H.card • ((q : ℝ) * a) := by rw [nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ H, (degIn G S v : ℝ) := H.card_nsmul_le_sum _ _ fun _ hv => (mem_filter.mp hv).2
      _ = arcs G H S := (arcs_eq_sum ..).symm
      _ ≤ arcs G S S := Nat.cast_le.mpr (card_le_card (G.interedges_mono hHS Subset.rfl))
      _ = _ := mass.trans (mul_comm ..)
  have hp := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg H.card)) hcount hy.le
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hp
  have hsmall : 64 * (H.card : ℝ)^y ≤ (S.card : ℝ)^y :=
    (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hp
  have hcost : arcs G H S ≤ a * S.card / 8 := calc
    _ ≤ 8 * c * S.card * (H.card : ℝ)^y := small_set_bound G hHS hc.le hy hy' hmax
    _ = (c * S.card / 8) * (64 * (H.card : ℝ)^y) := by ring
    _ ≤ (c * S.card / 8) * (S.card : ℝ)^y := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by dsimp only [a]; ring
  let R := S \ H
  have hRS : R ⊆ S := sdiff_subset
  have hR : (R.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hRS
  have hd := arcs_delete G S H
  have budget : 2 * (a/4) * R.card < arcs G R R := calc
    _ ≤ 2 * (a/4) * S.card := mul_le_mul_of_nonneg_left hR (by positivity)
    _ < 3 * (a * S.card) / 4 := by linarith only [mul_pos ha hN]
    _ ≤ _ := by dsimp only [R]; linarith only [hd,hcost,mass]
  obtain ⟨U,hUR,hU,hmin⟩ := peel G R budget
  have hUS := hUR.trans hRS
  let d := ⌈a/4⌉₊
  have hround : a/4 ≤ (d : ℝ) := Nat.le_ceil _
  refine ⟨U,hUS,hU,d,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · intro v hv
    refine ⟨Nat.ceil_le.mpr (hmin v hv),?_⟩
    have hlo : (degIn G S v : ℝ) < (q : ℝ) * a := lt_of_not_ge fun h =>
      (mem_sdiff.mp (hUR hv)).2 (mem_filter.mpr ⟨hUS hv,h⟩)
    have hcap : (degIn G U v : ℝ) ≤ (4 * (q : ℝ)) * d := calc
      _ ≤ (degIn G S v : ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hUS))
      _ ≤ (q : ℝ) * a := hlo.le
      _ = (4 * (q : ℝ)) * (a/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hround (by positivity)
    exact_mod_cast hcap
  · calc
      _ ≤ a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card hUS)) hy.le) hc.le
      _ ≤ _ := by linarith only [hround]

/-- A degree ratio depending only on the excess exponent, not on the host,
forbidden predicate, or coefficient in the extremal bound. -/
noncomputable def degreeRatio (y : ℝ) : ℕ := 4 * ⌈(64 : ℝ)^(y⁻¹)⌉₊

lemma degreeRatio_pos (y : ℝ) : 0 < degreeRatio y :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))

private lemma degree_induced (U : Finset V) (v : U) :
    (G.induce (U : Set V)).degree v = degIn G U v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  change (U.attach.filter (fun w : U => G.Adj v w)).card = (U.filter (G.Adj v)).card
  rw [filter_attach, card_map, card_attach]

/-- **Finite almost-regular extraction.** From any graph with `m > 0` edges on
`n` vertices obtain a real bipartite subgraph on a nonempty `U`, with degrees
in `[d, degreeRatio y * d]` and `m |U|^y ≤ 4 d n^(1+y)`. The embedding is an
injective homomorphism (`F ⊑ G`), not an induced-embedding assumption. -/
theorem exists_bipartite_copy [Fintype V] {y : ℝ} (hy : 0 < y) (hy' : y < 1)
    (hm : 0 < G.edgeFinset.card) :
    ∃ (U : Finset V) (F : SimpleGraph U), ∃ (_ : DecidableRel F.Adj) (d : ℕ),
      U.Nonempty ∧ F ⊑ G ∧ F.IsBipartite ∧ 0 < d ∧
      (∀ v, d ≤ F.degree v ∧ F.degree v ≤ degreeRatio y * d) ∧
      (G.edgeFinset.card : ℝ) * (U.card : ℝ)^y ≤ 4 * (d : ℝ) * (Fintype.card V : ℝ)^(1+y) := by
  classical
  obtain ⟨B,instB,hBG,⟨col⟩,hcut⟩ := Densify.exists_bicolored_subgraph G
  have hB : (G.edgeFinset.card : ℝ) ≤ arcs B univ univ := by rw [arcs_univ]; exact_mod_cast hcut
  obtain ⟨S,c,hS,hc,hsat,hmax⟩ := exists_max_density B hy ((Nat.cast_pos.mpr hm).trans_le hB)
  let q := ⌈(64 : ℝ)^(y⁻¹)⌉₊
  have hq : 64 ≤ (q : ℝ)^y := calc
    _ = ((64 : ℝ)^(y⁻¹))^y := (Real.rpow_inv_rpow (by norm_num) hy.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hy.le
  obtain ⟨U,_,hU,d,hd,hdeg,hlower⟩ := regular_subset B hS hc hy hy'.le hq hsat (fun T _ => hmax T)
  let F := B.induce (U : Set V)
  let f : Copy F B := Copy.induce B (U : Set V)
  refine ⟨U,F,inferInstance,d,hU,⟨(Copy.ofLE B G hBG).comp f⟩,
    Colorable.of_hom f.toHom (by simpa using col.colorable),hd,?_,?_⟩
  · intro v
    rw [show F.degree v = degIn B U v from degree_induced B U v]
    exact hdeg v v.property
  · have hfull : (G.edgeFinset.card : ℝ) ≤ c * (Fintype.card V : ℝ)^(1+y) :=
      hB.trans (by simpa only [card_univ] using hmax univ)
    calc
      _ ≤ (c * (Fintype.card V : ℝ)^(1+y)) * (U.card : ℝ)^y :=
        mul_le_mul_of_nonneg_right hfull (by positivity)
      _ = (c * (U.card : ℝ)^y) * (Fintype.card V : ℝ)^(1+y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlower (by positivity)

end Hub.Regular
