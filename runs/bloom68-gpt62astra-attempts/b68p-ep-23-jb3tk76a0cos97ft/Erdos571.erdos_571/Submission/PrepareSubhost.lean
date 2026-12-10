import Submission.RegCounting

/-! # Pruning inside a vertex mask

The input counts ordered edges, while the output is a simple graph. Its
**whole** vertex set embeds into the mask, and every edge still has one of
its two orders in the input list. -/

namespace E571.Prepare
open Finset SimpleGraph

/-- Prune a dense list of actual edges on `S`. Both order and minimum degree
are comparable to the original scales, with losses depending only on `c, K`. -/
theorem masked_subhost {n d K c : ℕ} (H : Host n) (reg : H.Regular d K)
    (S : Finset (Fin n)) (D : Finset (Fin n × Fin n))
    (edges : ∀ e ∈ D, H.G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S)
    (dense : n * d ≤ c * D.card) (pos : 0 < n * d) :
    ∃ m a : ℕ, ∃ J : Host m, ∃ f : J.G.Copy H.G,
      0 < m ∧ m ≤ n ∧ n ≤ (2*c*K)*m ∧ d ≤ (4*c)*a ∧ J.Regular a (K*(4*c)) ∧
      (∀ x, H.side (f x) = J.side x) ∧ (∀ x, f x ∈ S) ∧
      ∀ {x y}, J.G.Adj x y → (f x, f y) ∈ D ∨ (f y, f x) ∈ D := by
  classical
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => (x,y) ∈ D ∨ (y,x) ∈ D
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => (edges (x,x) (h.elim id id)).1.ne rfl⟩ }
  have sub : G ≤ H.G := fun _ _ h => h.elim (fun he => (edges _ he).1)
    (fun he => (edges _ he).1.symm)
  have hmass : (#D : ℝ) ≤ Reg.mass G S S := by
    calc
      _ ≤ (#((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)) : ℝ) := by
        apply Nat.cast_le.mpr (card_le_card ?_)
        intro e he; exact mem_filter.mpr ⟨mem_product.mpr (edges e he).2, Or.inl he⟩
      _ = _ := by
        simp only [natCast_card_filter, sum_product, Reg.mass, Reg.row, Reg.entry]
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        by_cases h : G.Adj x y <;> simp [h]
  have hS : #S ≤ n := by simpa using card_le_univ S
  -- Charge each retained vertex `d` against `2*c` times ordered edge mass.
  -- Removing a single vertex costs exactly twice its row.
  let score (u : Finset (Fin n)) : ℝ := 2 * (c : ℝ) * Reg.mass G u u - (#u : ℝ) * d
  obtain ⟨u, hu, hmax⟩ := exists_max_image S.powerset score S.powerset_nonempty
  have hus := mem_powerset.mp hu
  have hbase : (n : ℝ) * d ≤ score u := by
    apply le_trans _ (hmax S (mem_powerset.mpr Subset.rfl))
    have h : (n : ℝ) * d ≤ c * Reg.mass G S S :=
      (show (n : ℝ) * d ≤ c * (#D : ℝ) by exact_mod_cast dense).trans
        (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg c))
    have hcost : (#S : ℝ) * d ≤ (n : ℝ) * d := by exact_mod_cast Nat.mul_le_mul_right d hS
    dsimp only [score]; linarith only [h, hcost]
  have hne : u.Nonempty := by
    have hpos := (show 0 < (n : ℝ) * d by exact_mod_cast pos).trans_le hbase
    apply nonempty_iff_ne_empty.mpr
    rintro rfl; simp [score, Reg.mass] at hpos
  have hrow (x : Fin n) (hx : x ∈ u) : (d : ℝ) ≤ (4*c : ℕ) * Reg.row G u x := by
    have hdel := hmax (u.erase x) (mem_powerset.mpr ((erase_subset ..).trans hus))
    have hc : (#(u.erase x) : ℝ) + 1 = #u := by exact_mod_cast card_erase_add_one hx
    dsimp only [score] at hdel
    rw [← hc] at hdel
    push_cast
    linarith only [hdel, congrArg (fun z : ℝ => (2*(c : ℝ))*z) (Reg.mass_erase G hx)]
  let _ : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  -- `u` still carries enough mass for a linear number of vertices: even
  -- before pruning, each vertex has at most `K*d` neighbours.
  have hupper (x : Fin n) : Reg.row G u x ≤ (K : ℝ)*d := by
    apply (Reg.row_mono G (subset_univ u) x).trans
    rw [Reg.row_univ]
    exact_mod_cast ((G.degree_le_of_le (v := x) sub).trans (reg x).2)
  have hmass' : Reg.mass G u u ≤ (#u : ℝ) * (K*d) := by
    simpa only [Reg.mass, sum_const, nsmul_eq_mul] using sum_le_sum (s := u) (fun x _ => hupper x)
  have horder : n ≤ (2*c*K)*#u := by
    apply Nat.le_of_mul_le_mul_right (c := d) ?_ (Nat.pos_of_mul_pos_left pos)
    have h := mul_le_mul_of_nonneg_left hmass' (by positivity : 0 ≤ 2*(c : ℝ))
    dsimp only [score] at hbase
    exact_mod_cast (show (n : ℝ)*d ≤ (2*(c : ℝ)*K)*#u*d by
      linarith only [hbase, h, show 0 ≤ (#u : ℝ)*d by positivity])
  let U : SimpleGraph u := G.induce (u : Set (Fin n))
  let e : Fin #u ≃ u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
  let J : Host #u := ⟨U.comap e, fun x => H.side (e x), fun h => H.apart (sub h)⟩
  let f : J.G.Copy H.G := {
    toHom := ⟨fun x => (e x).val, fun h => sub h⟩
    injective' := Subtype.val_injective.comp e.injective }
  have hm := card_pos.mpr hne
  let : Nonempty (Fin #u) := ⟨⟨0,hm⟩⟩
  let _ : DecidableRel J.G.Adj := fun _ _ => Classical.propDecidable _
  let iso := SimpleGraph.Iso.comap e U
  obtain ⟨x,hx⟩ := J.G.exists_minimal_degree_vertex
  have hdeg : Reg.row G u (e x) = (J.G.degree x : ℝ) :=
    (Reg.row_induce G u (e x)).trans (congrArg Nat.cast (iso.degree_eq x))
  have hscale := hrow (e x) (e x).property
  rw [hdeg] at hscale
  have hmin : d ≤ (4*c)*J.G.minDegree := by rw [hx]; exact_mod_cast hscale
  refine ⟨#u, J.G.minDegree, J, f, hm, (card_le_card hus).trans hS, horder, hmin, ?_,
    fun _ => rfl, fun x => hus (e x).property, fun h => h⟩
  intro y
  refine ⟨J.G.minDegree_le_degree y, (f.degree_le y).trans ((reg _).2.trans ?_)⟩
  simpa only [mul_assoc] using Nat.mul_le_mul_left K hmin

end E571.Prepare
