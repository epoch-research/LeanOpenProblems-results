import Submission.CapFertile

/-! Optional elimination of the hot-list input. A dense family of subsets of a single
neighborhood gives a biclique by repeated averaging without replacement. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section

/-- Dense rows into `U` yield the full fixed rectangle, without any regularity on
their mutual intersections. This version does not assume that rows lie in `U`. -/
theorem rectangle_of_dense_rows {V I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (T U : Finset V) (hU : U.Nonempty) (R : V → V → Prop) (d : ℝ) (hd : 0≤d)
    (hr : ∀ x ∈ T, d * size U + Fintype.card J ≤ size (U.filter (R x)))
    (hT : (Fintype.card I : ℝ) ≤ size T * d ^ Fintype.card J) :
    ∃ (r : I ↪ V) (c : J ↪ V), ∀ i j, R (r i) (c j) := by
  classical
  have : Nonempty U := nonempty_coe_sort.mpr hU
  let row (x : V) := univ.filter (fun y : U => R x y.val)
  have he (x : V) : size (row x) = size (U.filter (R x)) := by
    simp only [row,← sum_oneIf]; exact sum_coe_sort U (fun y => oneIf (R x y))
  obtain ⟨y,A,_,hA,hy,hab⟩ := select_columns (J:=J) T row (fun _ z => {z}) d 1 hd zero_le_one
    (fun x hx => by rw [he,mul_one,Fintype.card_coe]; exact hr x hx) (by intro _ _ _ _; simp [size])
  have hcard : Fintype.card I ≤ A.card := by have h := hT.trans hA; unfold size at h; exact_mod_cast h
  obtain ⟨r,hr'⟩ := Function.Embedding.exists_of_card_le_finset hcard
  have hrow (i : I) : r i ∈ A := hr' ⟨i,rfl⟩
  have inj : Function.Injective y := by
    intro j k hj; by_contra hn
    rcases hab _ (hrow (Classical.choice ‹Nonempty I›)) j k hn with h|h <;> simp_all
  exact ⟨r,(⟨y,inj⟩ : J ↪ U).trans (Function.Embedding.subtype _),fun i j => (mem_filter.mp (hy _ (hrow i) j)).2⟩

theorem copy_of_rectangle {n : ℕ} {G : Graph n} (r : Row ↪ Fin n) (c : Col ↪ Fin n)
    (ha : ∀ i j, G.Adj (r i) (c j)) : Nonempty (H.Copy G) := by
  let f := joinLabels r c (fun i j => (ha i j).ne)
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  rintro (i|j) (k|l) h
  · exact h.elim
  · exact ha ..
  · exact (ha ..).symm
  · exact h.elim

/-- Uniform hot-list bound from an arbitrary excluded fixed biclique and maximum
degree O(sqrt n). Quantifiers include *all* n, even below the averaging threshold. -/
theorem hot_bound_of_no_rectangle (I J : Type*) [Fintype I] [Nonempty I] [Fintype J]
    (b τ : ℝ) (hb : 0<b) (hτ : 0<τ) :
    ∃ C : ℕ, ∀ (n : ℕ) (G : Graph n), (∀ v, G.degree v ≤ b*Real.sqrt n) →
      (∀ (r : I ↪ Fin n) (c : J ↪ Fin n), ¬ ∀ i j, G.Adj (r i) (c j)) →
      ∀ x, (hot G τ x).card ≤ C := by
  classical
  let d := τ/(2*b); have hd : 0<d := div_pos hτ (by positivity)
  have hdb : d*b = τ/2 := by dsimp only [d]; field_simp
  let a := d^Fintype.card J; have ha : 0<a := pow_pos hd _
  obtain ⟨L,hL⟩ := exists_nat_ge ((Fintype.card I:ℝ)/a)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sqrt_eventually (τ/2) (Fintype.card J) (half_pos hτ))
  refine ⟨max N (L+1),?_⟩
  intro n G hD hfree x
  by_cases hn : N ≤ n
  · let T := univ.filter fun z => τ*Real.sqrt n ≤ (code G x z : ℝ)
    let U := G.neighborFinset x
    suffices hle : T.card ≤ L by exact (card_insert_le x T).trans ((Nat.add_le_add_right hle 1).trans (le_max_right ..))
    apply le_of_not_gt; intro hmany
    have hT : (Fintype.card I:ℝ) ≤ size T*a := ((div_le_iff₀ ha).mp hL).trans
      (mul_le_mul_of_nonneg_right (by unfold size; exact_mod_cast hmany.le) ha.le)
    have hcol := hN n hn
    have hU : U.Nonempty := by
      obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le L |>.trans_lt hmany)
      have hp := (mem_filter.mp hz).2
      have hQpos : 0 < τ*Real.sqrt n := by linarith only [hcol,Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
      have hpc : 0 < code G x z := by exact_mod_cast hQpos.trans_le hp
      obtain ⟨l,hl⟩ := card_pos.mp (hpc.trans_le (pool_ge_code ..)); exact ⟨l,(mem_inter.mp hl).1⟩
    have hrow (z : Fin n) (hz : z ∈ T) : d * size U + Fintype.card J ≤ size (U.filter (G.Adj z)) := by
      have he : U.filter (G.Adj z) = pool G x z := by ext; simp [U,pool]
      rw [he]; have hpc : (code G x z : ℝ) ≤ size (pool G x z) := by unfold size; exact_mod_cast pool_ge_code x z
      have h₁ : d*size U ≤ τ/2*Real.sqrt n := calc
        _ ≤ d*(b*Real.sqrt n) := mul_le_mul_of_nonneg_left (hD x) hd.le
        _ = _ := by rw [← mul_assoc,hdb]
      linarith only [h₁,hcol,(mem_filter.mp hz).2,hpc]
    obtain ⟨r,c,h⟩ := rectangle_of_dense_rows (I:=I) (J:=J) T U hU G.Adj d hd.le hrow hT
    exact hfree r c h
  · have hcard := card_le_univ (hot G τ x); rw [Fintype.card_fin] at hcard
    exact hcard.trans ((lt_of_not_ge hn).le.trans (le_max_left ..))

/-- A single cap function (depending only on b and the fixed graph H) works at
all positive thresholds, simultaneously for all orders and prepared graphs. -/
theorem exists_hot_cap (b : ℝ) (hb : 0<b) : ∃ C : ℝ → ℕ, ∀ (n : ℕ) (G : Graph n), H.Free G →
    (∀ v, G.degree v ≤ b*Real.sqrt n) → ∀ τ : ℝ, 0<τ → ∀ x, (hot G τ x).card ≤ C τ := by
  classical
  have : Nonempty Row := ⟨.pt (0,0)⟩
  have caps (τ : ℝ) : ∃ c : ℕ, ∀ (n : ℕ) (G : Graph n), H.Free G →
      (∀ v, G.degree v ≤ b*Real.sqrt n) → 0<τ → ∀ x, (hot G τ x).card ≤ c := by
    by_cases hτ : 0<τ
    · obtain ⟨c,hc⟩ := hot_bound_of_no_rectangle Row Col b τ hb hτ
      exact ⟨c,fun n G hG hD _ => hc n G hD (fun r y h => hG (copy_of_rectangle r y h))⟩
    · exact ⟨0,fun _ _ _ _ h => (hτ h).elim⟩
  choose C hC using caps; exact ⟨C,fun n G hG hD τ => hC τ n G hG hD⟩

/-- No hot-list or bounded-pool input is required in this combined interface. -/
theorem barrier_and_open_of_degree_bounds {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hfree : ∀ᶠ i in F, H.Free (G i))
    (hl : ∀ᶠ i in F, ∀ v, 0<(G i).degree v → a*Real.sqrt (N i) ≤ (G i).degree v)
    (hu : ∀ᶠ i in F, ∀ v, (G i).degree v ≤ b*Real.sqrt (N i)) :
    (∀ ε : ℝ, 0<ε → ∀ᶠ i in F, Stats.high t (G i) ≤ 16*Stats.low (G i)+ε) ∧
    Tendsto (fun i => Stats.openMass t (G i)) F (𝓝 0) := by
  obtain ⟨C,hC⟩ := exists_hot_cap b hb
  have hp : ∀ᶠ i in F, Prepared (G i) a b C := by
    filter_upwards [hfree,hl,hu] with i hf hlo hD; exact ⟨hf,hlo,hD,hC _ _ hf hD⟩
  exact ⟨prepared_barrier G hn a b ha hb C hp,prepared_openMass G hn a b ha hb C hp⟩

end
end Cap713.Sample
