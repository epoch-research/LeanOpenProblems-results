import Submission.Core

/-! The single-edge seed and the linear endpoint for bipartite extremal numbers. -/
namespace E571
open Function SimpleGraph Finset

/-- The edge from `false` to `true`, rooted at `false`. -/
def seed : Rooted where
  V := Bool
  E := Unit
  fv := inferInstance
  fe := inferInstance
  side := id
  src := fun _ => false
  dst := fun _ => true
  src_side := fun _ => rfl
  dst_side := fun _ => rfl
  pair_inj := fun _ _ _ => Subsingleton.elim _ _
  roots := {false}
  root_indep := fun _ => Or.inr (by decide)

theorem seed_a : seed.a = 1 := by
  change Nat.card {v : Bool // v ∉ ({false} : Finset Bool)} = 1
  rw [Nat.card_eq_fintype_card]
  decide

theorem seed_b : seed.b = 1 := by decide

private theorem root_false (r : seed.R) : r.val = (false : Bool) :=
  mem_singleton.mp r.property

private theorem unroot_true (u : seed.U) : u.val = (true : Bool) :=
  Bool.of_not_eq_false fun h => u.property (mem_singleton.mpr h)

/-- Place the shared root at `v` and the private vertices at distinct neighbors. -/
private theorem seed_fits {t : ℕ} {W : Type} {G : SimpleGraph W} {c : W → Bool}
    (hc : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y) (v : W) (leaves : Fin t ↪ G.neighborSet v) :
    (seed.power t).Fits G c := by
  let f : seed.PV t → W := Sum.elim (fun _ => v) (fun p => (leaves p.1).val)
  have hadj (i : Fin t) : G.Adj v (leaves i).val := (leaves i).property
  refine ⟨f, c v, ?_, ?_, ?_⟩
  · rintro (r | ⟨i, u⟩) (s | ⟨j, w⟩) h
    · exact congrArg Sum.inl (Subtype.ext ((root_false r).trans (root_false s).symm))
    · exact False.elim ((hadj j).ne h)
    · exact False.elim ((hadj i).ne h.symm)
    · have hij : i = j := leaves.injective (Subtype.ext h)
      have huw : u = w := Subtype.ext ((unroot_true u).trans (unroot_true w).symm)
      exact congrArg Sum.inr (Prod.ext hij huw)
  · rintro (r | ⟨i, u⟩)
    · have hs : (seed.power t).side (.inl r) = false := root_false r
      simp [hs, f]
    · have hs : (seed.power t).side (.inr (i, u)) = true := unroot_true u
      rw [hs]
      exact Bool.eq_not_of_ne (hc (hadj i)).symm
  · rintro ⟨i, e⟩
    change G.Adj (f (seed.place i false)) (f (seed.place i true))
    have hr : (false : Bool) ∈ seed.roots := mem_singleton_self _
    have hu : (true : Bool) ∉ seed.roots := by change true ∉ ({false} : Finset Bool); decide
    have hs : seed.place i false = .inl ⟨false, hr⟩ := dif_pos hr
    have hd : seed.place i true = .inr (i, ⟨true, hu⟩) := dif_neg hu
    rw [hs, hd]
    exact hadj i

/-- Excluding the powered seed bounds every degree by `t - 1`, hence bounds edges linearly. -/
theorem seed_upper (t : ℕ) (ht : 0 < t) : (seed.power t).Upper 0 := by
  classical
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  intro W _ G c hc hfree
  have hdeg (v : W) : G.degree v < t := by
    apply lt_of_not_ge
    intro hv
    have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
      simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using hv
    obtain ⟨leaves⟩ := Embedding.nonempty_of_card_le hcard
    exact hfree (seed_fits hc v leaves)
  have hsum : ∑ v, G.degree v ≤ t * Fintype.card W := calc
    ∑ v, G.degree v ≤ ∑ _ : W, t := sum_le_sum fun v _ => (hdeg v).le
    _ = _ := by simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hedge : edges G ≤ t * Fintype.card W := by
    change G.edgeFinset.card ≤ _
    omega
  simp only [add_zero, Real.rpow_one]
  exact_mod_cast hedge

open Filter Asymptotics

/-- The three-vertex path with its center labelled zero. -/
private abbrev P3 := starGraph (0 : Fin 3)

private theorem p3_bipartite : P3.IsBipartite := by
  let f : Fin 3 → Fin 2 := ![0, 1, 1]
  refine ⟨⟨f, ?_⟩⟩
  exact (by decide : ∀ i j, P3.Adj i j → f i ≠ f j) _ _

private theorem p3_contained_iff {V : Type*} {G : SimpleGraph V} :
    P3 ⊑ G ↔ ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f 2, f.toHom.map_rel' (by decide : P3.Adj 0 1),
      f.toHom.map_rel' (by decide : P3.Adj 0 2), f.injective.ne (by decide : (1 : Fin 3) ≠ 2)⟩
  · rintro ⟨v, x, y, hvx, hvy, hxy⟩
    let f : Fin 3 → V := ![v, x, y]
    have hxv := hvx.symm
    have hyv := hvy.symm
    have h₁ := hvx.ne
    have h₂ := hvy.ne
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P3, f]
    · change Function.Injective f
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]

/-- Handshaking: every P₃-free graph has maximum degree at most one. -/
private theorem p3_upper (n : ℕ) : extremalNumber n P3 ≤ n / 2 := by
  classical
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff]
  intro G _ hfree
  have hd (v : Fin n) : G.degree v ≤ 1 := by
    rw [← card_neighborFinset_eq_degree, card_le_one]
    intro x hx y hy
    by_contra hxy
    exact hfree <| p3_contained_iff.mpr ⟨v, x, y, (G.mem_neighborFinset _ _).mp hx,
      (G.mem_neighborFinset _ _).mp hy, hxy⟩
  have bound : 2 * #G.edgeFinset ≤ n := calc
    2 * #G.edgeFinset = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : Fin n, (1 : ℕ) := sum_le_sum (fun i _ => hd i)
    _ = n := by simp
  omega

/-- Pair the vertices (0,1), (2,3), … and leave the last one isolated if needed. -/
private def pairing (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val / 2 = j.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem pairing_free (n : ℕ) : P3.Free (pairing n) := by
  intro h
  obtain ⟨v, x, y, ⟨hvx, hx⟩, ⟨hvy, hy⟩, hxy⟩ := p3_contained_iff.mp h
  have h₁ : v.val ≠ x.val := fun hh => hvx (Fin.ext hh)
  have h₂ : v.val ≠ y.val := fun hh => hvy (Fin.ext hh)
  exact hxy (Fin.ext (by omega))

private theorem p3_lower (n : ℕ) : n / 2 ≤ extremalNumber n P3 := by
  classical
  let a (i : Fin (n / 2)) : Fin n := ⟨2 * i.val, by have hi := i.2; omega⟩
  let b (i : Fin (n / 2)) : Fin n := ⟨2 * i.val + 1, by have hi := i.2; omega⟩
  let g : Fin (n / 2) → ↥((pairing n).edgeFinset) := fun i => ⟨s(a i, b i), by
    apply mem_edgeFinset.mpr
    change a i ≠ b i ∧ (a i).val / 2 = (b i).val / 2
    constructor
    · intro h
      have hh := congrArg Fin.val h
      simp [a, b] at hh
    · dsimp [a, b]; omega⟩
  have inj : Function.Injective g := by
    intro i j h
    have hh : s(a i, b i) = s(a j, b j) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hh with ⟨h₁, _⟩ | ⟨h₁, _⟩
    all_goals
      have h₂ := congrArg Fin.val h₁
      apply Fin.ext
      simp only [a, b] at h₂
      omega
  have count : n / 2 ≤ #(pairing n).edgeFinset := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g inj
  exact count.trans (by simpa using card_edgeFinset_le_extremalNumber (pairing_free n))

private theorem ex_P3 (n : ℕ) : extremalNumber n P3 = n / 2 := le_antisymm (p3_upper n) (p3_lower n)

/-- The three-vertex path witnesses the endpoint exponent `1`. -/
theorem endpoint : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  refine ⟨3, P3, p3_bipartite, ?_⟩
  simp only [Real.rpow_one, ex_P3]
  constructor
  · refine IsBigO.of_bound 1 (.of_forall (fun n => ?_))
    simpa using (show ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.div_le_self n 2)
  · refine IsBigO.of_bound 3 (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
    simpa using (show (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) by
      exact_mod_cast (show n ≤ 3 * (n / 2) by omega))

end E571
