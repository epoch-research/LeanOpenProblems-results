import Submission.Residual

/-! A minimum-degree obstruction. Complete the graph by joining any two vertices
whose neighborhoods are disjoint. Under the degree hypothesis this preserves
triangle-freeness. We use an eight-vertex test and count incidences on a pentagon.
The pentagon argument does not require any theorem about graph homomorphisms. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

private structure Full (G : SimpleGraph V) (w : V → ℝ) : Prop where
  pos : 0 ≤ w
  total : mass w = 10
  tri : ∀ {i j k}, G.Adj i j → G.Adj j k → ¬G.Adj i k
  full : ∀ {i j}, ¬G.Adj i j → ∃ k, G.Adj i k ∧ G.Adj j k
  lo : ∀ i, 15/4 < nb G w i
  hi : ∀ i, nb G w i < 4

namespace Full
variable {a b c d e u : V}

private lemma pair (H : Full G w) (hab : G.Adj a b) (i : V) :
    near G w a i + near G w b i ≤ w i := by
  have h := H.tri hab (k := i)
  have h0 : 0 ≤ w i := H.pos i
  unfold near; split_ifs <;> first | linarith | solve_by_elim

private lemma point (_H : Full G w) (a i : V) :
    near G w a i = 0 ∨ near G w a i = w i := by unfold near; split <;> simp

set_option maxHeartbeats 600000 in
private lemma triple (H : Full G w) (hab : G.Adj a b) (hbc : G.Adj b c)
    (ha : ¬G.Adj u a) (hb : ¬G.Adj u b) (hc : ¬G.Adj u c) :
    ∃ y, G.Adj u y ∧ G.Adj a y ∧ G.Adj c y := by
  by_contra h
  obtain ⟨x, hux, hax⟩ := H.full ha
  obtain ⟨y, huy, hby⟩ := H.full hb
  obtain ⟨z, huz, hcz⟩ := H.full hc
  have hl : mass (near G w u + near G w u + near G w a + near G w b + near G w c +
      near G w x + near G w y + near G w z) ≤ mass ((3:ℝ) • w) := by
    apply mass_le; intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : G.Adj u i
    · rw [show near G w u i = w i from if_pos hu,
        show near G w x i = 0 from if_neg (H.tri hux.symm hu),
        show near G w y i = 0 from if_neg (H.tri huy.symm hu),
        show near G w z i = 0 from if_neg (H.tri huz.symm hu)]
      by_cases h₁ : G.Adj a i
      · rw [show near G w c i = 0 from if_neg (fun h₂ => h ⟨i, hu, h₁, h₂⟩)]
        linarith only [H.pair hab i]
      · rw [show near G w a i = 0 from if_neg h₁]; linarith only [H.pair hbc i]
    · rw [show near G w u i = 0 from if_neg hu]
      linarith only [H.pair hax i, H.pair hby i, H.pair hcz i]
  simp only [mass_add, mass_near, mass_smul, H.total] at hl
  linarith only [hl, H.lo u, H.lo a, H.lo b, H.lo c, H.lo x, H.lo y, H.lo z]

private lemma five (H : Full G w) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a) (i : V) :
    near G w a i + near G w b i + near G w c i + near G w d i + near G w e i ≤
      2 * w i := by
  rcases H.point a i with h|h
  · linarith only [h, H.pair hbc i, H.pair hde i]
  · linarith only [h, H.pair hab i, H.pair hcd i, H.pair hea i]

private lemma hits (H : Full G w) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hu : G.Adj u a) : G.Adj u c ∨ G.Adj u d := by
  by_contra! h
  obtain ⟨y, huy, hby, hdy⟩ := H.triple hbc hcd (H.tri hu hab) h.1 h.2
  obtain ⟨x, hux, hcx⟩ := H.full h.1
  have hl : mass (near G w a + near G w b + near G w c + near G w d + near G w e +
      near G w x + near G w y + near G w u) ≤ mass ((3:ℝ) • w) := by
    apply mass_le; intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₀ := H.five hab hbc hcd hde hea i
    rcases H.point x i with hx|hx
    · linarith only [hx, h₀, H.pair huy i]
    rcases H.point y i with hy|hy
    · linarith only [hy, h₀, H.pair hux i]
    linarith only [hx, hy, H.pair hby i, H.pair hdy i, H.pair hcx i,
      H.pair hea i, H.pair hux i]
  simp only [mass_add, mass_near, mass_smul, H.total] at hl
  linarith only [hl, H.lo a, H.lo b, H.lo c, H.lo d, H.lo e, H.lo x, H.lo y, H.lo u]

private lemma two (H : Full G w) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a) (i : V) :
    2 * w i ≤ near G w a i + near G w b i + near G w c i + near G w d i + near G w e i := by
  have h₀ : 0 ≤ near G w a i := near_pos G H.pos a i
  have h₁ : 0 ≤ near G w b i := near_pos G H.pos b i
  have h₂ : 0 ≤ near G w c i := near_pos G H.pos c i
  have h₃ : 0 ≤ near G w d i := near_pos G H.pos d i
  have h₄ : 0 ≤ near G w e i := near_pos G H.pos e i
  have hit : ∀ v, G.Adj i v → near G w v i = w i := fun _ hv => if_pos hv.symm
  by_cases ha : G.Adj i a
  · rw [hit _ ha]; rcases H.hits hab hbc hcd hde hea ha with h|h <;> rw [hit _ h] <;> linarith
  by_cases hb : G.Adj i b
  · rw [hit _ hb]; rcases H.hits hbc hcd hde hea hab hb with h|h <;> rw [hit _ h] <;> linarith
  by_cases hc : G.Adj i c
  · rw [hit _ hc]; rcases H.hits hcd hde hea hab hbc hc with h|h <;> rw [hit _ h] <;> linarith
  have hd : ¬G.Adj i d := fun h => (H.hits hde hea hab hbc hcd h).elim ha hb
  obtain ⟨y, hy, hay, hcy⟩ := H.triple hab hbc ha hb hc
  have he : ¬G.Adj i e := fun h => (H.hits hea hab hbc hcd hde h).elim hb hc
  exact False.elim ((H.hits hcy.symm hcd hde hea hay hy).elim hd he)

private lemma impossible (H : Full G w) : False := by
  have ht : 0 < mass w := by rw [H.total]; norm_num
  have := nonempty_of_mass ht
  let a := Classical.arbitrary V
  obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
    by_contra! h
    have h₀ : nb G w a = 0 := by simp [nb, h]
    linarith [H.lo a]
  obtain ⟨d, hda, hdb⟩ : ∃ d, ¬G.Adj d a ∧ ¬G.Adj d b := by
    by_contra! h
    have hu : w ≤ near G w a + near G w b := by
      intro i
      rw [Pi.add_apply]; by_cases hia : G.Adj i a
      · rw [show near G w a i = w i from if_pos hia.symm]
        exact le_add_of_nonneg_right (near_pos G H.pos b i)
      · rw [show near G w b i = w i from if_pos (h i hia).symm]
        exact le_add_of_nonneg_left (near_pos G H.pos a i)
    have ht' := mass_le hu
    rw [mass_add, mass_near, mass_near, H.total] at ht'
    linarith [H.hi a, H.hi b]
  obtain ⟨c, hdc, hbc⟩ := H.full hdb
  obtain ⟨e, hde, hae⟩ := H.full hda
  have h : mass ((2:ℝ) • w) ≤ mass (near G w a + near G w b + near G w c +
      near G w d + near G w e) := by
    apply mass_le; intro i
    exact H.two hab hbc hdc.symm hde hae.symm i
  simp only [mass_add, mass_near, mass_smul, H.total] at h
  linarith only [h, H.hi a, H.hi b, H.hi c, H.hi d, H.hi e]

end Full

/-- Every hypothetical counterexample has a vertex of degree at most 3/8 of
its order, even after the fractional reduction. -/
theorem Bad.low_vertex (b : Bad G w) : ∃ i, nb G w i ≤ 15/4 := by
  by_contra! h
  let H : SimpleGraph V := {
    Adj := fun i j => ∀ k, G.Adj i k → ¬G.Adj j k
    symm := ⟨fun i j hij k hjk hik => hij k hik hjk⟩
    loopless := ⟨by
      intro i hi
      have hn : ∀ k, ¬ G.Adj i k := fun k hk => hi k hk hk
      have h₀ : nb G w i = 0 := by simp [nb, hn]
      linarith [h i]⟩ }
  have sub : ∀ {i j}, G.Adj i j → H.Adj i j := fun hij _ hi => not_triangle b.cf hij hi
  have tri : ∀ {i j k}, H.Adj i j → H.Adj j k → ¬H.Adj i k := by
    intro i j k hij hjk hik
    have hp : near G w i + near G w j + near G w k ≤ w := by
      intro l; simp only [Pi.add_apply, near]
      by_cases il : G.Adj i l
      · simp [il, hij l il, hik l il]
      by_cases jl : G.Adj j l
      · simp [il, jl, hjk l jl]
      by_cases kl : G.Adj k l
      · simp [il, jl, kl]
      simpa [il, jl, kl] using (show 0 ≤ w l from b.pos l)
    have he := mass_le hp
    simp only [mass_add, mass_near, b.total] at he
    linarith [h i, h j, h k]
  refine Full.impossible (G := H) (w := w) ⟨b.pos, b.total, tri, ?_, ?_, ?_⟩
  · intro i j hn
    change ¬ ∀ k, G.Adj i k → ¬G.Adj j k at hn
    push Not at hn
    obtain ⟨k, hik, hjk⟩ := hn
    exact ⟨k, sub hik, sub hjk⟩
  · intro i
    refine lt_of_lt_of_le (h i) (sum_le_sum ?_)
    intro j _
    by_cases hij : G.Adj i j
    · simp [hij, sub hij]
    · rw [if_neg hij]; split
      · exact b.pos j
      · exact le_rfl
  · intro i
    have hi : G.IsIndepSet {j | H.Adj i j} := by
      intro j hj k hk _ hjk
      exact tri hj (sub hjk) hk
    change mass (pick w {j | H.Adj i j}) < 4
    exact b.independent _ hi

end Erdos128
