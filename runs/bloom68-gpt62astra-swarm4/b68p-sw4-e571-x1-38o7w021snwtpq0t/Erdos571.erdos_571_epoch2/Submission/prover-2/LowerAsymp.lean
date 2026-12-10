import Mathlib

namespace Erdos571.PolynomialLower

open SimpleGraph Fintype Filter Asymptotics
open scoped SimpleGraph

/-- Padding by isolated vertices preserves freeness once the old host is large
enough for the isolated vertices of the forbidden graph to be placed. -/
theorem free_padding {W V V' : Type*} [Fintype W] [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : H.Free G) (f : V ↪ V') (hsize : card W ≤ card V) :
    H.Free (G.map f) := by
  classical
  rintro ⟨φ⟩
  let s : Set W := {x | φ x ∈ Set.range f}
  let p (x : s) : V := Classical.choose x.property
  have hp (x : s) : f (p x) = φ x := Classical.choose_spec x.property
  let g : s ↪ V := ⟨p, fun {x y} hxy => Subtype.ext <| φ.injective
    (show φ x = φ y from (hp x).symm.trans ((congrArg f hxy).trans (hp y)))⟩
  obtain ⟨k⟩ : Nonempty (↥sᶜ ↪ ↥(Set.range g)ᶜ) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_compl_set,Fintype.card_range]; omega)
  let u := ((Equiv.Set.sumCompl s).symm.toEmbedding.trans
    ((Equiv.ofInjective g g.injective).toEmbedding.sumMap k)).trans
    (Equiv.Set.sumCompl (Set.range g)).toEmbedding
  have hu (x : s) : f (u x) = φ x := by
    change f ((Equiv.Set.sumCompl (Set.range g))
      (((Equiv.ofInjective g g.injective).toEmbedding.sumMap k) ((Equiv.Set.sumCompl s).symm x.val))) = φ x
    rw [((Equiv.Set.sumCompl s).symm_apply_eq).mpr (show x.val = (Equiv.Set.sumCompl s) (Sum.inl x) from rfl)]
    exact hp x
  apply h
  refine ⟨⟨⟨u,?_⟩, u.injective⟩⟩
  intro x y hxy
  have adj := φ.toHom.map_rel hxy
  obtain ⟨i,j,hij,hi,hj⟩ := (map_adj f G _ _).1 adj
  have hxi := f.injective ((hu ⟨x,i,hi⟩).trans hi.symm)
  have hyj := f.injective ((hu ⟨y,j,hj⟩).trans hj.symm)
  simpa only [Function.Embedding.coeFn_mk, hxi, hyj] using hij

theorem extremalNumber_eventual_mono {W : Type*} [Fintype W] {H : SimpleGraph W} {m n : ℕ}
    (hHm : card W ≤ m) (hmn : m ≤ n) : extremalNumber m H ≤ extremalNumber n H := by
  classical
  nth_rw 1 [← card_fin m]
  rw [extremalNumber_le_iff]
  intro G _ hG
  let ι := Fin.castLEEmb hmn
  have F := card_edgeFinset_le_extremalNumber (free_padding hG ι (by simpa using hHm))
  rw [card_fin] at F
  calc
    _ = _ := (card_edgeFinset_map ι G).symm
    _ ≤ _ := by convert! F using 1; congr!

/-- Geometric interpolation of the order bound from finite-field host sizes. -/
theorem bigO_of_geometric_bound {p a b C : ℕ} (hp : 1 < p) (hb : 0 < b) (ha : a ≤ 2 * b)
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (hd : ∀ᶠ k : ℕ in atTop, (p ^ k) ^ (2*b-a) ≤ C * extremalNumber (2*(p^k)^b) H) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop] (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  let α : ℝ := 2 - (a : ℝ) / b
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hα : 0 ≤ α := by
    dsimp [α]
    rw [sub_nonneg, div_le_iff₀ hb']
    exact_mod_cast ha
  have hα' : (b : ℝ) * α = ↑(2*b-a) := by
    rw [Nat.cast_sub ha, Nat.cast_mul]; dsimp [α]; field_simp
  let B := p^b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hp
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hd
  let K := max k₀ (card W)
  apply IsBigO.of_bound (((2:ℝ) * B)^α * C)
  filter_upwards [eventually_ge_atTop (2 * B ^ K)] with n hn
  let k := Nat.log B (n/2)
  have hBKpos : 0 < B^K := pow_pos (by omega) _
  have hn2 : n/2 ≠ 0 := by omega
  have hk : K ≤ k := Nat.le_log_of_pow_le hB (by omega)
  have hlo := Nat.pow_log_le_self B hn2
  have hhi := Nat.lt_pow_succ_log_self hB (n/2)
  change B^k ≤ n/2 at hlo
  change n/2 < B^(k+1) at hhi
  rw [pow_succ] at hhi
  have hexp (k : ℕ) : (p^k)^b = B^k := by simp only [B, ← pow_mul', Nat.mul_comm]
  have hdiv := hk₀ k ((le_max_left _ _).trans hk)
  rw [hexp] at hdiv
  have hle : card W ≤ 2*B^k := by
    have h1 := (le_max_right k₀ (card W)).trans hk
    have h2 := Nat.lt_pow_self (n := k) hB
    omega
  have hl2 := extremalNumber_eventual_mono (H := H) hle (n := n) (by omega)
  have hr : ∀ (y : ℕ), ((y:ℝ)^b)^α = (y:ℝ)^(2*b-a) := fun y => by
    rw [← Real.rpow_natCast_mul (by positivity), hα', Real.rpow_natCast]
  have hnn : (n:ℝ) ≤ (2*(B:ℝ)) * ((p^k:ℕ):ℝ)^b := by
    exact_mod_cast (show n ≤ 2 * B * (p^k)^b from by rw [hexp, mul_assoc, mul_comm B (B^k)]; omega)
  have hpow : (n:ℝ)^α ≤ (2*(B:ℝ))^α * ((p^k:ℕ):ℝ)^(2*b-a) := by
    simpa only [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)*B) (by positivity : 0 ≤ ((p^k:ℕ):ℝ)^b),hr]
      using Real.rpow_le_rpow (by positivity) hnn hα
  have hedges : (((p^k:ℕ):ℝ) ^ (2*b-a)) ≤ C * (extremalNumber n H : ℝ) := by
    exact_mod_cast hdiv.trans (Nat.mul_le_mul_left C hl2)
  change ‖(n:ℝ)^α‖ ≤ _ * ‖(extremalNumber n H:ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity),mul_assoc]
  exact hpow.trans (mul_le_mul_of_nonneg_left hedges (by positivity))

end Erdos571.PolynomialLower
