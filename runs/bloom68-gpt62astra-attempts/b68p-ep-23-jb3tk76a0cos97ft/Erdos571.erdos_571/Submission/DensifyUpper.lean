import Submission.DensifyCell
import Submission.DensifyGraph

/-!
# Erdős–Simonovits densification: the upper estimate

Start with the *ordinary* extremal bound for `F`. In the cell of an edge
of an almost-regular host, a copy of connected `F` has one coherent
orientation. The two deleted endpoints then complete a copy of the full
extension `cone F c`. The cell has order `O_K(d)`, giving
`d³ ≤ O(n d^(2-a/b))` in an extension-free host. The final conversion
from almost-regular forcing to ordinary big-O is an explicit parameter.
-/

namespace E571.Densify
open SimpleGraph Finset Erdos571Clean Asymptotics Filter
noncomputable section

universe u
variable {V : Type u}

/-- The ordinary unlabelled, non-induced extremal upper bound. -/
abbrev Upper (F : SimpleGraph V) (p : ℝ) : Prop :=
  (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^p)

/-- A non-induced subgraph inherits an extremal upper bound. -/
theorem upper_of_contained {W : Type*} {F : SimpleGraph V} {J : SimpleGraph W} {p : ℝ}
    (h : F ⊑ J) (u : Upper J p) : Upper F p := by
  apply IsBigO.trans _ u
  apply isBigO_of_le; intro n
  simpa only [Real.norm_natCast, Nat.cast_le] using h.extremalNumber_le (n := n)

/-- The only host-restriction bridge used by the rational upper argument. -/
abbrev RegularizeBridge := ∀ {P B : ℕ}, 0 < P → P < B → ∀ {W : Type u} (F : SimpleGraph W),
    Forces P B (fun H => F ⊑ H.G) → Upper F (1 + (P:ℝ)/B)

/-- Both deleted endpoints are available. One common flip of the two colours,
not a prescribed orientation of the old copy, determines the new embedding. -/
theorem cone_of_cell_copy {n : ℕ} {H : Host n} {x y : Fin n} (hxy : H.G.Adj x y)
    {F : SimpleGraph V} {c : V → Bool} (hc : F.Connected) (hp : Proper F c)
    (h : F ⊑ H.G.induce (cell H.G x y : Set (Fin n))) : cone F c ⊑ H.G := by
  classical
  obtain ⟨f⟩ := h
  let g (v : V) : Fin n := (f v).val
  have homo {u v : V} (h : F.Adj u v) : H.G.Adj (g u) (g v) := f.toHom.map_adj h
  obtain ⟨rev, hrev⟩ := Template.colors_rigid hc.preconnected hc.nonempty.some c (H.side ∘ g)
    (fun h => hp h) (fun h => H.apart (homo h))
  let col (s : Bool) := if rev then !s else s
  have align (v : V) : H.side (g v) = col (c v) := hrev v
  have hi : Function.Injective col := by cases rev <;> simp [col,Function.Injective]
  let root (s : Bool) := if col s = H.side x then y else x
  have two : ∀ a b z : Bool, a ≠ z → b ≠ z → a = b := by decide
  have hpair {s t : Bool} (hne : s ≠ t) : H.G.Adj (root s) (root t) := by
    dsimp only [root]; split_ifs with hs ht ht
    · exact (hne (hi (hs.trans ht.symm))).elim
    · exact hxy.symm
    · exact hxy
    · exact (hne (hi (two _ _ _ hs ht))).elim
  have inside (v : V) := (mem_cell H.G).mp (f v).property
  have neigh (v : V) : H.G.Adj (root (c v)) (g v) := by
    have hside := H.apart hxy
    have hor : H.G.Adj x (g v) ∨ H.G.Adj y (g v) := (inside v).1
    dsimp only [root]; split_ifs with he
    · exact hor.resolve_left (fun h => H.apart h ((align v).trans he).symm)
    · exact hor.resolve_right (fun h => H.apart h (two _ _ _ hside.symm (fun h' => he ((align v).symm.trans h'))))
  have sep (v : V) (s : Bool) : g v ≠ root s := by
    dsimp only [root]; split_ifs
    · exact (inside v).2.2
    · exact (inside v).2.1
  refine ⟨⟨⟨Sum.elim g root,?_⟩,?_⟩⟩
  · rintro (v|s) (w|t) hvw
    · exact homo hvw
    · change c v = t at hvw; subst t; exact (neigh v).symm
    · change c w = s at hvw; subst s; exact neigh w
    · exact hpair hvw
  · rintro (v|s) (w|t) he
    · exact congrArg Sum.inl (f.injective (Subtype.ext he))
    · exact (sep _ _ he).elim
    · exact (sep _ _ he.symm).elim
    · apply congrArg Sum.inr; exact by_contra (fun hn => (hpair hn).ne he)

private lemma upper_all {F : SimpleGraph V} {p : ℝ} (hp : 0 ≤ p) (h : Upper F p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ A * (max 1 (m:ℝ))^p := by
  obtain ⟨C,hC,hh⟩ := isBigO_iff'.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  let B := (range N).sup (fun m => extremalNumber m F)
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg _
  refine ⟨C+B,by positivity,fun m => ?_⟩
  by_cases hm : N ≤ m
  · have bound := hN m hm
    simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at bound
    exact bound.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_right ..) hp)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
  · have hb : extremalNumber m F ≤ B := le_sup (f := fun m => extremalNumber m F) (mem_range.mpr (by omega))
    calc
      _ ≤ (B:ℝ) := by exact_mod_cast hb
      _ ≤ (C+B) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow (le_max_left ..) hp) (by positivity)

/-- The real-exponent form of the neighbourhood estimate on a regular host.
The constant is independent of `n,d` (and hence usable after regularization). -/
theorem cone_regular_bound {p : ℝ} (hp₁ : 1 ≤ p) {F : SimpleGraph V} {c : V → Bool}
    (hc : F.Connected) (hp : Proper F c) (h : Upper F p) (K : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n d : ℕ) (H : Host n), 0 < n → 0 < d → H.Regular d K →
      (cone F c).Free H.G → (d:ℝ)^(3-p) ≤ n*D := by
  classical
  have hp₀ : 0 ≤ p := zero_le_one.trans hp₁
  obtain ⟨A,hA,hall⟩ := upper_all hp₀ h
  let L := 2*((K:ℝ)+1)
  let D := 2*A*L^p + 4*K
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨D,by dsimp [D,L]; positivity,?_⟩
  intro n d H hn hd hreg havoid
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨x,y,hxy,hm,hmass⟩ := exists_dense_cell H hn hd hreg
  have hfree := fun hf => havoid (cone_of_cell_copy hxy hc hp hf)
  let s := cell H.G x y
  let B := H.G.induce (s : Set (Fin n))
  have hfree' : F.Free B := hfree
  have he : (#B.edgeFinset : ℝ) ≤ extremalNumber #s F := by
    exact_mod_cast (Fintype.card_coe s ▸ card_edgeFinset_le_extremalNumber hfree')
  have hsize : max 1 (#s:ℝ) ≤ L*d := by
    apply max_le
    · exact (one_mul (1:ℝ) ▸ (mul_le_mul hL hd₁ zero_le_one (zero_le_one.trans hL)))
    · have hm' : (#s:ℝ) ≤ 2*(K:ℝ)*d := by exact_mod_cast hm
      exact hm'.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hd'.le)
  have hbound := (he.trans (hall #s)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize hp₀) hA)
  rw [Real.mul_rpow (zero_le_one.trans hL) hd'.le] at hbound
  have hlin : (d:ℝ) ≤ (d:ℝ)^p := by simpa using Real.rpow_le_rpow_of_exponent_le hd₁ hp₁
  change (d:ℝ)^3 ≤ n * (2*(#B.edgeFinset:ℝ) + 4*K*d) at hmass
  have hbig : (d:ℝ)^3 ≤ (n*D)*(d:ℝ)^p := hmass.trans (by
    rw [mul_assoc (n:ℝ) D]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    dsimp only [D]; linarith only [hbound, mul_le_mul_of_nonneg_left hlin (by positivity : (0:ℝ) ≤ 4*K)])
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd' p)).mp
  rwa [← Real.rpow_add hd', sub_add_cancel, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- The full extension, with **adjacent** anchors, is forced above the new degree scale. -/
theorem cone_forces {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) {F : SimpleGraph V} {c : V → Bool}
    (hc : F.Connected) (hp : Proper F c) (h : Upper F (2 - (a:ℝ)/b)) :
    Forces b (a+b) (fun H => cone F c ⊑ H.G) := by
  have hb : 0 < b := ha.trans_le hab
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hdiv : (a:ℝ)/b ≤ 1 := (div_le_iff₀ hb').mpr (by simpa using (show (a:ℝ) ≤ b by exact_mod_cast hab))
  intro K
  obtain ⟨D,_,hD⟩ := cone_regular_bound (by linarith : 1 ≤ 2 - (a:ℝ)/b) hc hp h K
  refine ⟨⌈D^b⌉₊,?_⟩
  intro n d H hn hreg hscale
  by_contra havoid
  have hd : 0 < d := by
    by_contra! he
    rw [show d = 0 by omega, zero_pow (by omega : a+b ≠ 0)] at hscale; omega
  have hdq := hD n d H hn hd hreg havoid
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg d) _) hdq b
  have hqb : (3 - (2 - (a:ℝ)/b))*(b:ℝ) = ((a+b:ℕ):ℝ) := by push_cast; field_simp; ring
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), hqb, Real.rpow_natCast,mul_pow] at hpow
  have hfinal := hpow.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (D^b)) (by positivity))
  rw [mul_comm ((n:ℝ)^b)] at hfinal
  exact hscale.not_ge (by exact_mod_cast hfinal)

/-- The ordinary one-pair Erdős–Simonovits upper bound. -/
theorem cone_upper (regularize : RegularizeBridge.{u}) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {F : SimpleGraph V} {c : V → Bool} (hc : F.Connected) (hp : Proper F c)
    (h : Upper F (2 - (a:ℝ)/b)) : Upper (cone F c) (2 - (a:ℝ)/(a+b)) := by
  have he : 1 + (b:ℝ)/(a+b:ℕ) = 2 - (a:ℝ)/(a+b) := by
    push_cast; field_simp [show (a:ℝ)+b ≠ 0 by positivity]; ring
  rw [← he]
  exact regularize (ha.trans_le hab) (by omega : b < a+b) _ (cone_forces ha hab hc hp h)

end
end E571.Densify
