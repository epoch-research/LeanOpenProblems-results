import Submission.PowerPattern

/-! # Clean disjoint powers: the algebraic lower-bound core

For any oriented, labelled bipartite `Pattern r a b` with independent roots and
`0 < a ≤ b`, there is one coefficient array in every sufficiently large finite extension
of a fixed field that works for **both** orientations. In a packing at common root images
it bounds each observed scalar projection by a constant `B`, hence bounds the packing by
`B^b`. There is no balance, generic-root, or non-overlap hypothesis on root coordinates.
We make no assertion about the number of *overlapping* extensions.

`clean_power_F2` specializes to all sufficiently large consecutive extension degrees and
gives the exact host sizes. See `PowerPattern` for `Pattern`, `IsPacking`, `HasPower`, and
the host-graph adjacency bridge. `projection_grid` from `Working.PivotGrid` is the
pattern-independent chart engine.
-/

namespace PowerAlgebra

open scoped Classical

variable {r a b : ℕ}

/-- Bound each scalar projection of **any packing** in either orientation, simultaneously,
with coefficients depending on the field but not on the roots, packing size, role, coordinate,
or orientation. The base field need not be infinite. -/
theorem clean_scalar_bounds (k : Type) [Field k] (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b) :
    ∃ A B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], A < Fintype.card K →
      ∃ c : Coeff r a b K, ∀ (t : ℕ) (rev : Bool) (X : Petals r a b t K),
        IsPacking (P.orient rev) c X → ∀ (n : Fin a) (d : Axis a b),
          (Finset.univ.image (fun i => X.inner i n d)).card ≤ B := by
  classical
  let s := probes r b
  let E := Fin s × Fin b
  let U := PowerLabel r a s × Axis a b
  let J := Bool × (Fin a × Axis a b)
  let input (j : J) (e : E) : Input a b → U :=
    Sum.elim (fun h => (liftLabel e.1 ((P.orient j.1).left e.2), h))
      (fun u => (liftLabel e.1 ((P.orient j.1).right e.2), .inl u))
  let output (j : J) (o : Fin a) (e : E) : U :=
    (liftLabel e.1 ((P.orient j.1).right e.2), .inr o)
  let mark (j : J) (i : Fin s) : U := (.inr (i,j.2.1), j.2.2)
  let : Nonempty (Input a b) := ⟨.inl (.inr ⟨0,ha⟩)⟩
  have hd : Fintype.card E - 1 ≤ boxDegree r b := by simp [E,s,boxDegree]
  have hdim : Fintype.card U + 1 < Fintype.card (Fin s) + Fintype.card (Fin a) * Fintype.card E := by
    simp only [U,E,PowerLabel,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,card_axis hab]
    calc
      (r + s * a) * b + 1 = r*b + 1 + a * (s*b) := by ring
      _ < s + a * (s*b) := Nat.add_lt_add_right (by dsimp [s, probes]; omega) _
  obtain ⟨A,B,hAB⟩ := projection_grid k (boxDegree r b) hd input output mark hdim
  refine ⟨A,B,?_⟩
  intro K _ _ _ hq
  obtain ⟨c,hc⟩ := hAB K hq
  refine ⟨c,?_⟩
  intro t rev X pack n d
  apply hc
  intro z hz hi
  have hz' (i : Fin s) : ∃ p : Fin t, X.inner p n d = z i := by
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hz i
  choose pick hpick using hz'
  let g : Fin s ↪ Fin t := ⟨pick, fun i j hij => hi <|
    ((hpick i).symm.trans (congrArg (fun p => X.inner p n d) hij)).trans (hpick j)⟩
  let X' := X.select g
  let Q := P.orient rev
  have pack' : IsPacking Q c X' := pack.select g
  let j : J := (rev,n,d)
  let v (p : U) := X'.onLabel p.1 p.2
  have hinput (e : E) : (fun h => v (input j e h)) =
      edgeInput (X'.vertex e.1 (Q.left e.2)) (X'.vertex e.1 (Q.right e.2)) := by
    funext h
    cases h with
    | inl d => exact congrFun (X'.onLabel_lift e.1 (Q.left e.2)) d
    | inr u => exact congrFun (X'.onLabel_lift e.1 (Q.right e.2)) (.inl u)
  refine ⟨j,v,hpick,?_,?_⟩
  · intro e f h
    exact pack'.inputs_injective ((hinput e).symm.trans (h.trans (hinput f)))
  · intro o e
    rw [hinput]
    exact (pack'.incident e.1 e.2 o).trans
      (congrFun (X'.onLabel_lift e.1 (Q.right e.2)).symm (.inr o))

/-- Counting vector-valued observations using a separate (possibly different) small scalar
set for each coordinate. -/
theorem card_le_of_projections {I H K : Type} [Fintype I] [Fintype H]
    (x : I → H → K) (hx : Function.Injective x) (B : ℕ)
    (hB : ∀ h, (Finset.univ.image (fun i => x i h)).card ≤ B) :
    Fintype.card I ≤ B ^ Fintype.card H := by
  classical
  let S (h : H) := Finset.univ.image (fun i => x i h)
  let f (i : I) (h : H) : S h := ⟨x i h, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := fun i j h => hx <| funext fun u =>
    congrArg Subtype.val (congrFun h u)
  calc
    _ ≤ Fintype.card (∀ h : H, S h) := Fintype.card_le_of_injective f hf
    _ = ∏ h : H, (S h).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _h : H, B := Finset.prod_le_prod' (fun h _ => hB h)
    _ = _ := by simp

/-- Uniform bound on the size of every clean aligned power, in every large finite extension.
There are `b` coordinates at the one distinguished interior label used to count petals. -/
theorem clean_packing_bound (k : Type) [Field k] (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b) :
    ∃ A B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], A < Fintype.card K →
      ∃ c : Coeff r a b K, ∀ (t : ℕ) (rev : Bool), HasPower (P.orient rev) c t → t ≤ B^b := by
  obtain ⟨A,B,h⟩ := clean_scalar_bounds k P ha hab
  refine ⟨A,B,?_⟩
  intro K _ _ _ hq
  obtain ⟨c,hc⟩ := h K hq
  refine ⟨c,?_⟩
  rintro t rev ⟨X,pack⟩
  let n : Fin a := ⟨0,ha⟩
  simpa only [Fintype.card_fin, card_axis hab] using
    card_le_of_projections (fun i => X.inner i n) (pack.inner_injective n) B (hc t rev X pack n)

/-- **Clean disjoint power lower-bound core.** For every sufficiently large `m` (gap one!),
there is an array over `𝔽_(2^m)` whose host on `2 q^b` vertices has exactly `q^(2b-a)`
edges and avoids *every* aligned clean `t`-power with `t ≥ t₀`, in either orientation. -/
theorem clean_power_F2 (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t₀ m₀ : ℕ, ∀ m ≥ m₀,
      Nat.card (GaloisField 2 m) = 2^m ∧ ∃ c : Coeff r a b (GaloisField 2 m),
        Nat.card (Host a b (GaloisField 2 m)) = 2 * (2^m)^b ∧
        (hostGraph c).edgeSet.ncard = (2^m)^(2*b-a) ∧
        ∀ t ≥ t₀, ∀ rev : Bool, ¬ HasPower (P.orient rev) c t := by
  classical
  obtain ⟨A,B,h⟩ := clean_packing_bound (ZMod 2) P ha hab
  refine ⟨B^b+1,A+1,?_⟩
  intro m hm
  have hq := GaloisField.card 2 m (by omega : m ≠ 0)
  let := Fintype.ofFinite (GaloisField 2 m)
  have hfc : Fintype.card (GaloisField 2 m) = 2^m := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨c,hc⟩ := h (GaloisField 2 m) (by rw [hfc]; exact (by omega : A ≤ m).trans_lt m.lt_two_pow_self)
  obtain ⟨hv,he⟩ := host_size hab c
  rw [hfc] at hv he
  refine ⟨hq,c,?_,?_,?_⟩
  · rwa [Nat.card_eq_fintype_card]
  · rwa [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at he
  · intro t ht rev hp
    exact (by omega : ¬ t ≤ B^b) (hc t rev hp)

/-- Discreteness costs at most a factor `2^(b+1)` in the scale `q^b`, including
the two vertex classes. The field extension degree still exceeds the requested threshold. -/
theorem fieldScale_near_order (b m₀ : ℕ) (hb : 0 < b) (n : ℕ) (hn : 2 * (2^b)^m₀ ≤ n) :
    ∃ m ≥ m₀, 2 * (2^m)^b ≤ n ∧ n < (2^m)^b * 2^(b+1) := by
  let B : ℕ := 2^b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' (by decide : 1 < 2)
  have ht : B^m₀ ≤ n / 2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by
    simpa only [B, mul_comm (2 : ℕ) _] using hn)
  have hne : n / 2 ≠ 0 := ((pow_pos (by omega : 0 < B) m₀).trans_le ht).ne'
  let m := Nat.log B (n/2)
  have hpow : B^m = (2^m)^b := by
    change ((2:ℕ)^b)^m = _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm b m]
  refine ⟨m, Nat.le_log_of_pow_le hB ht, ?_, ?_⟩
  · rw [← hpow, mul_comm]
    exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).mp (Nat.pow_log_le_self B hne)
  · calc
      n < B^(m+1)*2 := (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mp (Nat.lt_pow_succ_log_self hB _)
      _ = _ := by rw [pow_succ B, hpow, pow_succ (2:ℕ) b, mul_assoc]

/-- A near-order form of the lower bound, ready for a padding argument. The graph here
has **at most** `n` vertices; no padding or unaligned containment claim is implicit. -/
theorem clean_power_near_order (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t₀ N : ℕ, ∀ n ≥ N, ∃ (m : ℕ) (c : Coeff r a b (GaloisField 2 m)),
      Nat.card (Host a b (GaloisField 2 m)) ≤ n ∧
      ((n:ℝ) / 2^(b+1)) ^ ((2:ℝ) - a / b) ≤ ((hostGraph c).edgeSet.ncard : ℝ) ∧
      ∀ t ≥ t₀, ∀ rev : Bool, ¬ HasPower (P.orient rev) c t := by
  obtain ⟨t₀,m₀,h⟩ := clean_power_F2 P ha hab
  have hb := ha.trans_le hab
  refine ⟨t₀,2*(2^b)^m₀,?_⟩
  intro n hn
  obtain ⟨m,hm,hv,hscale⟩ := fieldScale_near_order b m₀ hb n hn
  obtain ⟨_,c,hv',he,hfree⟩ := h m hm
  refine ⟨m,c,hv'.le.trans hv,?_,hfree⟩
  simp only [he, Nat.cast_pow, Nat.cast_ofNat]
  rw [TreePowerChart.edge_scale a b hab hb ((2:ℝ)^m) (by positivity)]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hratio : (a:ℝ)/b ≤ 1 := (div_le_iff₀ hb').mpr (by rw [one_mul]; exact_mod_cast hab)
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast hscale.le

#print axioms clean_scalar_bounds
#print axioms card_le_of_projections
#print axioms clean_packing_bound
#print axioms clean_power_F2
#print axioms clean_power_near_order

end PowerAlgebra
