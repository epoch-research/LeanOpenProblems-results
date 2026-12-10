import Submission.FrameIsolation
import Submission.FrameCount
import Submission.FrameLatin

/-!
# Binary-order rigidity for the ordinary split-free base graph

Near-maximal arc count and a small *first moment* on multiply covered pairs
force binary order on the square-root scale. The graph is not required to be
bipartite or to have a maximum-degree bound.
-/
namespace E713
open Finset SimpleGraph Equiv
noncomputable section
namespace Frame

/-- The finite, capped frame-counting interface. `Bad` counts unusable pairs,
and `Dirty` counts their common-neighbour witnesses. -/
theorem capped_table {X : Type*} [Fintype X] [Nonempty X] (G : SimpleGraph X) (D : ℕ)
    (hd : 0 < D) (hc : Fintype.card X ≤ D^2) (cap : ∀ x, (nb G x).card ≤ D) (hs : ¬ Split G) :
    ∃ (rows : Fin D → Perm (Fin D)) (Good : Fin D → Fin D → Prop),
      (∀ i j y, i ≠ j → Good i y → Good j y → rows i y ≠ rows j y) ∧
      Fintype.card X^4 ≤ (Fintype.card X*D^3)*latinSuccessCount rows Good +
        63*((cnt (Bad G) + cnt (Dirty G))*D^4) := by
  obtain ⟨C⟩ := chart_of_cap G hd cap
  obtain ⟨rows,Good,hL,hT⟩ := latin_of_clean C hd hs
  exact ⟨rows,Good,hL,(clean_count G C hc).trans (Nat.add_le_add_right hT _)⟩

/-- Chord bound on `[0,1]`, to keep track of the leading coefficient after
rounding up the degree cap. -/
private theorem chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    (1+x)^k ≤ 1+((2:ℝ)^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have coef : 0 ≤ (2:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [pow_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith),
      mul_nonneg coef (mul_nonneg hx (sub_nonneg.mpr hx'))]

/-- Convert the natural-number coding bound into the success rate for the
Latin input. There is no constant-factor loss in the success rate. -/
private theorem success_rate {n D S E : ℕ} {m h δ : ℝ} (hm : 0 < m) (m2 : m^2 = n)
    (hh : 0 < h) (h1 : h ≤ 1/2) (hd : 5000*h ≤ δ) (lo : m ≤ D) (hi : (D:ℝ) ≤ (1+2*h)*m)
    (he : (E:ℝ) ≤ 4*h*n^2) (hc : n^4 ≤ (n*D^3)*S + 63*(E*D^4)) :
    (1-δ)*(D:ℝ)^3 ≤ S := by
  have nn : 0 < (n:ℝ) := m2 ▸ sq_pos_of_pos hm
  have dp : 0 < (D:ℝ) := hm.trans_le lo
  have d2 : (D:ℝ) ≤ 2*m := hi.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le)
  have pow4 : (D:ℝ)^4 ≤ 16*n^2 := calc
    _ ≤ (2*m)^4 := by gcongr
    _ = _ := by rw [← m2]; ring
  have pow6u : (n:ℝ)*D^6 ≤ (1+126*h)*n^4 := by
    calc _ ≤ (n:ℝ)*((1+2*h)*m)^6 := by gcongr
         _ = (1+2*h)^6*(n:ℝ)^4 := by rw [← m2]; ring
         _ ≤ (1 + (((2:ℝ)^6-1)*(2*h)))*n^4 := by gcongr; exact chord (by positivity) (by linarith) 6
         _ = _ := by ring
  have pow6l : (n:ℝ)^4 ≤ n*D^6 := calc
    _ = (n:ℝ)*m^6 := by rw [← m2]; ring
    _ ≤ _ := by gcongr
  have err := mul_le_mul he pow4 (by positivity) (by positivity)
  have cnt : (n:ℝ)^4 ≤ (n*D^3)*(S:ℝ) + 63*((E:ℝ)*D^4) := by exact_mod_cast hc
  have budget : 4158*h*(n:ℝ)^4 ≤ δ*((n:ℝ)*D^6) :=
    mul_le_mul (by linarith) pow6l (by positivity) (by linarith)
  apply le_of_mul_le_mul_left (a := (n:ℝ)*D^3) _ (by positivity)
  nlinarith only [cnt,err,budget,pow6u]

end Frame
open E713.Frame

/-- A near-peak ordinary split-free graph with small multiply covered wedge
mass has square-root order within the stated window of a power of two. -/
theorem frame_rigidity :
    ∃ ε : ℝ, ε > 0 ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∀ B : SimpleGraph (Fin n), ¬ Split B →
      (tail B 2 : ℝ) ≤ ε*n^2 → (1-ε)*scale n ≤ arcs B →
      ∃ a : ℕ, (0.8 : ℝ)*Real.sqrt n ≤ 2^a ∧ (2^a : ℝ) ≤ 1.2*Real.sqrt n := by
  obtain ⟨δ,hδ,latin⟩ := latin_binary_order_rigidity
  let h := min (δ/10000) (1/10000)
  have hh : 0 < h := lt_min (by positivity) (by norm_num)
  have hd : 5000*h ≤ δ := by linarith [min_le_left (δ/10000) (1/10000)]
  have h1 : h ≤ 1/10000 := min_le_right _ _
  refine ⟨h^4/100,by positivity,⌈(100/h^4)^2⌉₊,?_⟩
  intro n hn B hB ht ha
  let m := Real.sqrt n
  have ge : 100/h^4 ≤ m := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hm : 0 < m := lt_of_lt_of_le (by positivity) ge
  have large : 1 ≤ (h^4/100)*m := calc
    1 = (h^4/100)*(100/h^4) := by field_simp [hh.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ge (by positivity)
  have m2 : m^2 = n := Real.sq_sqrt (by positivity)
  have npos : 0 < n := by exact_mod_cast (m2 ▸ sq_pos_of_pos hm : 0 < (n:ℝ))
  let : Nonempty (Fin n) := ⟨⟨0,npos⟩⟩
  obtain ⟨H,D,hsub,cap,lo,hi,he⟩ := isolation B hh (by linarith) large ht ha
  change m ≤ D at lo; change (D:ℝ) ≤ (1+2*h)*m at hi
  have dpos : 0 < D := by exact_mod_cast hm.trans_le lo
  have nc : Fintype.card (Fin n) ≤ D^2 := by
    simp only [Fintype.card_fin]
    exact_mod_cast (m2 ▸ pow_le_pow_left₀ hm.le lo 2 : (n:ℝ) ≤ (D:ℝ)^2)
  have noH : ¬ Split H := by
    rintro ⟨p,l,hpl,inc⟩; exact hB ⟨p,l,hpl,fun i j hij => hsub (inc i j hij)⟩
  obtain ⟨rows,Good,hl,hc⟩ := capped_table H D dpos nc cap noH
  simp only [Fintype.card_fin] at hc
  obtain ⟨a,al,au⟩ := latin D dpos rows Good hl (Frame.success_rate hm m2 hh (by linarith) hd lo hi
    (by exact_mod_cast he) hc)
  refine ⟨a,?_,?_⟩
  · change 0.8*m ≤ _; linarith
  · change _ ≤ 1.2*m
    nlinarith only [hi,au,mul_le_mul_of_nonneg_right h1 hm.le, hm.le]

end
end E713
