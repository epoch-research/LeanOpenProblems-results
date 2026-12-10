import Submission.E713.SavingAlgebra
import Submission.E713.SavingDense

/-! # Forcing a contradiction from a maximizing cut layer at finite order

The first cap has a `32e` mass deficit, the second a `640u` deficit. The
resolutions are nested in the order `e ≤ u ≤ v`, chosen *after* requesting the
caps from maximality. This avoids assuming a uniform modulus for the near-full
first-mass scales.
-/
namespace E713.SavingProof
open Finset SimpleGraph MixedLink MildProof
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem no_capped_layer (R : X → Y → Prop) (hf : freeRel R) (ht : freeRel (tr R))
    {n D C k : ℕ} {e u v : ℝ} (sc : Scale n e) (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n)
    (dx : ∀ x, deg R x ≤ D) (dy : ∀ y, deg (tr R) y ≤ D) (hD : lg n D ≤ 1/2+e)
    (hC : lg n C ≤ e) (hered : ∀ P Z, area R P Z ^ 2 ≤ C*(P.card+Z.card)^3)
    (eu : e ≤ u) (uv : u ≤ v) (hv : 100000*v < lg n k)
    (full : 2-e ≤ lg n (mass (tr R) k))
    (cap1 : ∀ K : ℕ, 0 < K → K ≤ n → 2-32*e ≤ lg n (mass R K) → lg n K ≤ lg n k+u)
    (cap2 : ∀ K : ℕ, 0 < K → K ≤ n → 2-640*u ≤ lg n (mass (tr R) K) → lg n K ≤ lg n k+v)
    (hk : k ≤ n) : False := by
  let a := lg n k
  have he := sc.pos
  have hkn := (lg_mono sc.hn hk).trans sc.logN
  have hT := pos_of_lg (by linarith only [full,he,hkn,hv,uv,eu] : 0 < lg n (mass (tr R) k))
  have hne : (pool (tr R) k).Nonempty := by
    by_contra h; simp [mass,not_nonempty_iff_eq_empty.mp h] at hT
  obtain ⟨U,hU⟩ := hne
  have ha : a ≤ 1/2+e := (lg_mono sc.hn ((mem_pool.mp hU).2.1.trans ((code_le_deg (tr R) U).trans (dy _)))).trans hD
  have hn : 0 < n := by have := sc.hn; omega
  obtain ⟨K,hK,hKn,hopp⟩ := opposite_layer R hn hy k
  let W := pool R K
  let d := subData R W k
  let Q := inc R W k
  have hq : 2+a-10*e ≤ lg n Q := by
    have hh : 2+lg n k-3*e ≤ lg n Q := initial_inc sc (by linarith only [he,hv,uv,eu]) full hT hopp
    dsimp [a]; linarith only [hh,he]
  obtain ⟨b,s,htrans⟩ := transfer hf hn hx hy dx dy (k := k) (Subset.rfl : W ⊆ pool R K)
  have cap := sub_capacity (k := k) (Subset.rfl : W ⊆ pool R K)
  have slots := sub_slots (Subset.rfl : W ⊆ pool R K)
  change 100000*v < a at hv
  have hfull := (transferred_mass sc htrans hD (by change a ≤ a+e; linarith) ha (by linarith) hq cap slots hK).1
  have hKu := cap1 K hK hKn hfull
  obtain ⟨c,K',W',hc,_,hK',hKn',hW',hcw,hsel,hcap'⟩ := reverse_selection R (k := k) (K := K) hn hx hy
  let Q' := inc (tr R) W' K
  have nonempty' (hp : 0 < Q') : W'.Nonempty := by by_contra h; simp [Q',inc,not_nonempty_iff_eq_empty.mp h] at hp
  have deg' (hp : 0 < Q') : k*c ≤ D^2 := by
    obtain ⟨P,hP⟩ := nonempty' hp
    exact (Nat.mul_le_mul_left k ((hcw P hP).trans (code_le_deg (layer (tr R) k).Adj P))).trans (layer_degree R dx dy _)
  have ⟨hq',hc'⟩ := reverse_exponents sc htrans (a := a) rfl hD ha eu (by linarith only [hv,uv,eu,he]) hKu hK hq cap
    (slots.trans (mass_bound R hy dy K)) (reach_moment d dy) hsel hcap' hc deg'
  have sc' := sc.weaken (show e ≤ 20*u by linarith only [he,eu])
  obtain ⟨b',s',ht'⟩ := transfer (R := tr R) ht hn hy hx dy dx (k := K) hW'
  have hKua : lg n K ≤ a+u := hKu
  have hh := transferred_mass sc' ht' (by linarith only [he,eu,hD]) (by linarith only [hKua,he,eu])
    (a := a) (by linarith only [he,eu,ha]) (by linarith only [hv,uv,eu,he])
    (by linarith only [hq',he,eu]) (sub_capacity hW') (sub_slots hW') hK'
  have hKv := cap2 K' hK' hKn' (by linarith only [hh.1])
  obtain ⟨Z,hz,hcycle⟩ := cycle_spot R dx dy hcw
  obtain ⟨d₀,P,hd,_,hmain,hpa,hza,hDa⟩ := dense_selection R hn hy dx dy Z
  apply dense_exponents sc (a := a) (k := k) rfl hD ha eu uv hv hc' (by linarith only [hh.2]) hKv
    (card_pos.mpr (nonempty' (pos_of_lg (by linarith only [hq',hv,uv,eu,he]))))
    ((slots_cap (tr R) dx k).trans (Nat.mul_le_mul_right _ hx)) hcycle hz hd hmain hpa hza hDa hC (hered P Z)

end
end E713.SavingProof
