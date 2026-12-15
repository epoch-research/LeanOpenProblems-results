import Submission.Pattern

/-!
# Avoidance in a polarity graph

Use the coordinates of the affine plane over a field of characteristic two.
Projection through a fixed center induces an affine map in normalized
coordinates on the carriers. Each six-letter word acts by a translation,
so the two wings must have the same final coordinate. Choosing the origin
at one endpoint separates it from the other, giving a contradiction.
-/

namespace EP713
open SimpleGraph
open scoped Classical

namespace Polar

variable {V F : Type} [Field F] (e : V ≃ F × F)

/-- First coordinate in the chosen enumeration of the plane. -/
def X (p : V) : F := (e p).1

/-- The equation of the line indexed by `l`, evaluated at `p`. -/
def value (l p : V) : F := X e l * X e p - ((e l).2 + (e p).2)

lemma value_swap (l p : V) : value e l p = value e p l := by
  unfold value
  rw [mul_comm, add_comm]

def graph : SimpleGraph V where
  Adj l p := l ≠ p ∧ value e l p = 0
  symm := ⟨fun l p h => ⟨h.1.symm, (value_swap e p l).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Count
variable [Fintype V] [Fintype F]

/-- Each first coordinate other than the vertex's own gives a neighbor. -/
lemma degree_lower (v : V) : Fintype.card F - 1 ≤ (graph e).degree v := by
  rw [← card_neighborFinset_eq_degree]
  let f : F → V := fun a => e.symm (a, X e v * a - (e v).2)
  have hf (a : F) : X e (f a) = a := by simp [X, f]
  calc
    _ = (Finset.univ.erase (X e v)).card :=
      (Finset.card_erase_of_mem (Finset.mem_univ _)).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro a ha
        apply ((graph e).mem_neighborFinset _ _).mpr
        refine ⟨?_, ?_⟩
        · intro h
          exact (Finset.mem_erase.mp ha).1 ((hf a).symm.trans (congrArg (X e) h.symm))
        · rw [value, hf]
          simp only [f, Equiv.apply_symm_apply]
          ring
      · intro a _ b _ h
        exact (hf a).symm.trans ((congrArg (X e) h).trans (hf b))

lemma edges_lower : Fintype.card V * (Fintype.card F - 1) ≤
    2 * (graph e).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _v : V, (Fintype.card F - 1) := by simp
    _ ≤ _ := Finset.sum_le_sum fun v _ => degree_lower e v

end Count

section Incidence
variable {L M T p u c : V}

/-- A first coordinate determines a point on a line. -/
lemma same_X (hp : (graph e).Adj L p) (hu : (graph e).Adj L u)
    (h : X e p = X e u) : p = u := by
  apply e.injective
  refine Prod.ext h ?_
  have h₁ := hp.2
  have h₂ := hu.2
  unfold value at h₁ h₂
  rw [h] at h₁
  linear_combination h₂ - h₁

/-- Restrict the equation of L to the line T, with origin at a common point p. -/
lemma factor (hp : (graph e).Adj L p) (htp : (graph e).Adj T p)
    (htu : (graph e).Adj T u) :
    value e L u = (X e L - X e T) * (X e u - X e p) := by
  have h₁ := hp.2
  have h₂ := htp.2
  have h₃ := htu.2
  unfold value at h₁ h₂ h₃ ⊢
  linear_combination h₁ - h₂ + h₃

/-- In particular, L and T cannot share another point. -/
lemma off_line (hp : (graph e).Adj L p) (htp : (graph e).Adj T p)
    (htu : (graph e).Adj T u) (ht : T ≠ L) (hu : p ≠ u) : value e L u ≠ 0 := by
  rw [factor e hp htp htu]
  exact mul_ne_zero (sub_ne_zero.mpr (fun h => ht (same_X e hp.symm htp.symm h).symm))
    (sub_ne_zero.mpr (fun h => hu (same_X e htp htu h.symm)))

/-- Coordinate on the carrier opposite `D`. We may choose the origin `z`
afterwards, in particular to separate any two prescribed points. -/
def coord (z : F) (D p : V) := (X e p - z) / value e D p

/-- Interpolation on T through p and u. For a projection with fixed center c,
the coefficients of the two coordinates are independent of T. -/
lemma project (z : F) (hp : (graph e).Adj L p) (hu : (graph e).Adj M u)
    (htp : (graph e).Adj T p) (htu : (graph e).Adj T u) (htc : (graph e).Adj T c)
    (htL : T ≠ L) (htM : T ≠ M) (hpu : p ≠ u) :
    value e L c * coord e z L u + value e M c * coord e z M p = X e c - z := by
  have h₁ := off_line e hp htp htu htL hpu
  have h₂ := off_line e hu htu htp htM hpu.symm
  unfold coord
  field_simp
  rw [factor e hp htp htc, factor e hu htu htc,
      factor e hp htp htu, factor e hu htu htp]
  ring

end Incidence

section Transport
variable {L M : V} {k : ℕ} {a : Tile V}

lemma start_off (hk : 0 < k) (h : a.Valid (graph e) L M k) (o : Occ) :
    value e M (a.p 0 o) ≠ 0 := by
  have hu : (graph e).Adj M (a.p 1 o) := h.on_car 1 hk o
  apply off_line e hu (h.right 0 hk o) (h.left 0 hk o) (h.t_car 0 hk o).2
  intro hpu
  exact Nat.one_ne_zero (h.pp 1 0 hk hk.le o o hpu).1

lemma carrier_two (L M : V) (i : ℕ) : carrier L M (i + 2) = carrier L M i := by
  have hi : (i + 2) % 2 = i % 2 := by omega
  simp only [carrier, hi]

/-- The projection from step i to step i+1 has the same nonzero slope and
intercept for all occurrences. The denominator always uses the *next* carrier. -/
lemma step_affine (z : F) (h : a.Valid (graph e) L M k) (i : ℕ) (hi : i < k) :
    ∃ d b : F, d ≠ 0 ∧ ∀ o,
      coord e z (carrier L M (i + 2)) (a.p (i + 1) o) =
        d * coord e z (carrier L M (i + 1)) (a.p i o) + b := by
  rw [carrier_two]
  have ht (j : ℕ) (o : Occ) : a.t i o ≠ carrier L M j := by
    unfold carrier
    split
    · exact (h.t_car i hi o).1
    · exact (h.t_car i hi o).2
  let o₀ : Occ := (false, false)
  have hL := off_line e (h.on_car i hi.le o₀) (h.left i hi o₀) (h.center i hi o₀)
    (ht i o₀) (h.pc i i hi.le hi o₀)
  have hM := off_line e (h.on_car (i + 1) hi o₀) (h.right i hi o₀) (h.center i hi o₀)
    (ht (i + 1) o₀) (h.pc (i + 1) i hi hi o₀)
  refine ⟨-value e (carrier L M (i + 1)) (a.c i) / value e (carrier L M i) (a.c i),
    (X e (a.c i) - z) / value e (carrier L M i) (a.c i),
    div_ne_zero (neg_ne_zero.mpr hM) hL, fun o => ?_⟩
  have hpu : a.p i o ≠ a.p (i + 1) o := fun he =>
    Nat.ne_of_lt (Nat.lt_succ_self i) (h.pp i (i + 1) hi.le hi o o he).1
  have hc := project e z (h.on_car i hi.le o) (h.on_car (i + 1) hi o)
    (h.left i hi o) (h.right i hi o) (h.center i hi o) (ht i o) (ht (i + 1) o) hpu
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hL]
  linear_combination hc

/-- Composing the projections of a tile gives a common affine map. For even k
we return to the first carrier. -/
lemma tile_affine (z : F) (he : k % 2 = 0) (h : a.Valid (graph e) L M k) :
    ∃ d b : F, d ≠ 0 ∧ ∀ o,
      coord e z M (a.p k o) = d * coord e z M (a.p 0 o) + b := by
  have ha (i : ℕ) (hi : i ≤ k) : ∃ d b : F, d ≠ 0 ∧ ∀ o,
      coord e z (carrier L M (i + 1)) (a.p i o) = d * coord e z M (a.p 0 o) + b := by
    induction i with
    | zero => exact ⟨1, 0, one_ne_zero, fun o => by simp [carrier]⟩
    | succ i ih =>
      obtain ⟨d, b, hd, h₁⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨d', b', hd', h₂⟩ := step_affine e z h i hi
      refine ⟨d' * d, d' * b + b', mul_ne_zero hd' hd, fun o => ?_⟩
      rw [h₂, h₁]
      ring
  have hk : carrier L M (k + 1) = M := if_neg (by omega)
  simpa only [hk] using ha k le_rfl

end Transport

section Words

/-- Each letter acts by a fixed affine map between its designated ports,
independently of the occurrence. -/
def AffinePorts (f : Joint → F) : Prop :=
  ∀ s : Letter, ∃ d b : F, d ≠ 0 ∧ ∀ o,
    f (port s true o) = d * f (port s false o) + b

/-- The six letters P Q⁻¹ R P⁻¹ Q R⁻¹ give a translation, the same at both
locations of this word. The equations use the ports in the forward sense,
so those at offsets 1, 3, 5 express the previous value in terms of the next. -/
lemma translation (f : Joint → F) (hf : AffinePorts f) (a : Fin 5) :
    ∃ b : F, ∀ i : Bool,
      f (some ((location a i).1, (location a i).2, 5)) =
        f (prior (location a i).1 (location a i).2 0) + b := by
  obtain ⟨p, u, hp, hP⟩ := hf (a, 0)
  obtain ⟨q, v, _, hQ⟩ := hf (a, 1)
  obtain ⟨r, w, hr, hR⟩ := hf (a, 2)
  refine ⟨(p * (v - w) + q * (w - u) + r * (u - v)) / (p * r), fun i => ?_⟩
  let start := f (prior (location a i).1 (location a i).2 0)
  let y (j : Fin 6) := f (some ((location a i).1, (location a i).2, j))
  have h₀ : y 0 = p * start + u := hP (i, false)
  have h₁ : y 0 = q * y 1 + v := by
    simpa [y, port, offset, prior] using hQ (i, false)
  have h₂ : y 2 = r * y 1 + w := by
    simpa [y, port, offset, prior] using hR (i, false)
  have h₃ : y 2 = p * y 3 + u := by
    simpa [y, port, offset, prior] using hP (i, true)
  have h₄ : y 4 = q * y 3 + v := by
    simpa [y, port, offset, prior] using hQ (i, true)
  have h₅ : y 4 = r * y 5 + w := by
    simpa [y, port, offset, prior] using hR (i, true)
  change y 5 = start + _
  rw [add_comm start, ← sub_eq_iff_eq_add, eq_div_iff (mul_ne_zero hp hr)]
  linear_combination p * h₄ - p * h₅ + q * h₂ - q * h₃ + r * h₀ - r * h₁

/-- The translations B, C, D occur in both wings. In characteristic two,
the two occurrences of A on one wing, and of E on the other, cancel. -/
lemma wings [CharP F 2] (f : Joint → F) (hf : AffinePorts f) :
    f (some (false, 4, 5)) = f (some (true, 4, 5)) := by
  obtain ⟨A, hA⟩ := translation f hf 0
  obtain ⟨B, hB⟩ := translation f hf 1
  obtain ⟨C, hC⟩ := translation f hf 2
  obtain ⟨D, hD⟩ := translation f hf 3
  obtain ⟨E, hE⟩ := translation f hf 4
  let y (w : Bool) (j : Fin 5) := f (some (w, j, 5))
  have inner (w : Bool) : y w 3 = y w 0 + B + C + D := by
    have hb : y w 1 = y w 0 + B := by
      simpa [y, location, prior] using hB w
    have hc : y w 2 = y w 1 + C := by
      simpa [y, location, prior] using hC w
    have hd : y w 3 = y w 2 + D := by
      simpa [y, location, prior] using hD w
    rw [hd, hc, hb]
  have wing (w : Bool) (T : F) (h₀ : y w 0 = f none + T) (h₄ : y w 4 = y w 3 + T) :
      y w 4 = f none + B + C + D := by
    rw [h₄, inner, h₀]
    calc
      _ = f none + B + C + D + (T + T) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  exact (wing false A (hA false) (hA true)).trans (wing true E (hE false) (hE true)).symm

end Words

theorem avoids [CharP F 2] (k : ℕ) (hk : 0 < k) (he : k % 2 = 0) :
    ¬ Contains (graph e) k := by
  rintro ⟨L, M, x, a, h⟩
  let v : Joint := some (false, 4, 5)
  let w : Joint := some (true, 4, 5)
  let z := X e (x v)
  have hf : AffinePorts (fun j => coord e z M (x j)) := by
    intro s
    obtain ⟨d, b, hd, hs⟩ := tile_affine e z he (h.valid s)
    refine ⟨d, b, hd, fun o => ?_⟩
    simpa only [h.finish, h.start] using hs o
  have hcoord : coord e z M (x v) = coord e z M (x w) := wings _ hf
  -- With the origin chosen at v, its coordinate vanishes. For w the
  -- denominator is nonzero since w starts the last (backward) letter.
  have hv : coord e z M (x v) = 0 := by simp [coord, z]
  have hw : value e M (x w) ≠ 0 := by
    have hs := start_off e hk (h.valid (4, 2)) (true, true)
    rw [h.start] at hs
    exact hs
  have hne : X e (x w) ≠ z := fun heq =>
    (show w ≠ v by decide) (h.distinct (same_X e (h.on_l w) (h.on_l v) heq))
  exact div_ne_zero (sub_ne_zero.mpr hne) hw (hcoord.symm.trans hv)

end Polar

/-- A polarity graph lower bound. -/
theorem polar_bound (k : ℕ) (hk : 0 < k) (he : k % 2 = 0)
    (r : ℕ) (hr : 0 < r) : let q := 2^r
    ∃ G : SimpleGraph (Fin (q^2)), ¬ Contains G k ∧ q^2*(q-1) ≤ 2 * G.edgeFinset.card := by
  intro q
  let F := GaloisField 2 r
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 r hr.ne'
  let e : Fin (q ^ 2) ≃ F × F := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, hq, pow_two])
  refine ⟨Polar.graph e, Polar.avoids e k hk he, ?_⟩
  simpa only [Fintype.card_fin, hq] using Polar.edges_lower e

end EP713
