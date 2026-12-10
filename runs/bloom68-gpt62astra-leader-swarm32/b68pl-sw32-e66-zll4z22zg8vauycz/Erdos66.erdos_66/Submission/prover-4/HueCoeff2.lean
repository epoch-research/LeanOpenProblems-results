import Submission.RadicalOrder2

/-!
# Reference displacement ratios from an integral square-root order

If `aᵢbᵢ` is a square modulo `p`, the two displacement parameters to compare have
squared ratio `bᵢ / aᵢ`. For any fixed pattern of squares, construct an integral order
and finite tables of numerator and scaled inverse numerator that specialize uniformly
to every `p` having this square pattern. Only the table (not the prime) determines
its denominator, dimension, and coordinate bounds.
-/

namespace Erdos66.HueCoeff

open Erdos66.RadicalOrder

noncomputable section

variable {J : Type} (a b : J → ℤ) (G : Finset J)

/-- Products whose square-root ratios are to be realized in one characteristic-zero field. -/
def radicands : List ℤ := G.toList.map (fun i => a i * b i)

theorem mem_radicands {z : ℤ} : z ∈ radicands a b G ↔ ∃ j ∈ G, a j * b j = z := by
  simp [radicands]

/-- `A j/D` is the desired displacement ratio and `V j` its scaled inverse.
Nothing is required of `A j/D` outside `G`, except that this is a unit at good primes. -/
structure Table where
  M : Model (radicands a b G)
  D : ℤ
  nonzero : D ≠ 0
  A : J → M.R
  V : J → M.R
  invId : ∀ j, 2 * A j * V j = (D : M.R)^2
  sqId : ∀ j ∈ G, (A j)^2 * (a j : M.R) = (D : M.R)^2 * (b j : M.R)

private theorem exists_ratio (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (M : Model (radicands a b G)) (j : J) :
    ∃ s : M.K, s ≠ 0 ∧ (j ∈ G → s^2 * (a j : M.K) = b j) := by
  classical
  by_cases hj : j ∈ G
  · obtain ⟨r,hr⟩ := (M.roots (a j*b j) ((mem_radicands a b G).mpr ⟨j,hj,rfl⟩)).exists_sq
    push_cast at hr
    have hA : (a j : M.K) ≠ 0 := by exact_mod_cast ha j
    have hB : (b j : M.K) ≠ 0 := by exact_mod_cast hb j
    have hn : r ≠ 0 := by intro h; exact (mul_ne_zero hA hB) (by simpa [h] using hr)
    refine ⟨r / (a j : M.K), div_ne_zero hn hA, fun _ => ?_⟩
    rw [div_pow,←hr]; field_simp
  · exact ⟨1,one_ne_zero,fun h => (hj h).elim⟩

/-- For each finite square mask, a coefficient table exists independently of the prime. -/
def table [Fintype J] (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) : Table a b G := by
  classical
  let M := model (radicands a b G)
  choose f hf hg using exists_ratio a b G ha hb M
  let g : J ⊕ J → M.K := Sum.elim f (fun j => (2 * f j)⁻¹)
  let D := (M.clear_family g).choose
  have hD := (M.clear_family g).choose_spec
  let C : J ⊕ J → M.R := hD.2.choose
  have hC := hD.2.choose_spec
  refine ⟨M,D,hD.1,(fun j => C (.inl j)),fun j => C (.inr j),?_,?_⟩
  · intro j; apply M.emb_inj
    have h₁ : M.emb (C (.inl j)) = D * f j := hC (.inl j)
    have h₂ : M.emb (C (.inr j)) = D * (2*f j)⁻¹ := hC (.inr j)
    simp only [map_mul,map_pow,map_intCast,map_ofNat,h₁,h₂]; field_simp [hf j]
  · intro j hj; apply M.emb_inj
    have h₁ : M.emb (C (.inl j)) = D * f j := hC (.inl j)
    simp only [map_mul,map_pow,map_intCast,h₁,← hg j hj]; ring

variable {a b G}

/-- Get a map to the main prime field, using only squareness of the products in the mask. -/
theorem Table.reduce (T : Table a b G) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hs : ∀ j ∈ G, (↑(a j) * ↑(b j) : ZMod p) ≠ 0 ∧ IsSquare (↑(a j)*↑(b j) : ZMod p)) :
    Nonempty (T.M.R →+* ZMod p) := by
  apply T.M.hasReduction p hp
  intro d hd
  obtain ⟨j,hj,rfl⟩ := (mem_radicands a b G).mp hd
  simpa using hs j hj

/-- Auxiliary separating maps, with only the simple eventual-good-prime conditions. -/
theorem Table.aux (T : Table a b G) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hs : ∀ j ∈ G, ¬(p : ℤ) ∣ a j*b j) :
    ∃ f : T.M.I → (T.M.R →+* GaloisField p 2),
      ∀ x : T.M.R, (∀ i, f i x = 0) → ∀ j, (p : ℤ) ∣ T.M.coords x j := by
  apply T.M.hasAuxMaps p hp
  intro d hd
  obtain ⟨j,hj,rfl⟩ := (mem_radicands a b G).mp hd
  exact hs j hj

/-- Specializing the numerator and the universal denominator to a field. -/
def Table.lam (T : Table a b G) {E : Type*} [Field E] (f : T.M.R →+* E) (j : J) : E :=
  f (T.A j) / T.D

/-- The square of the reduced ratio is the right reduced rational. -/
theorem Table.lam_sq (T : Table a b G) {E : Type*} [Field E] (f : T.M.R →+* E)
    (hD : (T.D : E) ≠ 0) (j : J) (hj : j ∈ G) :
    T.lam f j ^ 2 * (a j : E) = b j := by
  have he := congrArg f (T.sqId j hj)
  simp only [map_pow,map_mul,map_intCast] at he
  unfold Table.lam
  field_simp; linear_combination he

/-- Acting by `V j` gives scalar `D/(2λ)` after every field specialization. -/
theorem Table.lam_invId (T : Table a b G) {E : Type*} [Field E] (f : T.M.R →+* E)
    (hD : (T.D : E) ≠ 0) (j : J) : 2 * T.lam f j * f (T.V j) = T.D := by
  have he := congrArg f (T.invId j)
  simp only [map_pow,map_mul,map_ofNat,map_intCast] at he
  unfold Table.lam
  field_simp; linear_combination he

/-- A nonzero square ratio implies the product-mask condition. -/
theorem isSquare_product {E : Type*} [Field E] {u v t : E} (h : t ^ 2 * u = v) :
    IsSquare (u * v) := by
  exact ⟨t*u,by rw [←h]; ring⟩

end
end Erdos66.HueCoeff
