import FormalConjecturesUtil

/-! Finite color multiplicities in coordinate fibers. -/

namespace Erdos571.FiberMultiplicity

/-- A fiber carrying at most `|C|` colored copies per point contains `m` distinct points
whenever it carries `|C|*m` distinct colored copies. No finiteness of `Y` is required. -/
theorem nonempty_embedding_of_finite_color_product {C Y : Type*}
    [Fintype C] [Nonempty C] (m : ℕ)
    (f : Fin (Fintype.card C * m) ↪ C × Y) : Nonempty (Fin m ↪ Y) := by
  classical
  rcases finite_or_infinite Y with hY | hY
  · let : Finite Y := hY
    let : Fintype Y := Fintype.ofFinite Y
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    have hm : m ≤ Fintype.card Y := by
      have hpos : 0 < Fintype.card C := Fintype.card_pos
      nlinarith
    exact ⟨(Fin.castLEEmb hm).trans (Fintype.equivFin Y).symm.toEmbedding⟩
  · let : Infinite Y := hY
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding Y)⟩

/-- Boolean side labels cost only a factor of two in the number of petals. -/
theorem nonempty_embedding_of_bool_product {Y : Type*} (m : ℕ)
    (f : Fin (2 * m) ↪ Bool × Y) : Nonempty (Fin m ↪ Y) := by
  apply nonempty_embedding_of_finite_color_product (C := Bool) m
  simpa using f

/-- A convenient contrapositive for rooted-power exclusion arguments. -/
theorem no_bool_product_embedding {Y : Type*} (m : ℕ)
    (h : ¬ Nonempty (Fin m ↪ Y)) : ¬ Nonempty (Fin (2 * m) ↪ Bool × Y) := by
  rintro ⟨f⟩
  exact h (nonempty_embedding_of_bool_product m f)

/-- Distinct copies at one chosen nonroot give distinct side-tagged coordinate tuples. -/
theorem tagged_coordinates_injective {I N η K : Type*} (v : N)
    (side : I → Bool) (x : I → N × η → K)
    (h : Function.Injective (fun i ↦ (side i, fun a : η ↦ x i (v, a)))) :
    Function.Injective (fun i ↦ (side i, x i)) := by
  intro i j hij
  apply h
  have hs : side i = side j := congrArg (fun p : Bool × (N × η → K) ↦ p.1) hij
  have hx : x i = x j := congrArg (fun p : Bool × (N × η → K) ↦ p.2) hij
  exact Prod.ext hs (funext fun a ↦ congrFun hx (v, a))

end Erdos571.FiberMultiplicity
