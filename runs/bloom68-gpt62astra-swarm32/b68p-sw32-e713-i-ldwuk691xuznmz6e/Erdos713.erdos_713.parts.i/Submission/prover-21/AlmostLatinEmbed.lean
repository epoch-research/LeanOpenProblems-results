import Submission.AlmostLatinPad
import Submission.W6Table

/-! # Relabelling a linear table and padding it with permutations

Embedding the three sides preserves the absence of open W6 arrangements. The
marked entries of a padding are exactly the image of the original table; the
arbitrary values of its permutations outside the marked domains play no role.
-/

namespace Erdos713.AlmostLatin

open Finset Function SimpleGraph.TripartiteFromTriangles
open W6Table (Arrangement)

variable {X Y D : Type*}

/-- Coordinate embeddings cannot introduce an arrangement with distinct terminal
labels. No surjectivity, nonemptiness or linearity assumptions are needed. -/
theorem map_no_open {X' Y' D' : Type*} (u : Finset (X × Y × D))
    (ex : X ↪ X') (ey : Y ↪ Y') (ed : D ↪ D')
    (closed : ∀ b : Arrangement u, b.term₁ = b.term₂)
    (a : Arrangement (u.map (ex.prodMap (ey.prodMap ed)))) : a.term₁ = a.term₂ := by
  have pre {x y d} (h : (x,y,d) ∈ u.map (ex.prodMap (ey.prodMap ed))) :
      ∃ r c s, ex r = x ∧ ey c = y ∧ ed s = d := by
    obtain ⟨z, _, hz⟩ := mem_map.mp h
    exact ⟨z.1, z.2.1, z.2.2, congrArg Prod.fst hz,
      congrArg (fun p ↦ p.2.1) hz, congrArg (fun p ↦ p.2.2) hz⟩
  obtain ⟨x₀, y₀, t₁, hx₀, hy₀, ht₁⟩ := pre a.entry₀₀
  obtain ⟨x₂, y₂, t₂, hx₂, hy₂, ht₂⟩ := pre a.entry₂₂
  obtain ⟨_, y₁, d₁, _, hy₁, hd₁⟩ := pre a.entry₀₁
  obtain ⟨x₁, _, d₂, hx₁, _, hd₂⟩ := pre a.entry₁₂
  let r : Fin 3 → X := ![x₀, x₁, x₂]
  let c : Fin 3 → Y := ![y₀, y₁, y₂]
  have hr (i) : ex (r i) = a.row i := by fin_cases i <;> assumption
  have hc (i) : ey (c i) = a.col i := by fin_cases i <;> assumption
  have lift {x y d} : (ex x, ey y, ed d) ∈ u.map (ex.prodMap (ey.prodMap ed)) →
      (x,y,d) ∈ u := (mem_map' (ex.prodMap (ey.prodMap ed)) (a := (x,y,d))).mp
  let b : Arrangement u := {
    row := r, col := c
    row_injective := fun {_ _} h ↦ a.row_injective (by simpa only [hr] using congrArg ex h)
    col_injective := fun {_ _} h ↦ a.col_injective (by simpa only [hc] using congrArg ey h)
    dir₁ := d₁, dir₂ := d₂, term₁ := t₁, term₂ := t₂
    dir_ne := ne_of_apply_ne ed (by simpa only [hd₁, hd₂] using a.dir_ne)
    dir₁_ne_term₁ := ne_of_apply_ne ed (by simpa only [hd₁, ht₁] using a.dir₁_ne_term₁)
    dir₁_ne_term₂ := ne_of_apply_ne ed (by simpa only [hd₁, ht₂] using a.dir₁_ne_term₂)
    dir₂_ne_term₁ := ne_of_apply_ne ed (by simpa only [hd₂, ht₁] using a.dir₂_ne_term₁)
    dir₂_ne_term₂ := ne_of_apply_ne ed (by simpa only [hd₂, ht₂] using a.dir₂_ne_term₂)
    entry₀₁ := lift (by simpa only [hr, hc, hd₁] using a.entry₀₁)
    entry₁₀ := lift (by simpa only [hr, hc, hd₁] using a.entry₁₀)
    entry₁₂ := lift (by simpa only [hr, hc, hd₂] using a.entry₁₂)
    entry₂₁ := lift (by simpa only [hr, hc, hd₂] using a.entry₂₁)
    entry₀₀ := lift (by simpa only [hr, hc, ht₁] using a.entry₀₀)
    entry₂₂ := lift (by simpa only [hr, hc, ht₂] using a.entry₂₂) }
  exact ht₁.symm.trans ((congrArg ed (closed b)).trans ht₂)

variable (u : Finset (X × Y × D)) {n : ℕ} (ex : X ↪ Fin n) (ey : Y ↪ Fin n) (ed : D ↪ Fin n)

/-- The three embedded coordinates of an entry, in row, column, label order. -/
def embedCoords : Fin 3 → ↥u → Fin n :=
  fun i z ↦ ![ex z.1.1, ey z.1.2.1, ed z.1.2.2] i

/-- Two distinct coordinates determine the entry of an embedded linear table. -/
theorem embedCoords_pair_injective [ExplicitDisjoint u] (i j : Fin 3) (hij : i ≠ j) :
    Injective (fun z ↦ (embedCoords u ex ey ed i z, embedCoords u ex ey ed j z)) := by
  rintro ⟨⟨x,y,d⟩, h⟩ ⟨⟨x',y',d'⟩, h'⟩ he
  apply Subtype.ext
  fin_cases i <;> fin_cases j <;> simp_all [embedCoords]
  all_goals
    obtain ⟨rfl, rfl⟩ := he
    first
    | exact ExplicitDisjoint.inj₀ h h'
    | exact ExplicitDisjoint.inj₁ h h'
    | exact ExplicitDisjoint.inj₂ h h'

/-- A padding of the embedded table, chosen without any closure hypothesis. -/
noncomputable def embedPadding [ExplicitDisjoint u] : Padded n (embedCoords u ex ey ed) :=
  (Padded.exists_padded _ (embedCoords_pair_injective u ex ey ed)).some

/-- Every padding has precisely the relabelled table as its marked cells. -/
theorem valid_table_eq_map (B : Padded n (embedCoords u ex ey ed)) :
    ((univ : Finset (Fin n × Fin n × Fin n)).filter fun (x,y,d) ↦
      x ∈ B.A d ∧ B.f d x = y) = u.map (ex.prodMap (ey.prodMap ed)) := by
  ext z
  constructor
  · rcases z with ⟨x,y,d⟩
    intro h
    obtain ⟨hx, hxy⟩ := (mem_filter.mp h).2
    obtain ⟨p, hd, hr, hc⟩ := B.realize_entry d x hx
    exact mem_map.mpr ⟨p.1, p.2, Prod.ext hr (Prod.ext (hc.trans hxy) hd)⟩
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_map.mp h
    let z : ↥u := ⟨p, hp⟩
    exact mem_filter.mpr ⟨mem_univ _, (B.mem_iff ..).mpr ⟨z, rfl, rfl⟩, B.act z⟩

variable {u ex ey ed} in
/-- Closure transfers to the marked table of *any* padding of these coordinates. -/
theorem Padded.no_open_of_embed (B : Padded n (embedCoords u ex ey ed))
    (closed : ∀ b : Arrangement u, b.term₁ = b.term₂) :
    ∀ a : Arrangement ((univ : Finset (Fin n × Fin n × Fin n)).filter fun (x,y,d) ↦
      x ∈ B.A d ∧ B.f d x = y), a.term₁ = a.term₂ := by
  rw [valid_table_eq_map]
  exact map_no_open u ex ey ed closed

/-- If the arrangements on the original table are closed, there is a padding
with closed arrangements on its full marked table. -/
theorem exists_padded_no_open [ExplicitDisjoint u]
    (closed : ∀ b : Arrangement u, b.term₁ = b.term₂) :
    ∃ B : Padded n (embedCoords u ex ey ed),
      ∀ a : Arrangement ((univ : Finset (Fin n × Fin n × Fin n)).filter fun (x,y,d) ↦
        x ∈ B.A d ∧ B.f d x = y), a.term₁ = a.term₂ := by
  let B := embedPadding u ex ey ed
  exact ⟨B, B.no_open_of_embed closed⟩

end Erdos713.AlmostLatin
