import Submission.E713.Round

/-!
# A buffered reflection test on a finite row

All counts use ordered inputs. Buffering by a third point of the *same* row lets
us test the progression step `v + v - u` without applying an almost-everywhere
law on a diagonal. The four changes of coordinates keep one free row point.
-/

namespace E713.Torsion
open Finset Round
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma hits_rectangle (P : X → Prop) (Q : Y → Prop) :
    hits (fun p : X × Y => P p.1 ∧ Q p.2) = hits P * hits Q := by
  classical
  rw [hits_prod]; unfold hits; rw [sum_mul]
  apply sum_congr rfl
  intro x _; by_cases h : P x <;> simp [h]

lemma hits_exists_le (P : Y → X → Prop) :
    hits (fun x => ∃ i, P i x) ≤ ∑ i, hits (P i) := by
  classical
  unfold hits; rw [sum_comm]; apply sum_le_sum
  intro x _; split_ifs with h
  · obtain ⟨i,hi⟩ := h
    exact (by simpa only [if_pos hi] using
      (single_le_sum (f := fun j => if P j x then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  · exact Nat.zero_le _

variable {K : Type*} [AddCommGroup K]

def reflAt (c a x : K) := c - a - x

def advance (u v : K) := v + v - u

/-- Both input labels belong to this particular row. -/
def ContainsPair (S : Finset K) (p : K × K) := p.1 ∈ S ∧ p.2 ∈ S

def Exits (S : Finset K) (f : K → K → K) (p : K × K) :=
  ContainsPair S p ∧ f p.1 p.2 ∉ S

variable [Fintype K]

/-- `D_S`, counted in ambient label coordinates. -/
def defect (S : Finset K) (c : K) := hits (Exits S (reflAt c))

/-- (B1): test the four reflections with centres `b,u,v,b`, starting at `v`. -/
theorem four_reflections (S : Finset K) (c : K) : hits (Exits S advance) ≤ 4 * defect S c := by
  classical
  by_cases hS : S.card = 0
  · have he : S = ∅ := Finset.card_eq_zero.mp hS; subst S
    simp [hits, Exits, ContainsPair]
  let T := K × K × K -- (buffer, first input, second input)
  let P (t : T) := t.1 ∈ S ∧ Exits S advance t.2
  let Q (t : T) := t.1 ∈ S ∧ Exits S (reflAt c) t.2
  -- In each target the first coordinate is the free point, the last two are
  -- the centre and the current reflected point.
  let f₁ (t : T) : T := (t.2.1, t.1, t.2.2)
  let f₂ (t : T) : T := (t.2.2, t.2.1, c-t.1-t.2.2)
  let f₃ (t : T) : T := (t.2.1, t.2.2, t.1+t.2.2-t.2.1)
  let f₄ (t : T) : T := (t.2.2, t.1, c-t.2.2-(t.1+t.2.2-t.2.1))
  have i₁ : Function.Injective f₁ := by
    rintro ⟨b,u,v⟩ ⟨b',u',v'⟩ h
    obtain ⟨rfl,rfl,rfl⟩ := (show u = u' ∧ b = b' ∧ v = v' by simpa only [T, f₁, Prod.mk.injEq] using h); rfl
  have i₂ : Function.Injective f₂ := by
    rintro ⟨b,u,v⟩ ⟨b',u',v'⟩ h
    obtain ⟨rfl,rfl,he⟩ := (show v = v' ∧ u = u' ∧ c-b-v = c-b'-v' by simpa only [T, f₂, Prod.mk.injEq] using h)
    simp only [sub_left_inj, sub_right_inj] at he; subst b'; rfl
  have i₃ : Function.Injective f₃ := by
    rintro ⟨b,u,v⟩ ⟨b',u',v'⟩ h
    obtain ⟨rfl,rfl,he⟩ := (show u = u' ∧ v = v' ∧ b+v-u = b'+v'-u' by simpa only [T, f₃, Prod.mk.injEq] using h)
    simp only [sub_left_inj, add_left_inj] at he; subst b'; rfl
  have i₄ : Function.Injective f₄ := by
    rintro ⟨b,u,v⟩ ⟨b',u',v'⟩ h
    obtain ⟨rfl,rfl,he⟩ := (show v = v' ∧ b = b' ∧ c-v-(b+v-u) = c-v'-(b'+v'-u') by simpa only [T, f₄, Prod.mk.injEq] using h)
    simp only [sub_right_inj] at he; subst u'; rfl
  have first_exit : ∀ t, P t → Q (f₁ t) ∨ Q (f₂ t) ∨ Q (f₃ t) ∨ Q (f₄ t) := by
    rintro ⟨b,u,v⟩ ⟨hb,⟨hu,hv⟩,hout⟩
    by_cases h₁ : c-b-v ∈ S
    · by_cases h₂ : b+v-u ∈ S
      · by_cases h₃ : c-v-(b+v-u) ∈ S
        · refine Or.inr (Or.inr (Or.inr ⟨hv,⟨hb,h₃⟩,?_⟩))
          change c-b-(c-v-(b+v-u)) ∉ S
          rwa [show c-b-(c-v-(b+v-u)) = advance u v by dsimp [advance]; abel]
        · exact Or.inr (Or.inr (Or.inl ⟨hu,⟨hv,h₂⟩,h₃⟩))
      · refine Or.inr (Or.inl ⟨hv,⟨hu,h₁⟩,?_⟩)
        change c-u-(c-b-v) ∉ S
        rwa [show c-u-(c-b-v) = b+v-u by abel]
    · exact Or.inl ⟨hu,⟨hb,hv⟩,h₁⟩
  have hcount : hits P ≤ 4 * hits Q := by
    exact (hits_mono first_exit).trans <| (hits_or_le _ _).trans <|
      (Nat.add_le_add (hits_comp_inj _ i₁ Q) ((hits_or_le _ _).trans
        (Nat.add_le_add (hits_comp_inj _ i₂ Q) ((hits_or_le _ _).trans
          (Nat.add_le_add (hits_comp_inj _ i₃ Q) (hits_comp_inj _ i₄ Q)))))).trans_eq (by omega)
  change hits (fun t : K × (K × K) => t.1 ∈ S ∧ Exits S advance t.2) ≤
    4 * hits (fun t : K × (K × K) => t.1 ∈ S ∧ Exits S (reflAt c) t.2) at hcount
  rw [hits_rectangle, hits_rectangle, hits_finset] at hcount
  apply Nat.le_of_mul_le_mul_left (c := S.card) _ (Nat.pos_of_ne_zero hS)
  exact hcount.trans_eq (by unfold defect; ring)

end
end E713.Torsion
