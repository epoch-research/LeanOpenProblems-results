import Submission.Proof.Group127Unit
import Submission.Proof.Packet126

/-! # Exact integer slot populations and physical index digits

The population law used by `Packet126` is the same full integer Cartesian
law as in (5). The glyph for eligible individual slots and targets is the
reduction of the one integer `(R-c)/(p*m)` (here `R/(p*m)` by Euclidean
division). It contains no record-specific or trial-specific choices. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Packet126
open scoped BigOperators Classical
noncomputable section

variable {r : ℕ} (g : Key r)
def population (pos : ∀ i, 0<g.S i) := Slots.intervals g.S g.S pos

def namesAt (pos : ∀ i, 0<g.S i) (y : (population g pos).Seed) (i : Fin r) : ℕ := g.S i + (y i).val

theorem population_mem (pos : ∀ i, 0<g.S i) (y : (population g pos).Seed) : namesAt g pos y ∈ g.1.rows := by
  apply Fintype.mem_piFinset.mpr; intro i; apply mem_Ico.mpr
  have h : (y i).val < g.S i := (y i).isLt; change g.S i ≤ g.S i + (y i).val ∧ g.S i + (y i).val < 2*g.S i; omega

theorem population_mean {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (pos : ∀ i, 0<g.S i) (f : (Fin r → ℕ) → M) :
    (𝔼 y : (population g pos).Seed, f (namesAt g pos y)) = 𝔼 u ∈ g.1.rows, f u := by
  apply expect_bij (fun y _ => namesAt g pos y) (fun y _ => population_mem g pos y) (fun _ _ => rfl)
  · intro x _ y _ he; funext i; apply Fin.ext; exact Nat.add_left_cancel (congrFun he i)
  · intro u hu; have h := Fintype.mem_piFinset.mp hu
    have z i : g.S i ≤ u i ∧ u i < 2*g.S i := mem_Ico.mp (h i)
    exact ⟨fun i => ⟨u i-g.S i,by have := z i; change _ < g.S i; omega⟩,mem_univ _,funext fun i => by dsimp [namesAt]; have := z i; omega⟩

/-- Publicly bounded labels; no out-of-dyad owner is ever used for supply. -/
def gridLabel {J : ℕ} [NeZero J] (P : ℝ) (p : ℕ) : Fin J :=
  if a : 1≤(p:ℝ)/P then if b : (p:ℝ)/P<2 then label (J:=J) ((p:ℝ)/P) a b else 0 else 0

def glyph (m R : ℕ) : LinePack125.Glyph := fun s p => ((R/(p*m):ℕ):ZMod s)

theorem glyph_eq_index (m R p s : ℕ) (cp : (p*m).Coprime s) :
    indexDigit s (p*m) (R%(p*m)) (R:ZMod s) = glyph m R s p := by
  unfold glyph; simpa only [Nat.mod_add_div] using indexDigit_of_class (w:=R/(p*m)) (c:=R%(p*m)) cp

variable {F : Family} {g' : Key F.r}
/-- The public mask proves all the additional predicates in `masked_crtRule`
for an honest population row; there is no analogous assumption on fake rows. -/
theorem eligible_data {H p q : ℕ} {u : Fin F.r → ℕ} (ok : mask F H g' q u) (pr : p.Prime) (above : F.cap<p) :
    let n := ∏ i,u i
    q.Prime ∧ (∀ i, (u i).Prime) ∧ Function.Injective u ∧ q.Coprime n ∧ (p*g'.m).Coprime q ∧ (p*g'.m).Coprime n := by
  obtain ⟨_,ha,he,cp,_,ef,eu,_,_⟩ := (mask_iff F H g' q u).mp ok
  have el := eligible_name F.X_nonneg ha
  have spec := slots_spec F.banks.slotPrime el.many el.sf
  have epo : F.slotProd (decode g' q u) = ∏ i,u i := by rw [← row_prod F ha,eu]
  have ord := List.pairwise_ofFn.mp ((row_spec F ha) ▸ spec.2.1 : (List.ofFn (row F (decode g' q u))).Pairwise (· > ·))
  have units := F.kept_units pr above ha (ef.symm ▸ he) cp
  rw [epo] at units
  exact ⟨F.banks.targetPrime q (F.banks.targets el.target),fun i => F.banks.slotPrime _ (eu ▸ row_mem F ha i : u i ∈ F.S),
    (show StrictAnti (row F (decode g' q u)) from fun _ _ h => ord h).injective |> (fun hh => eu ▸ hh),units⟩

end
end Erdos970.Research.Group127
